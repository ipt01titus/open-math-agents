import Bridge

/-! An adaptive certificate. At most one four-cell row is used for White,
    and at most one cell per row for Black. The returned game and pawn
    obligations are separate hypotheses. -/
namespace ChessReturnValue
open OMA.S_wp_first_move_advantage_in_chess ChessClockRows ChessClockAttack ChessCastleTrade
open ChessReturnClaims ChessRestart ChessIrreversible ChessBoundedSearch ChessKnightExcursion
open ChessMoveDecisions ChessSingleVisits ChessSparseCandidates

set_option maxHeartbeats 24000000
set_option maxRecDepth 32000

local instance : DecidableEq Move := fun m n => by
  cases m; cases n
  exact decidable_of_iff _ (iff_of_eq (Move.mk.injEq ..)).symm

variable {g : Game}

def WhiteLift (g : Game) :=
  ∃ u, Legal g.pos u ∧ Safe .white (g.next u) ∧
    (u ∈ wn → ∀ v ∈ bn, Safe .white (duet initial u v))

def BlackCover :=
  ∀ u ∈ wn, (¬ AllP u) ∨ ∃ v ∈ bn, Safe .black (duet initial u v)

theorem whiteSafeIff (z : Game) : Safe .white z ↔ ¬ BlackWins z :=
  not_not.symm.trans (not_congr (ChessOutcomeDuality.win_iff (c := .white) (g := z))).symm

theorem covers : BlackCover ↔ ¬ KnightWin := by
  constructor
  · rintro h ⟨u,a,p,n⟩
    rcases h u a with np|⟨v,b,s⟩
    · exact np p
    · exact (twoValue a b .black).mp s (n v b)
  · intro no u a
    by_cases p : AllP u
    · right
      have n : ¬ ∀ v ∈ bn, Attack .black (cell u v) 2 := fun n => no ⟨u,a,p,n⟩
      push Not at n
      obtain ⟨v,b,t⟩ := n
      exact ⟨v,b,(twoValue a b .black).mpr t⟩
    · exact .inl p

theorem lifts (s : Screen g) : WhiteLift g ↔ Safe .white initial := by
  rw [whiteSafeIff,blackRoot]
  constructor
  · rintro ⟨u,l,h,f⟩ ⟨p,no⟩
    rw [whiteSafeIff] at h
    rcases (whiteLegal s u).mp l with a|a
    · exact h ((pawn s a .white).mpr (p u a))
    · exact no ⟨u,a,fun q => h ((knightValue s a).mpr q),
        fun ⟨v,b,t⟩ => (twoValue a b .white).mp (f a v b) t⟩
  · intro no
    by_cases p : PawnLoss
    · obtain ⟨u,a,h,k⟩ : Rescue := Classical.byContradiction fun n => no ⟨p,n⟩
      refine ⟨u,(whiteLegal s _).mpr (.inr a),(whiteSafeIff _).mpr
        (fun w => h ((knightValue s a).mp w)),fun _ v b => ?_⟩
      exact (twoValue a b .white).mpr (fun t => k ⟨v,b,t⟩)
    · unfold PawnLoss at p
      push Not at p
      obtain ⟨u,a,h⟩ := p
      refine ⟨u,(whiteLegal s _).mpr (.inl a),(whiteSafeIff _).mpr
        (fun w => h ((pawn s a .white).mp w)),?_⟩
      have disjoint : ∀ x ∈ wp, x ∉ wn := by decide +kernel
      exact fun b => (disjoint u a b).elim

theorem seven (s : Screen g) :
    (Guarantees .white (fun o => o ≠ .blackWins) initial ∧
     Guarantees .black (fun o => o ≠ .whiteWins) initial) ↔
    Draw g ∧ WhiteLift g ∧ BlackCover := by
  rw [lifts s,covers]
  change Draw initial ↔ _
  constructor
  · intro h
    obtain ⟨t,n,_⟩ := (reduction s).mp h
    exact ⟨t,h.1,n⟩
  · rintro ⟨t,h,n⟩
    refine ⟨h,Classical.byContradiction fun bad => ?_⟩
    exact ((whiteBridge s).mp (white_win.mpr bad)).elim
      (fun w => white_win.mp w t.2) n

theorem allPairs (s : Screen g) (d : Draw g)
    (pairs : ∀ u ∈ wn, ∀ v ∈ bn, Draw (duet initial u v)) : Draw initial := by
  apply (seven s).mpr
  refine ⟨d,?_,fun u a => .inr ⟨bWait,waiting.2,(pairs u a _ waiting.2).2⟩⟩
  have hold := d.1
  cases hold with
  | ended e _ => exact (s.live _ e).elim
  | claim _ _ h _ => exact (s.noClaim h).elim
  | move u _ _ l h => exact ⟨u,l,h,fun a v b => (pairs u a v b).1⟩
  | reply _ ne _ _ => exact (ne (by rw [s.start]; rfl)).elim

#print axioms covers
#print axioms lifts
#print axioms seven
#print axioms allPairs
end ChessReturnValue
