import LiveTour

/-! Winning-strategy tests for the actual initial game. -/
namespace ChessClockRows
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
open ChessKnightExcursion ChessBoundedSearch

set_option maxHeartbeats 13000000
set_option maxRecDepth 24000

def BlackWins (g : Game) := Guarantees .black (fun o => o = .blackWins) g
def Draw (g : Game) := Safe .white g ∧ Safe .black g
def KnightWin := ∃ u ∈ wn, AllP u ∧ AllN u
def Rescue := ∃ u ∈ wn, ¬ ReplyP u ∧ ¬ ReplyN u
def KnightGap := (∃ u ∈ wn, ¬ ReplyP u) ∧ ∀ u ∈ wn, ¬ ReplyP u → ReplyN u

/-- All live legal returns at or beyond clock 98 behave alike, even if the
    earlier positions are not distinct. Checkmate requires White to reset. -/
theorem lateReturn {g : Game} (same : g.pos = initial.pos)
    (past : ChessIrreversible.Past g) (live : ∀ o, ¬ Ended g o)
    (late : 98 ≤ g.clock) : WhiteWins g ↔ PawnWin := by
  constructor
  · intro w
    have a := ChessClockDefense.attack_of_forced_loss (c := .black) (g := g) w
    rw [same] at a
    have under : g.clock < 150 := by
      by_contra! h
      have m : ¬ Checkmate g.pos := fun mat => live _ (.inl ⟨mat,rfl⟩)
      exact live .draw (.inr ⟨m,rfl,.inr (.inr (.inr h))⟩)
    exact (whiteLate late under).mp a
  · rintro ⟨u,hu,a⟩
    have l : Legal g.pos u := by rw [same]; exact (white u).mpr (.inl hu)
    have src : g.pos.board u.src = some ⟨.white,.pawn⟩ := by
      rw [same]
      have check : wp.all (fun v => decide (initial.pos.board v.src = some ⟨.white,.pawn⟩)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp check u hu)
    have clear := ChessIrreversible.forget_pawn_move past l src
    refine .move u live (by rw [same]; rfl) l ?_
    apply (clear.guarantees _ _).mpr
    apply (ChessOutcomeDuality.win_iff (c := .black)).mpr
    apply (not_congr (ChessClockRoot.fresh .black (g.next u).pos (g.next u).clock)).mpr
    apply not_not.mpr
    change Attack .black (play g.pos u) (nextClock g.pos u g.clock)
    rw [same,wpClock hu]
    exact a

theorem lateBlackExclusion {g : Game} (same : g.pos = initial.pos)
    (late : 99 ≤ g.clock) : Safe .white g := by
  apply ChessClockDefense.safe_of_not_attack
  rw [same]
  exact blackClaim late

theorem whiteRoot : WhiteWins initial ↔ WhiteWins reached ∨ KnightWin := by
  rw [winExactly]
  rw [show WhiteWins initial ↔ Root .black 0 from (wins (d := .black) (k := 0)).symm]
  rw [whiteSplit (by decide : 0 < 150)]
  unfold KnightWin
  apply or_congr_right
  constructor
  · rintro ⟨u,a,h⟩; exact ⟨u,a,(knightRow a).mp h⟩
  · rintro ⟨u,a,h⟩; exact ⟨u,a,(knightRow a).mpr h⟩

theorem blackRoot : BlackWins initial ↔ PawnLoss ∧ ¬ Rescue := by
  rw [show BlackWins initial ↔ Root .white 0 from (wins (d := .white) (k := 0)).symm,
    blackSplit (by decide : 0 < 99)]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    rintro ⟨u,a,hp,hn⟩
    exact hn ((h u a).resolve_left hp)
  · rintro ⟨p,no⟩
    refine ⟨p,fun u a => ?_⟩
    by_cases q : ReplyP u
    · exact .inl q
    · exact .inr (show ReplyN u from Classical.byContradiction (fun n => no ⟨u,a,q,n⟩))

theorem lostBlackWin : BlackWins initial ∧ ¬ BlackWins (Shift 98) ↔ PawnLoss ∧ KnightGap := by
  rw [blackRoot,show BlackWins (Shift 98) ↔ Root .white 98 from (wins (d := .white) (k := 98)).symm,
    blackLate (by decide) (by decide)]
  constructor
  · rintro ⟨⟨p,no⟩,stop⟩
    have absent : ¬ ∀ u ∈ wn, ReplyP u := fun h => stop ⟨p,h⟩
    push Not at absent
    exact ⟨p,absent,fun u a q => Classical.byContradiction fun n => no ⟨u,a,q,n⟩⟩
  · rintro ⟨p,⟨u,a,n⟩,all⟩
    refine ⟨⟨p,?_⟩,fun h => n (h.2 u a)⟩
    rintro ⟨v,hv,np,nn⟩
    exact nn (all v hv np)

theorem exactDraw :
    (Guarantees .white (fun o => o ≠ .blackWins) initial ∧
     Guarantees .black (fun o => o ≠ .whiteWins) initial) ↔
    Draw reached ∧ ¬ KnightWin ∧ (PawnLoss → Rescue) := by
  have b : Safe .white initial ↔ ¬ BlackWins initial :=
    (not_not.symm.trans (not_congr (ChessOutcomeDuality.win_iff (c := .white) (g := initial))).symm)
  have w : Safe .black initial ↔ ¬ WhiteWins initial :=
    not_not.symm.trans (not_congr white_win).symm
  change Draw initial ↔ _
  unfold Draw
  rw [b,w,blackRoot,whiteRoot,white_win,not_or,not_not]
  constructor
  · rintro ⟨a,h,n⟩
    exact ⟨⟨whiteSafe,h⟩,n,fun p => Classical.byContradiction fun no => a ⟨p,no⟩⟩
  · rintro ⟨⟨_,h⟩,n,r⟩
    exact ⟨fun a => a.2 (r a.1),h,n⟩

#print axioms lateReturn
#print axioms lateBlackExclusion
#print axioms whiteRoot
#print axioms blackRoot
#print axioms lostBlackWin
#print axioms exactDraw
end ChessClockRows
