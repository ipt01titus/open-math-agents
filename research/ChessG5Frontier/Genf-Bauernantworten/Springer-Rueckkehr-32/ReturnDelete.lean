import ReturnPairs

/-! Exact removal of bad second moves from a first-move win test.
    The returned position and the ordinary start are both covered. -/
namespace ChessReturnTempo
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
open ChessRankSwap ChessClockRows ChessKnightExcursion

set_option maxHeartbeats 13000000
set_option maxRecDepth 24000

def tick (u : Move) := nextClock initial.pos u 0
def time2 (u v : Move) := nextClock (first u) v (tick u)
def RowWin (u : Move) := Attack .black (first u) (tick u)
def Continue (u v x : Move) :=
  Attack .black (play (cell u v) x) (nextClock (cell u v) x (time2 u v))

private theorem reply {u : Move} (a : RowWin u) {v : Move} (l : Legal (first u) v) :
    Attack .black (cell u v) (time2 u v) := by
  unfold RowWin at a
  cases a with
  | mate _ m => exact (m.2 ⟨v,l⟩).elim
  | own _ nt _ _ _ => exact (nt rfl).elim
  | reply _ _ _ _ h => exact h v l

private theorem fixed {p : Position} {x : Move} (z : nextClock p x 0 = 0) (k) :
    nextClock p x k = 0 := by unfold nextClock at *; split <;> simp_all

theorem singleClock (f : Fin 8) : tick (single f) = 0 := by
  have full : ∀ i : Fin 8, tick (single i) = 0 := by decide +kernel
  exact full f

/-- If u is a winning first move, completing the push on *any* file f
    after 1.S(f) mirror(u) is an outright loss for White. -/
theorem reversedWin {u : Move} (l : Legal initial.pos u) (a : RowWin u) (f : Fin 8) :
    BlackWins (completed f u) ∧ ¬ Continue (single f) (mv u) (finishPawn f) := by
  obtain ⟨_,lv,_,_,reset,z,endClock,hist,mirror⟩ := pair f l
  have h := reply a lv
  unfold time2 at h
  rw [fixed reset] at h
  have b : Attack .white (completed f u).pos 0 :=
    (ChessClockSame.attack_iff mirror).mp (attackF h)
  have bd : BlackWins (completed f u) := by
    apply (ChessOutcomeDuality.win_iff (c := .white)).mpr
    change ¬ Safe .white (completed f u)
    rw [outcome .white _ (of_distinct .white hist),endClock,not_not]
    exact b
  refine ⟨bd,fun opposite => ?_⟩
  unfold Continue time2 at opposite
  rw [singleClock] at opposite
  change Attack .black (completed f u).pos
    (nextClock (slow f u).pos (finishPawn f) (nextClock (first (single f)) (mv u) 0)) at opposite
  rw [z] at opposite
  have w : WhiteWins (completed f u) := by
    rw [white_win,outcome .black _ (of_distinct .black hist),endClock,not_not]
    exact opposite
  obtain ⟨_,hw,hb⟩ := ChessClockDefense.compatible (c := .white) w bd
  have bad : Outcome.whiteWins = Outcome.blackWins := hw.symm.trans hb
  cases bad

def Allowed (c : Move → Prop) (u v x : Move) : Prop :=
  ∀ f, u = single f → x = finishPawn f → ¬ c (mv v)

/-- Replies and alternative moves stay unrestricted except at a
    single pawn push followed by its one-step completion. -/
def Restricted (c : Move → Prop) (u : Move) : Prop :=
  ∀ v, Legal (first u) v → ∃ x, Legal (cell u v) x ∧ Allowed c u v x ∧ Continue u v x

theorem restricted_sound {c : Move → Prop} {u : Move}
    (l : Legal initial.pos u) (h : Restricted c u) : RowWin u := by
  have bound : tick u ≤ 1 := by unfold tick nextClock; split <;> omega
  apply Attack.reply rfl ⟨_,(pair 0 l).2.1⟩ (by omega)
  · intro v _
    unfold nextClock; split <;> omega
  · intro v lv
    obtain ⟨x,lx,_,a⟩ := h v lv
    exact .own x (by intro eq; cases eq) (by unfold nextClock; split <;> omega) lx a

theorem restricted_complete {c : Move → Prop} {u : Move} (a : RowWin u)
    (cert : ∀ v, c v → Legal initial.pos v ∧ RowWin v) : Restricted c u := by
  intro v lv
  have won := reply a lv
  cases won with
  | mate t _ => cases t
  | reply t _ _ _ _ => cases t
  | own x _ _ lx afterX =>
    refine ⟨x,lx,?_,afterX⟩
    rintro f rfl rfl member
    obtain ⟨l,w⟩ := cert (mv v) member
    have deny := (reversedWin l w f).2
    rw [mv2] at deny
    exact deny afterX

/-- Conditioning the deletion on the very opener under test makes
    the test exact without knowing the value of a single opening. -/
def Pruned (u : Move) := Restricted (fun v => v = u) u

theorem deletion {u : Move} (l : Legal initial.pos u) : RowWin u ↔ Pruned u := by
  constructor
  · exact fun a => restricted_complete a (by rintro _ rfl; exact ⟨l,a⟩)
  · exact fun h => restricted_sound l h

theorem forbidden_iff (u v x : Move) :
    ¬ Allowed (fun r => r = u) u v x ↔
      ∃ f, u = single f ∧ v = mv (single f) ∧ x = finishPawn f := by
  constructor
  · intro h
    unfold Allowed at h
    push Not at h
    obtain ⟨f,rfl,rfl,eq⟩ := h
    exact ⟨f,rfl,by rw [← eq,mv2],rfl⟩
  · rintro ⟨f,rfl,rfl,rfl⟩ good
    exact good f rfl rfl (mv2 _)

theorem pawnTest : PawnWin ↔ ∃ u ∈ wp, Pruned u := by
  constructor
  · rintro ⟨u,h,a⟩
    refine ⟨u,h,(deletion ((white u).mpr (.inl h))).mp ?_⟩
    unfold RowWin tick
    rw [wpClock h]; exact a
  · rintro ⟨u,h,r⟩
    have a := (deletion ((white u).mpr (.inl h))).mpr r
    unfold RowWin tick at a
    rw [wpClock h] at a
    exact ⟨u,h,a⟩

theorem tourTest : WhiteWins reached ↔ ∃ u ∈ wp, Pruned u :=
  winExactly.trans pawnTest

theorem startTest : WhiteWins initial ↔ ∃ u ∈ openings, Pruned u := by
  rw [show WhiteWins initial ↔ Root .black 0 from (wins (d := .black) (k := 0)).symm]
  constructor
  · intro w
    unfold Root at w
    cases w with
    | mate t _ => cases t
    | reply t _ _ _ _ => cases t
    | own u _ _ l h => exact ⟨u,(exactList_spec verified.1 u).mp l,(deletion l).mp h⟩
  · rintro ⟨u,mem,pr⟩
    have l := (exactList_spec verified.1 u).mpr mem
    exact .own u (by decide : initial.pos.turn ≠ Color.black) (by decide : 0 < 150) l ((deletion l).mpr pr)

#print axioms reversedWin
#print axioms restricted_complete
#print axioms deletion
#print axioms forbidden_iff
#print axioms pawnTest
#print axioms tourTest
#print axioms startTest
end ChessReturnTempo
