import ChessRepetitionSpacing

namespace ChessRepetitionClock
open OMA.S_wp_first_move_advantage_in_chess ChessReachableHistory ChessIrreversible
open ChessRepetitionSpacing ChessExecutable ChessMoveDecisions

/-- Only the part of the history after the most recent capture or pawn move is needed. -/
def Ready (g : Game) := Past g ∧ ∃ h, Agrees g h ∧ Trace g.clock h

theorem fresh (p : Position) : Ready ⟨p,0,[]⟩ :=
  by
  refine ⟨?_,⟨p,0,[]⟩,⟨rfl,rfl,fun _ _ => rfl⟩,True.intro,rfl,Nat.zero_le _⟩
  intro _ h; cases h

theorem nextReady {g : Game} (ok : Ready g) {m : Move} (hm : Legal g.pos m) : Ready (g.next m) := by
  obtain ⟨past,h,eq,tr⟩ := ok
  refine ⟨past_next past hm,?_⟩
  by_cases reset : (g.next m).clock = 0
  · have a := ChessCompactSearch.next_agrees past hm
    rw [ChessCompactSearch.next,if_pos reset] at a
    refine ⟨_,a,?_⟩
    exact ⟨True.intro,by simp [reset],Nat.le_refl _⟩
  · have clock : (g.next m).clock = g.clock+1 := by
      simp only [Game.next] at reset ⊢
      split <;> simp_all
    exact ⟨_,eq.next m hm,clock ▸ tr.next (eq.pos ▸ hm)⟩

theorem compactReady {g : Game} (ok : Ready g) {m : Move} (hm : Legal g.pos m) :
    Ready (ChessCompactSearch.next g m) := by
  by_cases reset : (g.next m).clock = 0
  · simpa only [ChessCompactSearch.next, reset, if_true] using fresh (g.next m).pos
  · simpa only [ChessCompactSearch.next, if_neg reset] using nextReady ok hm

theorem afterPlay {g h n} (path : ChessPawnRoomLine.Played g n h) (ok : Ready g) : Ready h := by
  induction path with
  | stop => exact ok
  | move m _ hm _ ih => exact ih (nextReady ok hm)

theorem repetition {g k} (ok : Ready g) (hit : Repeated k g) : 4*k ≤ g.clock+4 := by
  obtain ⟨_,_,eq,tr⟩ := ok
  exact ChessRepetitionSpacing.repetition tr ((eq.repeated _).mp hit)

theorem claim {g} (ok : Ready g) (hit : CanClaimDraw g) : 7 ≤ g.clock := by
  obtain ⟨_,_,eq,tr⟩ := ok
  exact ChessRepetitionSpacing.claim tr (eq.claimForward hit)

theorem clockStep {g h n} (path : ChessPawnRoomLine.Played g n h) : h.clock ≤ g.clock+n := by
  induction path with
  | stop => simp
  | @move g h n m _ _ _ ih =>
    have step : (g.next m).clock ≤ g.clock+1 := by simp only [Game.next]; split <;> omega
    omega

theorem quietWindow {g h n} (ok : Ready g) (zero : g.clock = 0)
    (path : ChessPawnRoomLine.Played g n h) :
    (CanClaimDraw h → 7 ≤ n) ∧ (∀ k, Repeated k h → 4*k ≤ n+4) := by
  have cap := clockStep path
  have ready := afterPlay path ok
  constructor
  · intro hit; have := claim ready hit; omega
  · intro k hit; have := repetition ready hit; omega

#print axioms claim
#print axioms repetition
#print axioms quietWindow
end ChessRepetitionClock
