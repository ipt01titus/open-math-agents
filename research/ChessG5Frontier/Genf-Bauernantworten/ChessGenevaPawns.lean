import ChessGenevaKnights
namespace ChessGenevaPawns
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessPawnRepairs ChessPawnChain
open ChessSparseCandidates ChessRankSwap ChessPawnScores ChessGenevaKnights
set_option maxRecDepth 16384
set_option maxHeartbeats 160000000

def Uniform (f : File) : Prop :=
  ∀ u, Legal opening.pos u → Safe .black (fastEnd opening f u)

private theorem reset {g : Game} {m : Move} (hist : ChessIrreversible.Past g)
    (leg : Legal g.pos m) (zero : (g.next m).clock = 0) (c : Color) :
    Safe c (g.next m) ↔ Safe c ⟨(g.next m).pos,0,[]⟩ :=
  (ChessClockRoot.after_reset hist leg zero c).trans (ChessClockRoot.fresh c _ 0).symm

theorem uniformDraw {f : File} (ok : test opening f = true) (holds : Uniform f) :
    Safe .white opening ∧ Safe .black opening := by
  obtain ⟨⟨start,fast⟩,pairs⟩ : (decide (Legal opening.pos (whiteMove (s f)) ∧ Legal (slow opening f).pos (mv (whiteMove (s f)))) = true ∧
      allLegal opening.pos (fun u => decide (Legal (opening.next u).pos (blackMove (d f)))) = true) ∧
      allLegal (slow opening f).pos (fun v => !decide (Legal (slow opening f).pos v) || pair opening f v) = true := by
    simpa only [ChessPawnChain.test,Bool.and_eq_true] using ok
  obtain ⟨leg,probe⟩ := of_decide_eq_true start
  have hist : ChessIrreversible.Past opening :=
    ChessIrreversible.past_next (ChessIrreversible.past_next ChessIrreversible.initial_past (legal (d 4) (d 4)).1) (legal (d 4) (d 4)).2
  constructor
  · apply pick rfl leg
    apply face (m := mv (whiteMove (s f))) (by intro eq; cases eq) probe
    intro v lv
    have pv := (allLegal_spec ..).mp pairs v lv
    have good : pair opening f v = true := by simpa [lv] using pv
    obtain ⟨facts,same⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨lu,lf,ls,zf,zs⟩ := of_decide_eq_true facts
    apply pick rfl ls
    have fromFast := (reset (ChessIrreversible.past_next hist lu) lf zf .black).mp (holds _ lu)
    have sw := (ChessRankSwap.freshSwap .black _ 0).mpr fromFast
    apply (reset (ChessIrreversible.past_next (ChessIrreversible.past_next hist leg) lv) ls zs .white).mpr
    change Safe .white ⟨(slowEnd opening f v).pos,0,[]⟩
    change Safe .white ⟨pos (fastEnd opening f (mv v)).pos,0,[]⟩ at sw
    unfold Safe at sw ⊢
    rw [ChessClockRoot.fresh] at sw ⊢
    exact (not_congr (ChessClockSame.attack_iff (ChessFrontierSame.sound same))).mp sw
  · apply face (m := whiteMove (s f)) (by intro eq; cases eq) leg
    intro u lu
    exact pick rfl (of_decide_eq_true ((allLegal_spec ..).mp fast u lu)) (holds _ lu)

def fresh : Game := ⟨ChessGenevaKnights.board, 0, []⟩
theorem testC : test opening 2 = true := by
  rw [sameTest (h := fresh) actual (by decide +kernel)]
  decide +kernel
theorem testG : test opening 6 = true := by
  rw [sameTest (h := fresh) actual (by decide +kernel)]
  decide +kernel
theorem drawFromEither (hold : Uniform 2 ∨ Uniform 6) :
    Safe .white opening ∧ Safe .black opening :=
  hold.elim (uniformDraw testC) (uniformDraw testG)

#print axioms uniformDraw
#print axioms drawFromEither
end ChessGenevaPawns
