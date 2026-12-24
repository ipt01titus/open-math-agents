import OwnCaptures
import Strategy

/-!
The first defender-capture phase is unconditional. The strategy is the
two-knight opening from TwoCapture. Until this side's first capture, every
opposing move that enters the shield receives an immediate legal capture.
A legal capture is also available on the only early hostile capture.
-/
namespace OwnCaptures
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessBoundedSearch
open TwoCapture ChessFiniteHorizon

variable {d : Color} {g : Game} {m : Move}

private theorem choose (t : g.pos.turn = d) (l : Legal g.pos m)
    (win : (∀ o, ¬ Ended g o) → ¬ capture g.pos m → phases d 1 (g.next m)) :
    phases d 1 g := by
  rw [phases]
  by_cases live : ∀ o, ¬ Ended g o
  · exact .move m live t l (fun _ => trivial) (win live)
  · push Not at live
    obtain ⟨o,e⟩ := live
    apply Phase.ended e
    rcases e with ⟨mat,_⟩|⟨_,rfl,_⟩
    · exact (mat.2 ⟨m,l⟩).elim
    · exact draw d

private theorem answerAll (t : g.pos.turn ≠ d)
    (win : ∀ m, Legal g.pos m → (∀ o, ¬ Ended g o) → phases d 1 (g.next m)) :
    phases d 1 g := by
  rw [phases]
  by_cases live : ∀ o, ¬ Ended g o
  · exact .reply live t (fun m l => win m l live)
  · push Not at live
    obtain ⟨o,e⟩ := live
    apply Phase.ended e
    rcases e with ⟨_,rfl⟩|⟨_,rfl,_⟩
    · rw [opposite t,opp2]
      cases d <;> simp [nonloss,winOf,Color.other]
    · exact draw d

theorem shuttle (v : Mode) (i : Bool)
    (st : State d v i g.pos) (early : firstPhase v = true) : phases d 1 g := by
  induction eq : horizon g using Nat.strong_induction_on generalizing g v i with
  | h n ih =>
    apply answerAll (fun t => opp d (st.turn.symm.trans t))
    intro m l live
    by_cases insideSq : TwoCapture.inside d m.dst
    · obtain ⟨hit,openSq,_⟩ := inbound st l insideSq
      have trig : trigger d v i m.dst := by
        refine ⟨insideSq,noKing st l,openSq,?_,?_⟩
        · intro late; rw [late] at early; contradiction
        · intro stop; rw [stop.1] at early; contradiction
      obtain ⟨legal,cap,_⟩ := TwoCapture.take hit (table d v i m.dst trig).1
      exact choose hit.turn legal (fun _ nc => (nc cap).elim)
    · obtain ⟨_,fit⟩ := outside st l insideSq
      have turn : (g.next m).pos.turn = d := (congrArg Color.other st.turn).trans (opp2 d)
      obtain ⟨r,w,j,leg,_,phase,state,_⟩ := quiet turn fit
      apply choose turn leg
      intro active _
      have lt := lt_trans (horizon_decreases active leg) (horizon_decreases live l)
      rw [eq] at lt
      exact ih _ lt w j state (phase.trans early) rfl

private theorem setupPhase (r : Ready d g.pos)
    (t : AfterFirst d (play g.pos (first d))) : phases d 1 g := by
  apply choose r.1 r.2.1
  intro _ _
  have who : (g.next (first d)).pos.turn = d.other := congrArg Color.other r.1
  apply answerAll (fun x => opp d (who.symm.trans x))
  intro m l _
  have back : ((g.next (first d)).next m).pos.turn = d :=
    (congrArg Color.other who).trans (opp2 d)
  have a := t m l
  unfold answer at a
  split at a
  · exact choose back a.1 (fun _ nc => (nc a.2).elim)
  · exact choose back a.1 (fun _ _ => shuttle 0 false (init a.2.2) rfl)

theorem first_own_capture (d : Color) : phases d 1 initial := by
  cases d with
  | white => exact setupPhase white_ready white_setup
  | black =>
    apply answerAll (by decide)
    exact fun m l _ => setupPhase (black_ready m l).2 (black_setup m l)

#print axioms first_own_capture
end OwnCaptures
