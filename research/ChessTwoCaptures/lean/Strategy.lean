import Check
import Transit

/-! Any opponent move either misses the protected squares, ends the
second stage safely, or admits the verified capturing response. -/
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessFiniteHorizon

variable {d : Color} {v w : Mode} {i j : Bool} {g : Game} {m : Move}

theorem afterHit (st : State d v i g.pos) (gate : gates d v g.pos)
    (l : Legal g.pos m) (h : Hit d (shell d v i) (play g.pos m) m.dst)
    (taken : capture g.pos m ↔ shell d v i m.dst ≠ none)
    (how : valid d v i m.dst) (go : CanGo d (g.next m)) :
    stages d (if capture g.pos m then extra v else extra v + 1) (g.next m) := by
  let a := (defending d v i m.dst).1
  let k := (defending d v i m.dst).2
  let r : Move := ⟨a,m.dst,none⟩
  let w := (follow d v i m.dst).1
  let j := (follow d v i m.dst).2
  have move : canTake d (shell d v i) m.dst a k := how.1
  have lm : Legal (g.next m).pos r := (TwoCapture.take h move).1
  have cap : capture (g.next m).pos r := (TwoCapture.take h move).2.1
  by_cases c : capture g.pos m
  · rw [if_pos c]
    by_cases first : firstPhase v = true
    · rw [extra,if_pos first]
      exact last_take h.turn lm cap
    · rw [extra,if_neg first,stages]
      exact fun _ mat => mat.2 ⟨r,lm⟩
  rw [if_neg c]
  by_cases first : firstPhase v = true
  · have no : shell d v i m.dst = none := by
      by_contra bad
      exact c (taken.mpr bad)
    have result : goesOn d v i m.dst a k w j := how.2 first no
    obtain ⟨ph,next,guarded⟩ := advance st gate l h move result
    apply ownStep h.turn lm
    intro live
    rw [if_pos cap,extra,if_pos first]
    have x := go r w j lm live next guarded
    simpa only [extra,ph,Bool.false_eq_true,if_false,Nat.zero_add] using x
  · rw [extra,if_neg first]
    exact last_take h.turn lm cap

theorem respond (st : State d v i g.pos) (gate : gates d v g.pos)
    (l : Legal g.pos m) (go : CanGo d (g.next m)) :
    stages d (if capture g.pos m then extra v else extra v + 1) (g.next m) := by
  by_cases n : inside d m.dst
  · obtain ⟨h,openSq,cap⟩ := inbound st l n
    by_cases stop : stopped d v i m.dst
    · obtain ⟨last,full,u⟩ := stop
      rw [if_pos (cap.mpr full),extra,last,if_neg (by decide : ¬ false = true),stages]
      exact fun _ => benign st l h u
    have trig : trigger d v i m.dst :=
      ⟨n,noKing st l,openSq,fun late => gate.1 late m l,stop⟩
    exact afterHit st gate l h cap (table d v i m.dst trig) go
  · obtain ⟨nc,fit⟩ := outside st l n
    rw [if_neg nc]
    have turn : (g.next m).pos.turn = d := (congrArg Color.other st.turn).trans (opp2 d)
    obtain ⟨r,w,j,leg,q,phase,state,late,nz⟩ := quiet turn fit
    apply ownStep turn leg
    intro live
    rw [if_neg q]
    have x := go r w j leg live state ⟨fun e => (late e).elim,fun e => (nz e).elim⟩
    simpa only [extra,phase] using x

theorem strategy (d : Color) (g : Game) (v : Mode) (i : Bool)
    (st : State d v i g.pos) (gate : gates d v g.pos) : stages d (extra v + 1) g := by
  induction eq : horizon g using Nat.strong_induction_on generalizing g v i with
  | h n ih =>
    apply otherStep (fun t => opp d (st.turn.symm.trans t))
    intro m l live
    apply respond st gate l
    intro r w j leg on next guarded
    have lt := lt_trans (horizon_decreases on leg) (horizon_decreases live l)
    rw [eq] at lt
    exact ih _ lt _ w j next guarded rfl

#print axioms strategy
end TwoCapture
