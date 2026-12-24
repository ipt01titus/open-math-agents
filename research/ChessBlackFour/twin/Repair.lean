import RepairBase
import TwinTrap

/-! Strike one move before contact. The two knight checks require a king
move, after which all continuations again admit a capture. Phase rules
adapted from ChessBlackH2/lean/OwnOpening.lean. -/
namespace OwnCaptures.Twin
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessBoundedSearch
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {d : Color} {g : Game} {m : Move} {n : Nat}

private theorem choose (t : g.pos.turn = d) (l : Legal g.pos m)
    (win : capture g.pos m → phases d n (g.next m))
    (quiet : ¬ capture g.pos m → phases d (n+1) (g.next m)) :
    phases d (n+1) g := by
  rw [phases]
  by_cases live : ∀ o, ¬ Ended g o
  · exact .move m live t l win quiet
  · push Not at live
    obtain ⟨o,e⟩ := live
    apply Phase.ended e
    rcases e with ⟨mat,_⟩|⟨_,rfl,_⟩
    · exact (mat.2 ⟨m,l⟩).elim
    · exact draw d

private theorem answerAll (t : g.pos.turn ≠ d)
    (win : ∀ m, Legal g.pos m → (∀ o, ¬ Ended g o) → phases d (n+1) (g.next m)) :
    phases d (n+1) g := by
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


private theorem direct (t : g.pos.turn = d) (ready : takes d g.pos) : phases d 1 g := by
  have good : ∀ m, can g.pos m → phases d 1 g :=
    fun m h => choose t h.2 (fun _ => trivial) (fun nc => (nc h.1).elim)
  rcases ready with h|h|h|h|h|h <;> exact good _ h

private theorem afterCheck (d : Color) (i : Bool)
    (t : g.pos.turn = d) (eq : g.pos = afterFork d i) : phases d 1 g := by
  have good := sidestep_works d i
  rw [← eq] at good
  refine choose t good.1 (fun cap => (good.2.1 cap).elim) (fun _ => ?_)
  have next : (g.next (sidestep d)).pos.turn = d.other := congrArg Color.other t
  apply answerAll (fun e => opp d (next.symm.trans e))
  intro m l _
  exact direct ((congrArg Color.other next).trans (opp2 d)) (good.2.2 m l)

theorem repair (d : Color) : phases d 2 (earlier d) := by
  obtain ⟨turn,move,safe⟩ := strike_works d
  refine choose turn move.2 (fun _ => ?_) (fun nc => (nc move.1).elim)
  have next : ((earlier d).next (strike d)).pos.turn = d.other := congrArg Color.other turn
  apply answerAll (fun e => opp d (next.symm.trans e))
  intro m l _
  have t : (((earlier d).next (strike d)).next m).pos.turn = d :=
    (congrArg Color.other next).trans (opp2 d)
  rcases safe m l with directMove | left | right
  · exact direct t directMove
  · rw [left.eq] at t ⊢
    exact afterCheck d false t rfl
  · rw [right.eq] at t ⊢
    exact afterCheck d true t rfl

theorem turning_point (d : Color) :
    phases d 2 (earlier d) ∧ ¬ phases d 2 (before d) :=
  ⟨repair d,(thresholds d false).2.1⟩

#print axioms repair
#print axioms turning_point
end OwnCaptures.Twin
