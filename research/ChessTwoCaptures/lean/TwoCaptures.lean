import Strategy
import ExtraStart

/-! The second capture barrier from the ordinary starting position.
There is no ply cutoff. The two defenders use separate strategies. -/
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess FirstCapture

theorem stage_two (d : Color) : stages d 2 initial := by
  apply strong_start
  intro g s e
  have gate : gates d 0 g.pos := by
    refine ⟨fun h => ?_,fun _ m l land r l2 => noD s e l land l2⟩
    contradiction
  exact strategy d g 0 false (init s) gate

theorem both_sides :
    Through .white (Through .white (Unmated .white)) initial ∧
    Through .black (Through .black (Unmated .black)) initial :=
  ⟨stage_two .white,stage_two .black⟩

#print axioms stage_two
#print axioms both_sides
end TwoCapture
