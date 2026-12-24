import Response
import Take
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess FirstCapture

def valid (d : Color) (v : Mode) (i : Bool) (s : Square) :=
  let (a,k) := defending d v i s
  let (w,j) := follow d v i s
  canTake d (shell d v i) s a k ∧
    (firstPhase v = true → shell d v i s = none → goesOn d v i s a k w j)
instance (d : Color) (v : Mode) (i : Bool) (s : Square) : Decidable (valid d v i s) := by
  unfold valid
  dsimp only
  infer_instance

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 65536 in
theorem table (d : Color) : ∀ (v : Mode) (i : Bool) (s : Square),
    trigger d v i s → valid d v i s := by
  cases d <;> decide +kernel
#print axioms table
end TwoCapture
