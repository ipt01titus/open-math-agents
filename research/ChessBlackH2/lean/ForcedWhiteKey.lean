import ForcedPrefix
namespace OwnCaptures.Forced
open OMA.S_wp_first_move_advantage_in_chess
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem posWhite : (endpoint .white).pos = position .white := by
  apply agree_eq
  decide +kernel

theorem keysWhite : distinct .white := by
  decide +kernel

#print axioms posWhite
#print axioms keysWhite
end OwnCaptures.Forced
