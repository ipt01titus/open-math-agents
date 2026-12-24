import ForcedPrefix
namespace OwnCaptures.Forced
open OMA.S_wp_first_move_advantage_in_chess
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem posBlack : (endpoint .black).pos = position .black := by
  apply agree_eq
  decide +kernel

theorem keysBlack : distinct .black := by
  decide +kernel

#print axioms posBlack
#print axioms keysBlack
end OwnCaptures.Forced
