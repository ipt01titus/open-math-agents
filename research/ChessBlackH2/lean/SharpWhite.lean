import SharpOwn
namespace OwnCaptures.Sharp
open OMA.S_wp_first_move_advantage_in_chess
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
theorem checkedWhite : trace .white initial 0 (prefixMoves .white) := by
  decide +kernel
#print axioms checkedWhite
end OwnCaptures.Sharp
