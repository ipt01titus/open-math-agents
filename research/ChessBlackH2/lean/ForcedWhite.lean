import ForcedPrefix
namespace OwnCaptures.Forced
open OMA.S_wp_first_move_advantage_in_chess
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem movesWhite : trace .white initial 0 (prefixMoves .white) := by
  decide +kernel
#print axioms movesWhite
end OwnCaptures.Forced
