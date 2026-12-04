import ChessBareRows11722
import ChessBareSafe00762
import ChessBareSafe01762
import ChessBareSafe02669
import ChessBareSafe02752
import ChessBareSafe11194
import ChessBareSafe11694

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem safe11722 : Safe .white (position 0x7000000400000c0000c0c60600006000006000000000005410000 .black) := step11722 safe3086 safe3221 safe11587 safe2684 safe796 safe2050 safe11719
theorem safe11723 : Safe .white (position 0x7000000c00000c4000c0c60600006000006000000000005410000 .white) := step11723 safe11722
end ChessBareStrategy
