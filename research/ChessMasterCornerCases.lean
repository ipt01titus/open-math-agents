import ChessMasterCornerCache
import ChessDefenseAdvance

namespace ChessMasterCornerCases
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessMasterCornerCache ChessMasterRookPawn
private def whiteA := ChessDefenseAdvance.packed 0x700000000000001000000000640000000000000000000000000000000 .black false false false false none
private def whiteH := ChessDefenseAdvance.packed 0x7000000000000000001000006000000000000004000000000000000000000000 .black false false false false none
private def blackA := ChessDefenseAdvance.packed 0xa00000000000000c000007000000000000000001 .white false false false false none
private def blackH := ChessDefenseAdvance.packed 0xac0000000007000000000000010000000 .white false false false false none
private def startingPawn := ChessDefenseAdvance.packed 0x700000000000001000000000040000000000000000000000600000000 .black false false false false none
private def afterDouble := ChessDefenseAdvance.packed 0x700000000000001000000000040000006000000000000000000000000 .black false false false false (some (0,2))
private def matchingBishop := ChessDefenseAdvance.packed 0x700000000000001000000000604000000000000000000000000000000 .black false false false false none
private def distantKing := ChessDefenseAdvance.packed 0x1070000000640000000000000000000000000000000 .black false false false false none
private def knightPawn := ChessDefenseAdvance.packed 0x700000000000001000000006040000000000000000000000000000000 .black false false false false none
theorem examples : hit whiteA = true ∧ hit whiteH = true ∧ hit blackA = true ∧ hit blackH = true ∧
    hit startingPawn = true ∧ hit afterDouble = true ∧ hit matchingBishop = false ∧
    hit distantKing = false ∧ hit knightPawn = false := by decide +kernel
#print axioms examples
end ChessMasterCornerCases
