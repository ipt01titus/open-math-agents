import ChessMateDag

namespace ChessMasterFriesMate
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessMateDag
def b0 := ChessDefenseAdvance.packed 0x700900020000c0605c008c0000c00000606000000009060000060003000100 .black false false false false none
def b1 := ChessDefenseAdvance.packed 0x900000020c0605c708c0000c00000606000000009060000060003000100 .black false false false false none
def b2 := ChessDefenseAdvance.packed 0x7900000020c0605c008c0000c00000606000000009060000060003000100 .black false false false false none
def b3 := ChessDefenseAdvance.packed 0x7009000b0000c0625c008c0000c00000606000000009060000060003000100 .white false false false false none
def b4 := ChessDefenseAdvance.packed 0x900020000c0605c708c0000c00000606000000009060000060003000100 .white false false false false none
def b5 := ChessDefenseAdvance.packed 0x7900020000c0605c008c0000c00000606000000009060000060003000100 .white false false false false none
def b6 := ChessDefenseAdvance.packed 0x900020700c0605c008c0000c00000606000000009060000060003000100 .black false false false false none
def b7 := ChessDefenseAdvance.packed 0x9000b0700c0625c008c0000c00000606000000009060000060003000100 .white false false false false none
def b8 := ChessDefenseAdvance.packed 0x9000b7000c0625c008c0000c00000606000000009060000060003000100 .black false false false false none
def b9 := ChessDefenseAdvance.packed 0x9000b7000c0605c008c0000c00000606000000029060000060003000100 .white false false false false none
theorem m0 : Good 0 b0 := leaf (by decide) (by decide) (by decide)
theorem m1 : Good 0 b1 := leaf (by decide) (by decide) (by decide)
theorem m2 : Good 0 b2 := leaf (by decide) (by decide) (by decide)
theorem m3 : Good 1 b3 := pick (m := ⟨(6,5),(6,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m0
theorem m4 : Good 1 b4 := pick (m := ⟨(6,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m1
theorem m5 : Good 1 b5 := pick (m := ⟨(6,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m2
private def es6 : List Edge := [⟨⟨(4,6),(3,7),none⟩,b5,1⟩, ⟨⟨(4,6),(3,5),none⟩,b4,1⟩]
theorem m6 : Good 2 b6 :=
  reply (sample := ⟨(4,6),(3,7),none⟩) 1 es6 (by decide) (by decide) (by decide) (by decide)
    (.cons m5 (.cons m4 (.nil)))
theorem m7 : Good 3 b7 := pick (m := ⟨(6,5),(6,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m6
private def es8 : List Edge := [⟨⟨(5,6),(5,7),none⟩,b3,1⟩, ⟨⟨(5,6),(4,6),none⟩,b7,3⟩]
theorem m8 : Good 4 b8 :=
  reply (sample := ⟨(5,6),(5,7),none⟩) 3 es8 (by decide) (by decide) (by decide) (by decide)
    (.cons m3 (.cons m7 (.nil)))
theorem m9 : Good 5 b9 := pick (m := ⟨(3,2),(6,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m8
#print axioms m9
end ChessMasterFriesMate
