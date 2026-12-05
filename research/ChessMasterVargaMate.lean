import ChessMateDag

namespace ChessMasterVargaMate
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessMateDag
def b0 := ChessDefenseAdvance.packed 0x1000000002700000000000000000000000c00000000 .black false false false false none
def b1 := ChessDefenseAdvance.packed 0x10000000027000000000000000c0000000000000000 .black false false false false none
def b2 := ChessDefenseAdvance.packed 0x1000000002700000000000000000000000a .black false false false false none
def b3 := ChessDefenseAdvance.packed 0x1000000002700000000000000000000000b .black false false false false none
def b4 := ChessDefenseAdvance.packed 0x10000000027000000000000000000000008 .black false false false false none
def b5 := ChessDefenseAdvance.packed 0x10000000027000000000000000000000009 .black false false false false none
def b6 := ChessDefenseAdvance.packed 0x10000000027000000000000000c00000000 .black false false false false none
def b7 := ChessDefenseAdvance.packed 0x1270000000000000000000000000000000a .black false false false false none
def b8 := ChessDefenseAdvance.packed 0x1270000000000000000000000000000000b .black false false false false none
def b9 := ChessDefenseAdvance.packed 0x12700000000000000000000000000000008 .black false false false false none
def b10 := ChessDefenseAdvance.packed 0x12700000000000000000000000000000009 .black false false false false none
def b11 := ChessDefenseAdvance.packed 0x12700000000000000000000000c00000000 .black false false false false none
def b12 := ChessDefenseAdvance.packed 0x270000010000000000000000000000000c00000000 .black false false false false none
def b13 := ChessDefenseAdvance.packed 0x1270000000000000000000000000000000c00000000 .black false false false false none
def b14 := ChessDefenseAdvance.packed 0x12700000000000000000000000c0000000000000000 .black false false false false none
def b15 := ChessDefenseAdvance.packed 0x127000000000000000c000000000000000000000000 .black false false false false none
def b16 := ChessDefenseAdvance.packed 0x270000010000000000000000000000000c0000000000000000 .black false false false false none
def b17 := ChessDefenseAdvance.packed 0x1000000000700000000000000200000000c00000000 .white false false false false none
def b18 := ChessDefenseAdvance.packed 0x10000000007000000000000000c0000002000000000 .white false false false false none
def b19 := ChessDefenseAdvance.packed 0x10000000007000000000000002c0000000000000000 .white false false false false none
def b20 := ChessDefenseAdvance.packed 0x1000000000700000000000000200000000a .white false false false false none
def b21 := ChessDefenseAdvance.packed 0x1000000000700000000000000200000000b .white false false false false none
def b22 := ChessDefenseAdvance.packed 0x10000000007000000000000002000000008 .white false false false false none
def b23 := ChessDefenseAdvance.packed 0x10000000007000000000000002000000009 .white false false false false none
def b24 := ChessDefenseAdvance.packed 0x10000000007000000000000002c00000000 .white false false false false none
def b25 := ChessDefenseAdvance.packed 0x1070000000000000020000000000000000a .white false false false false none
def b26 := ChessDefenseAdvance.packed 0x1070000000000000020000000000000000b .white false false false false none
def b27 := ChessDefenseAdvance.packed 0x10700000000000000200000000000000008 .white false false false false none
def b28 := ChessDefenseAdvance.packed 0x10700000000000000200000000000000009 .white false false false false none
def b29 := ChessDefenseAdvance.packed 0x1070000000000000000000000200000000a .white false false false false none
def b30 := ChessDefenseAdvance.packed 0x1070000000000000000000000200000000b .white false false false false none
def b31 := ChessDefenseAdvance.packed 0x10700000000000000000000002000000008 .white false false false false none
def b32 := ChessDefenseAdvance.packed 0x10700000000000000000000002000000009 .white false false false false none
def b33 := ChessDefenseAdvance.packed 0x10700000000000000000000002c00000000 .white false false false false none
def b34 := ChessDefenseAdvance.packed 0x10700000200000000000000000c0000000000000000 .white false false false false none
def b35 := ChessDefenseAdvance.packed 0x1070000000000000000000000200000000c00000000 .white false false false false none
def b36 := ChessDefenseAdvance.packed 0x10700000000000000000000002c0000000000000000 .white false false false false none
def b37 := ChessDefenseAdvance.packed 0x107000000000000000c000000000000002000000000 .white false false false false none
def b38 := ChessDefenseAdvance.packed 0x70000010000000000000000200000000c00000000 .white false false false false none
def b39 := ChessDefenseAdvance.packed 0x70000010000000000000000000000002c00000000 .white false false false false none
def b40 := ChessDefenseAdvance.packed 0x70000010000000000000000000000002c0000000000000000 .white false false false false none
def b41 := ChessDefenseAdvance.packed 0x10000000007000000000000002c0000000000000000 .black false false false false none
def b42 := ChessDefenseAdvance.packed 0x100000000070000000c000000000000002000000000 .black false false false false none
def b43 := ChessDefenseAdvance.packed 0x10000000007000000000000002c00000000 .black false false false false none
def b44 := ChessDefenseAdvance.packed 0x10700000000000000200000000c00000000 .black false false false false none
def b45 := ChessDefenseAdvance.packed 0x10700000000000000000000002c00000000 .black false false false false none
def b46 := ChessDefenseAdvance.packed 0x107000002000000000c000000000000000000000000 .black false false false false none
def b47 := ChessDefenseAdvance.packed 0x10700000000000000000000002c0000000000000000 .black false false false false none
def b48 := ChessDefenseAdvance.packed 0x100000000007000000000000002c00000000 .white false false false false none
def b49 := ChessDefenseAdvance.packed 0x100700000000000000200000000c00000000 .white false false false false none
def b50 := ChessDefenseAdvance.packed 0x100700000000000000000000002c00000000 .white false false false false none
def b51 := ChessDefenseAdvance.packed 0x1007000000000000002c0000000000000000 .white false false false false none
def b52 := ChessDefenseAdvance.packed 0x10070000000c000000000000002000000000 .white false false false false none
def b53 := ChessDefenseAdvance.packed 0x1007000002000000000c000000000000000000000000 .white false false false false none
def b54 := ChessDefenseAdvance.packed 0x700001000000000000000002c0000000000000000 .white false false false false none
def b55 := ChessDefenseAdvance.packed 0x1000000002700000000c000000000000000000000000 .black false false false false none
def b56 := ChessDefenseAdvance.packed 0x1000000002070000000c000000000000000000000000 .black false false false false none
def b57 := ChessDefenseAdvance.packed 0x1070000000000000002c0000000000000000 .black false false false false none
def b58 := ChessDefenseAdvance.packed 0x100000000070000000000000002c00000000 .black false false false false none
def b59 := ChessDefenseAdvance.packed 0x10000000007c000000000000002000000000 .black false false false false none
def b60 := ChessDefenseAdvance.packed 0x1007000000000000002c0000000000000000 .black false false false false none
def b61 := ChessDefenseAdvance.packed 0x1000000000700000000c000000000000020000000000 .white false false false false none
def b62 := ChessDefenseAdvance.packed 0x1000000000070000000c000000000000020000000000 .white false false false false none
def b63 := ChessDefenseAdvance.packed 0x1070000000000000000c0000020000000000 .white false false false false none
def b64 := ChessDefenseAdvance.packed 0x100000000070000000000000020c00000000 .white false false false false none
def b65 := ChessDefenseAdvance.packed 0x10000000007c000000000000020000000000 .white false false false false none
def b66 := ChessDefenseAdvance.packed 0x1007000000000000000c0000020000000000 .white false false false false none
def b67 := ChessDefenseAdvance.packed 0x1000000000700000000c0000020000000000 .black false false false false none
def b68 := ChessDefenseAdvance.packed 0x10000000000c000000070000020000000000 .black false false false false none
def b69 := ChessDefenseAdvance.packed 0x100000000000000000700000000c0000020000000000 .white false false false false none
def b70 := ChessDefenseAdvance.packed 0x1000000000000000000c000000070000020000000000 .white false false false false none
def b71 := ChessDefenseAdvance.packed 0x1000000000000000007c000000000000020000000000 .black false false false false none
def b72 := ChessDefenseAdvance.packed 0x100000000007c000000000000020000000000 .white false false false false none
def b73 := ChessDefenseAdvance.packed 0x100000000000c000000070000020000000000 .black false false false false none
def b74 := ChessDefenseAdvance.packed 0x100000000000c0000000700000c0000000020 .white false false false false none
def b75 := ChessDefenseAdvance.packed 0x100000000000c00000c070000000000000020 .black false false false false none
def b76 := ChessDefenseAdvance.packed 0x1000000000000c00000c070000000000000020 .white false false false false none
theorem m0 : Good 0 b0 := leaf (by decide) (by decide) (by decide)
theorem m1 : Good 0 b1 := leaf (by decide) (by decide) (by decide)
theorem m2 : Good 0 b2 := leaf (by decide) (by decide) (by decide)
theorem m3 : Good 0 b3 := leaf (by decide) (by decide) (by decide)
theorem m4 : Good 0 b4 := leaf (by decide) (by decide) (by decide)
theorem m5 : Good 0 b5 := leaf (by decide) (by decide) (by decide)
theorem m6 : Good 0 b6 := leaf (by decide) (by decide) (by decide)
theorem m7 : Good 0 b7 := leaf (by decide) (by decide) (by decide)
theorem m8 : Good 0 b8 := leaf (by decide) (by decide) (by decide)
theorem m9 : Good 0 b9 := leaf (by decide) (by decide) (by decide)
theorem m10 : Good 0 b10 := leaf (by decide) (by decide) (by decide)
theorem m11 : Good 0 b11 := leaf (by decide) (by decide) (by decide)
theorem m12 : Good 0 b12 := leaf (by decide) (by decide) (by decide)
theorem m13 : Good 0 b13 := leaf (by decide) (by decide) (by decide)
theorem m14 : Good 0 b14 := leaf (by decide) (by decide) (by decide)
theorem m15 : Good 0 b15 := leaf (by decide) (by decide) (by decide)
theorem m16 : Good 0 b16 := leaf (by decide) (by decide) (by decide)
theorem m17 : Good 1 b17 := pick (m := ⟨(1,2),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m0
theorem m18 : Good 1 b18 := pick (m := ⟨(1,1),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m1
theorem m19 : Good 1 b19 := pick (m := ⟨(1,2),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m1
theorem m20 : Good 1 b20 := pick (m := ⟨(1,1),(1,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m2
theorem m21 : Good 1 b21 := pick (m := ⟨(1,1),(1,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m3
theorem m22 : Good 1 b22 := pick (m := ⟨(1,1),(1,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m4
theorem m23 : Good 1 b23 := pick (m := ⟨(1,1),(1,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m5
theorem m24 : Good 1 b24 := pick (m := ⟨(1,1),(1,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m6
theorem m25 : Good 1 b25 := pick (m := ⟨(1,2),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m7
theorem m26 : Good 1 b26 := pick (m := ⟨(1,2),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m8
theorem m27 : Good 1 b27 := pick (m := ⟨(1,2),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m9
theorem m28 : Good 1 b28 := pick (m := ⟨(1,2),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m10
theorem m29 : Good 1 b29 := pick (m := ⟨(1,1),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m7
theorem m30 : Good 1 b30 := pick (m := ⟨(1,1),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m8
theorem m31 : Good 1 b31 := pick (m := ⟨(1,1),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m9
theorem m32 : Good 1 b32 := pick (m := ⟨(1,1),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m10
theorem m33 : Good 1 b33 := pick (m := ⟨(1,1),(1,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m11
theorem m34 : Good 1 b34 := pick (m := ⟨(2,4),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m14
theorem m35 : Good 1 b35 := pick (m := ⟨(1,2),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m13
theorem m36 : Good 1 b36 := pick (m := ⟨(1,2),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m14
theorem m37 : Good 1 b37 := pick (m := ⟨(1,1),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m15
theorem m38 : Good 1 b38 := pick (m := ⟨(1,2),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m12
theorem m39 : Good 1 b39 := pick (m := ⟨(1,1),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m12
theorem m40 : Good 1 b40 := pick (m := ⟨(1,2),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m16
private def es41 : List Edge := [⟨⟨(0,4),(0,5),none⟩,b36,1⟩, ⟨⟨(0,2),(0,1),none⟩,b17,1⟩]
theorem m41 : Good 2 b41 :=
  reply (sample := ⟨(0,4),(0,5),none⟩) 1 es41 (by decide) (by decide) (by decide) (by decide)
    (.cons m36 (.cons m17 (.nil)))
private def es42 : List Edge := [⟨⟨(0,4),(0,5),none⟩,b37,1⟩, ⟨⟨(0,3),(0,2),none⟩,b18,1⟩]
theorem m42 : Good 2 b42 :=
  reply (sample := ⟨(0,4),(0,5),none⟩) 1 es42 (by decide) (by decide) (by decide) (by decide)
    (.cons m37 (.cons m18 (.nil)))
private def es43 : List Edge := [⟨⟨(0,3),(0,4),none⟩,b33,1⟩, ⟨⟨(0,1),(0,0),some .queen⟩,b22,1⟩, ⟨⟨(0,1),(0,0),some .rook⟩,b23,1⟩, ⟨⟨(0,1),(0,0),some .bishop⟩,b20,1⟩, ⟨⟨(0,1),(0,0),some .knight⟩,b21,1⟩]
theorem m43 : Good 2 b43 :=
  reply (sample := ⟨(0,3),(0,4),none⟩) 1 es43 (by decide) (by decide) (by decide) (by decide)
    (.cons m33 (.cons m22 (.cons m23 (.cons m20 (.cons m21 (.nil))))))
private def es44 : List Edge := [⟨⟨(0,4),(0,5),none⟩,b38,1⟩, ⟨⟨(0,1),(0,0),some .queen⟩,b27,1⟩, ⟨⟨(0,1),(0,0),some .rook⟩,b28,1⟩, ⟨⟨(0,1),(0,0),some .bishop⟩,b25,1⟩, ⟨⟨(0,1),(0,0),some .knight⟩,b26,1⟩]
theorem m44 : Good 2 b44 :=
  reply (sample := ⟨(0,4),(0,5),none⟩) 1 es44 (by decide) (by decide) (by decide) (by decide)
    (.cons m38 (.cons m27 (.cons m28 (.cons m25 (.cons m26 (.nil))))))
private def es45 : List Edge := [⟨⟨(0,4),(0,5),none⟩,b39,1⟩, ⟨⟨(0,4),(0,3),none⟩,b24,1⟩, ⟨⟨(0,1),(0,0),some .queen⟩,b31,1⟩, ⟨⟨(0,1),(0,0),some .rook⟩,b32,1⟩, ⟨⟨(0,1),(0,0),some .bishop⟩,b29,1⟩, ⟨⟨(0,1),(0,0),some .knight⟩,b30,1⟩]
theorem m45 : Good 2 b45 :=
  reply (sample := ⟨(0,4),(0,5),none⟩) 1 es45 (by decide) (by decide) (by decide) (by decide)
    (.cons m39 (.cons m24 (.cons m31 (.cons m32 (.cons m29 (.cons m30 (.nil)))))))
private def es46 : List Edge := [⟨⟨(0,3),(0,2),none⟩,b34,1⟩]
theorem m46 : Good 2 b46 :=
  reply (sample := ⟨(0,3),(0,2),none⟩) 1 es46 (by decide) (by decide) (by decide) (by decide)
    (.cons m34 (.nil))
private def es47 : List Edge := [⟨⟨(0,5),(0,6),none⟩,b40,1⟩, ⟨⟨(0,5),(0,4),none⟩,b19,1⟩, ⟨⟨(0,2),(0,1),none⟩,b35,1⟩]
theorem m47 : Good 2 b47 :=
  reply (sample := ⟨(0,5),(0,6),none⟩) 1 es47 (by decide) (by decide) (by decide) (by decide)
    (.cons m40 (.cons m19 (.cons m35 (.nil))))
theorem m48 : Good 3 b48 := pick (m := ⟨(3,4),(2,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m43
theorem m49 : Good 3 b49 := pick (m := ⟨(3,4),(2,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m44
theorem m50 : Good 3 b50 := pick (m := ⟨(3,4),(2,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m45
theorem m51 : Good 3 b51 := pick (m := ⟨(3,4),(2,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m41
theorem m52 : Good 3 b52 := pick (m := ⟨(3,4),(2,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m42
theorem m53 : Good 3 b53 := pick (m := ⟨(3,5),(2,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m46
theorem m54 : Good 3 b54 := pick (m := ⟨(3,4),(2,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m47
private def es55 : List Edge := [⟨⟨(1,4),(0,5),none⟩,b53,3⟩]
theorem m55 : Good 4 b55 :=
  reply (sample := ⟨(1,4),(0,5),none⟩) 3 es55 (by decide) (by decide) (by decide) (by decide)
    (.cons m53 (.nil))
private def es56 : List Edge := [⟨⟨(0,4),(0,5),none⟩,b53,3⟩]
theorem m56 : Good 4 b56 :=
  reply (sample := ⟨(0,4),(0,5),none⟩) 3 es56 (by decide) (by decide) (by decide) (by decide)
    (.cons m53 (.nil))
private def es57 : List Edge := [⟨⟨(1,4),(0,5),none⟩,b54,3⟩, ⟨⟨(1,4),(0,4),none⟩,b51,3⟩]
theorem m57 : Good 4 b57 :=
  reply (sample := ⟨(1,4),(0,5),none⟩) 3 es57 (by decide) (by decide) (by decide) (by decide)
    (.cons m54 (.cons m51 (.nil)))
private def es58 : List Edge := [⟨⟨(1,3),(0,4),none⟩,b50,3⟩, ⟨⟨(1,3),(0,3),none⟩,b48,3⟩]
theorem m58 : Good 4 b58 :=
  reply (sample := ⟨(1,3),(0,4),none⟩) 3 es58 (by decide) (by decide) (by decide) (by decide)
    (.cons m50 (.cons m48 (.nil)))
private def es59 : List Edge := [⟨⟨(1,3),(0,4),none⟩,b52,3⟩]
theorem m59 : Good 4 b59 :=
  reply (sample := ⟨(1,3),(0,4),none⟩) 3 es59 (by decide) (by decide) (by decide) (by decide)
    (.cons m52 (.nil))
private def es60 : List Edge := [⟨⟨(0,4),(0,5),none⟩,b54,3⟩, ⟨⟨(0,2),(0,1),none⟩,b49,3⟩]
theorem m60 : Good 4 b60 :=
  reply (sample := ⟨(0,4),(0,5),none⟩) 3 es60 (by decide) (by decide) (by decide) (by decide)
    (.cons m54 (.cons m49 (.nil)))
theorem m61 : Good 5 b61 := pick (m := ⟨(2,1),(2,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m55
theorem m62 : Good 5 b62 := pick (m := ⟨(2,1),(2,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m56
theorem m63 : Good 5 b63 := pick (m := ⟨(2,1),(1,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m57
theorem m64 : Good 5 b64 := pick (m := ⟨(2,1),(1,1),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m58
theorem m65 : Good 5 b65 := pick (m := ⟨(2,1),(1,1),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m59
theorem m66 : Good 5 b66 := pick (m := ⟨(2,1),(1,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m60
private def es67 : List Edge := [⟨⟨(1,3),(1,4),none⟩,b63,5⟩, ⟨⟨(1,3),(0,4),none⟩,b66,5⟩, ⟨⟨(0,2),(0,1),none⟩,b64,5⟩]
theorem m67 : Good 6 b67 :=
  reply (sample := ⟨(1,3),(1,4),none⟩) 5 es67 (by decide) (by decide) (by decide) (by decide)
    (.cons m63 (.cons m66 (.cons m64 (.nil))))
private def es68 : List Edge := [⟨⟨(0,2),(1,3),none⟩,b65,5⟩]
theorem m68 : Good 6 b68 :=
  reply (sample := ⟨(0,2),(1,3),none⟩) 5 es68 (by decide) (by decide) (by decide) (by decide)
    (.cons m65 (.nil))
theorem m69 : Good 7 b69 := pick (m := ⟨(3,5),(3,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m67
theorem m70 : Good 7 b70 := pick (m := ⟨(3,5),(3,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m68
private def es71 : List Edge := [⟨⟨(1,3),(1,4),none⟩,b61,5⟩, ⟨⟨(1,3),(0,4),none⟩,b62,5⟩, ⟨⟨(1,3),(0,2),none⟩,b70,7⟩, ⟨⟨(0,3),(0,2),none⟩,b69,7⟩]
theorem m71 : Good 8 b71 :=
  reply (sample := ⟨(1,3),(1,4),none⟩) 7 es71 (by decide) (by decide) (by decide) (by decide)
    (.cons m61 (.cons m62 (.cons m70 (.cons m69 (.nil)))))
theorem m72 : Good 9 b72 := pick (m := ⟨(4,4),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m71
private def es73 : List Edge := [⟨⟨(0,2),(1,3),none⟩,b72,9⟩]
theorem m73 : Good 10 b73 :=
  reply (sample := ⟨(0,2),(1,3),none⟩) 9 es73 (by decide) (by decide) (by decide) (by decide)
    (.cons m72 (.nil))
theorem m74 : Good 11 b74 := pick (m := ⟨(1,0),(2,1),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m73
private def es75 : List Edge := [⟨⟨(2,2),(2,1),none⟩,b74,11⟩]
theorem m75 : Good 12 b75 :=
  reply (sample := ⟨(2,2),(2,1),none⟩) 11 es75 (by decide) (by decide) (by decide) (by decide)
    (.cons m74 (.nil))
theorem m76 : Good 13 b76 := pick (m := ⟨(5,4),(4,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m75
#print axioms m76
end ChessMasterVargaMate
