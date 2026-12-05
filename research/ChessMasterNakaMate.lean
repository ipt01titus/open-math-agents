import ChessMateDag

namespace ChessMasterNakaMate
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessMateDag
def b0 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0002000000700c0005000400000000006660060601000430 .black false false false false none
def b1 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0002000000700c0000000400000000006660060601000430 .black false false false false none
def b2 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0002000000000c0000007400000000006660064601000030 .black false false false false none
def b3 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0072000000000c0000000400000000006660060601000430 .black false false false false none
def b4 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0070000002000c0000000400000000006660060601000430 .black false false false false none
def b5 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0700000000050c0000000400002000006660060601000430 .black false false false false none
def b6 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000020c0000070400000000006660064601000030 .black false false false false none
def b7 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0005007400000020006660060601000430 .black false false false false none
def b8 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0000000700000000206660064601000030 .black false false false false none
def b9 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0072000000000000006664060601000430 .black false false false false none
def b10 := ChessDefenseAdvance.packed 0x9080b9c00a00cc0050000002700c0000000400000000006660060601000430 .black false false false false none
def b11 := ChessDefenseAdvance.packed 0x9080b9cc0000cc00a0000070000c0000020000000000006664060601000430 .black false false false false none
def b12 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0790000000000c0002000400000000006660060601000430 .black false false false false none
def b13 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0000000000070c0000200400000000006660060601000430 .black false false false false none
def b14 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0000000070000c0000020000004000006660060601000430 .black false false false false none
def b15 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0000000000000c0070200000000000006664060601000430 .black false false false false none
def b16 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0000000000000c0072000000004000006660060601000430 .black false false false false none
def b17 := ChessDefenseAdvance.packed 0x80b9cc2000cc07a0000000900c0000000400000000006660060601000430 .black false false false false none
def b18 := ChessDefenseAdvance.packed 0x9000b9cc0a00cc0072000000000c0000000400000000006660060601000430 .black false false false false none
def b19 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0002000000000c0000007400000000006660060601000430 .white false false false false none
def b20 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0002000000000c0070000000000000006664060601000430 .white false false false false none
def b21 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0070000020000c0000000400000000006660060601000430 .white false false false false none
def b22 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0070000000000c0000020400000000006660060601000430 .white false false false false none
def b23 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0070000000000c0000000400020000006660060601000430 .white false false false false none
def b24 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0070000000000c0000000400200000006660060601000430 .white false false false false none
def b25 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0700000000000c0005000400002000006660060601000430 .white false false false false none
def b26 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000700c0005000400000000006662060601000430 .white false false false false none
def b27 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000700c0000000400000200006660060601000430 .white false false false false none
def b28 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0000070400020000006660064601000030 .white false false false false none
def b29 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0005007400000000006662060601000430 .white false false false false none
def b30 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0000000700020000006660064601000030 .white false false false false none
def b31 := ChessDefenseAdvance.packed 0x9080b9c00a00cc005000002c700c0000000400000000006660060601000430 .white false false false false (some (6,5))
def b32 := ChessDefenseAdvance.packed 0x9080b9cc0000cc00a0000070000c0000020400000000006660060601000430 .white false false false false none
def b33 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0002000000000c0070000000004000006660060601000430 .white false false false false none
def b34 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0792000000000c0000000400000000006660060601000430 .white false false false false none
def b35 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0000000000070c0000900400020000006660060601000430 .white false false false false none
def b36 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0000000070000c0000020000009000006664060601000430 .white false false false false none
def b37 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0000000000000c0070920000000000006664060601000430 .white false false false false none
def b38 := ChessDefenseAdvance.packed 0x80b9cc0000cc07a2000000900c0000000400000000006660060601000430 .white false false false false none
def b39 := ChessDefenseAdvance.packed 0x9000b9cc0a00cc0070000000002c0000000400000000006660060601000430 .white false false false false none
def b40 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0002000000070c0000000400000000006660060601000430 .black false false false false none
def b41 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0002000000000c0000070400000000006660060601000430 .black false false false false none
def b42 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0050000020700c0000000400000000006660060601000430 .black false false false false none
def b43 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000700c0005000400002000006660060601000430 .black false false false false none
def b44 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000070000c0000020000000000006664060601000430 .black false false false false none
def b45 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0005070400000000006662060601000430 .black false false false false none
def b46 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0000070400000200006660060601000430 .black false false false false none
def b47 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0000007400020000006660064601000030 .black false false false false none
def b48 := ChessDefenseAdvance.packed 0x9080b9cc0000cc07a0000000000c0000020400000000006660060601000430 .black false false false false none
def b49 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0002000070000c0000000000004000006660060601000430 .black false false false false none
def b50 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0000000000900c0070020000000000006664060601000430 .black false false false false none
def b51 := ChessDefenseAdvance.packed 0x9000b9cc0a00cc0057000000002c0000000400000000006660060601000430 .black false false false false none
def b52 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0050000000700c0000000400000000006660060601002430 .white false false false false none
def b53 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000070c0000000400200000006660060601000430 .white false false false false none
def b54 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000700c0005000400000000006660060601002430 .white false false false false none
def b55 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000070000c0000020400000000006660060601000430 .white false false false false none
def b56 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0005070400000000006660060601002430 .white false false false false none
def b57 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0000070400020000006660060601000430 .white false false false false none
def b58 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0000070400200000006660060601000430 .white false false false false none
def b59 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0000007400020000006660060601000430 .white false false false false none
def b60 := ChessDefenseAdvance.packed 0x9080b9cc0000cc07a2000000000c0000000400000000006660060601000430 .white false false false false none
def b61 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0002000000900c0070000000000000006664060601000430 .white false false false false none
def b62 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0002000070000c0000000000009000006664060601000430 .white false false false false none
def b63 := ChessDefenseAdvance.packed 0x9000b9cc0a00cc0057000000008c0000000400000000006660060601002430 .white false false false false none
def b64 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0002000070000c0000000000000000006664060601000430 .black false false false false none
def b65 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000070c0005000400000000006660060601002430 .black false false false false none
def b66 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0002000070900c0000000000000000006664060601000430 .black false false false false none
def b67 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0002000070000c0000000400000000006660060601000430 .white false false false false none
def b68 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0050000000070c0000000400000000006660060601002430 .white false false false false none
def b69 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0002000070900c0000000400000000006660060601000430 .white false false false false none
def b70 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0702000000000c0000000400000000006660060601000430 .black false false false false none
def b71 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0702000000900c0000000400000000006660060601000430 .black false false false false none
def b72 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0700000000000c0000000400200000006660060601000430 .white false false false false none
def b73 := ChessDefenseAdvance.packed 0x80b9cc0a00cc0700000000900c0000020400000000006660060601000430 .white false false false false none
def b74 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0700000000000c0000020400000000006660060601000430 .black false false false false none
def b75 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000700c0000000400200000006660060601000430 .black false false false false none
def b76 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0700000000000c0000000400002000006660060601000430 .white false false false false none
def b77 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000700c0000000400020000006660060601000430 .white false false false false none
def b78 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000070c0000000400020000006660060601000430 .black false false false false none
def b79 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000070c0000000400002000006660060601000430 .white false false false false none
def b80 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0070000000000c0000000400002000006660060601000430 .black false false false false none
def b81 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0070000000000c0000000400000000006660060601002430 .white false false false false none
def b82 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0057000000000c0000000400000000006660060601002430 .black false false false false none
def b83 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc00b7000000005c0000000400000000006660060601002430 .white false false false false none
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
theorem m17 : Good 0 b17 := leaf (by decide) (by decide) (by decide)
theorem m18 : Good 0 b18 := leaf (by decide) (by decide) (by decide)
theorem m19 : Good 1 b19 := pick (m := ⟨(2,0),(1,1),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m2
theorem m20 : Good 1 b20 := pick (m := ⟨(4,5),(6,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m9
theorem m21 : Good 1 b21 := pick (m := ⟨(7,4),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m4
theorem m22 : Good 1 b22 := pick (m := ⟨(4,3),(4,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m3
theorem m23 : Good 1 b23 := pick (m := ⟨(6,2),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m4
theorem m24 : Good 1 b24 := pick (m := ⟨(7,2),(4,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m3
theorem m25 : Good 1 b25 := pick (m := ⟨(6,3),(4,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m5
theorem m26 : Good 1 b26 := pick (m := ⟨(4,1),(4,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m0
theorem m27 : Good 1 b27 := pick (m := ⟨(4,2),(4,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m1
theorem m28 : Good 1 b28 := pick (m := ⟨(6,2),(4,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m6
theorem m29 : Good 1 b29 := pick (m := ⟨(4,1),(3,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m7
theorem m30 : Good 1 b30 := pick (m := ⟨(6,2),(1,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m8
theorem m31 : Good 1 b31 := pick (m := ⟨(7,4),(6,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m10
theorem m32 : Good 1 b32 := pick (m := ⟨(2,3),(4,1),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m11
theorem m33 : Good 1 b33 := pick (m := ⟨(4,5),(6,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m16
theorem m34 : Good 1 b34 := pick (m := ⟨(4,5),(6,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m12
theorem m35 : Good 1 b35 := pick (m := ⟨(6,2),(5,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m13
theorem m36 : Good 1 b36 := pick (m := ⟨(4,1),(5,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m14
theorem m37 : Good 1 b37 := pick (m := ⟨(4,3),(5,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m15
theorem m38 : Good 1 b38 := pick (m := ⟨(4,5),(5,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m17
theorem m39 : Good 1 b39 := pick (m := ⟨(3,4),(4,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m18
private def es40 : List Edge := [⟨⟨(4,4),(3,3),none⟩,b19,1⟩]
theorem m40 : Good 2 b40 :=
  reply (sample := ⟨(4,4),(3,3),none⟩) 1 es40 (by decide) (by decide) (by decide) (by decide)
    (.cons m19 (.nil))
private def es41 : List Edge := [⟨⟨(4,3),(3,3),none⟩,b19,1⟩]
theorem m41 : Good 2 b41 :=
  reply (sample := ⟨(4,3),(3,3),none⟩) 1 es41 (by decide) (by decide) (by decide) (by decide)
    (.cons m19 (.nil))
private def es42 : List Edge := [⟨⟨(5,4),(5,5),none⟩,b21,1⟩, ⟨⟨(6,6),(6,4),none⟩,b31,1⟩]
theorem m42 : Good 2 b42 :=
  reply (sample := ⟨(5,4),(5,5),none⟩) 1 es42 (by decide) (by decide) (by decide) (by decide)
    (.cons m21 (.cons m31 (.nil)))
private def es43 : List Edge := [⟨⟨(5,4),(6,5),none⟩,b25,1⟩]
theorem m43 : Good 2 b43 :=
  reply (sample := ⟨(5,4),(6,5),none⟩) 1 es43 (by decide) (by decide) (by decide) (by decide)
    (.cons m25 (.nil))
private def es44 : List Edge := [⟨⟨(5,7),(5,2),none⟩,b36,1⟩]
theorem m44 : Good 2 b44 :=
  reply (sample := ⟨(5,7),(5,2),none⟩) 1 es44 (by decide) (by decide) (by decide) (by decide)
    (.cons m36 (.nil))
private def es45 : List Edge := [⟨⟨(4,3),(5,4),none⟩,b26,1⟩, ⟨⟨(4,3),(3,3),none⟩,b29,1⟩]
theorem m45 : Good 2 b45 :=
  reply (sample := ⟨(4,3),(5,4),none⟩) 1 es45 (by decide) (by decide) (by decide) (by decide)
    (.cons m26 (.cons m29 (.nil)))
private def es46 : List Edge := [⟨⟨(4,3),(5,4),none⟩,b27,1⟩]
theorem m46 : Good 2 b46 :=
  reply (sample := ⟨(4,3),(5,4),none⟩) 1 es46 (by decide) (by decide) (by decide) (by decide)
    (.cons m27 (.nil))
private def es47 : List Edge := [⟨⟨(3,3),(4,3),none⟩,b28,1⟩, ⟨⟨(3,3),(2,3),none⟩,b30,1⟩]
theorem m47 : Good 2 b47 :=
  reply (sample := ⟨(3,3),(4,3),none⟩) 1 es47 (by decide) (by decide) (by decide) (by decide)
    (.cons m28 (.cons m30 (.nil)))
private def es48 : List Edge := [⟨⟨(6,5),(7,4),none⟩,b32,1⟩]
theorem m48 : Good 2 b48 :=
  reply (sample := ⟨(6,5),(7,4),none⟩) 1 es48 (by decide) (by decide) (by decide) (by decide)
    (.cons m32 (.nil))
private def es49 : List Edge := [⟨⟨(7,4),(7,3),none⟩,b33,1⟩]
theorem m49 : Good 2 b49 :=
  reply (sample := ⟨(7,4),(7,3),none⟩) 1 es49 (by decide) (by decide) (by decide) (by decide)
    (.cons m33 (.nil))
private def es50 : List Edge := [⟨⟨(5,4),(5,3),none⟩,b37,1⟩]
theorem m50 : Good 2 b50 :=
  reply (sample := ⟨(5,4),(5,3),none⟩) 1 es50 (by decide) (by decide) (by decide) (by decide)
    (.cons m37 (.nil))
private def es51 : List Edge := [⟨⟨(4,5),(5,5),none⟩,b39,1⟩]
theorem m51 : Good 2 b51 :=
  reply (sample := ⟨(4,5),(5,5),none⟩) 1 es51 (by decide) (by decide) (by decide) (by decide)
    (.cons m39 (.nil))
theorem m52 : Good 3 b52 := pick (m := ⟨(3,0),(7,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m42
theorem m53 : Good 3 b53 := pick (m := ⟨(7,2),(4,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m40
theorem m54 : Good 3 b54 := pick (m := ⟨(3,0),(5,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m43
theorem m55 : Good 3 b55 := pick (m := ⟨(2,3),(4,1),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m44
theorem m56 : Good 3 b56 := pick (m := ⟨(3,0),(4,1),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m45
theorem m57 : Good 3 b57 := pick (m := ⟨(6,2),(4,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m46
theorem m58 : Good 3 b58 := pick (m := ⟨(7,2),(4,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m41
theorem m59 : Good 3 b59 := pick (m := ⟨(2,0),(1,1),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m47
theorem m60 : Good 3 b60 := pick (m := ⟨(4,5),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m48
theorem m61 : Good 3 b61 := pick (m := ⟨(4,5),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m50
theorem m62 : Good 3 b62 := pick (m := ⟨(4,1),(5,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m49
theorem m63 : Good 3 b63 := pick (m := ⟨(3,0),(3,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m51
private def es64 : List Edge := [⟨⟨(7,4),(7,3),none⟩,b20,1⟩, ⟨⟨(5,7),(5,2),none⟩,b62,3⟩]
theorem m64 : Good 4 b64 :=
  reply (sample := ⟨(7,4),(7,3),none⟩) 3 es64 (by decide) (by decide) (by decide) (by decide)
    (.cons m20 (.cons m62 (.nil)))
private def es65 : List Edge := [⟨⟨(4,4),(5,4),none⟩,b54,3⟩, ⟨⟨(4,4),(4,3),none⟩,b56,3⟩]
theorem m65 : Good 4 b65 :=
  reply (sample := ⟨(4,4),(5,4),none⟩) 3 es65 (by decide) (by decide) (by decide) (by decide)
    (.cons m54 (.cons m56 (.nil)))
private def es66 : List Edge := [⟨⟨(7,4),(7,3),none⟩,b61,3⟩, ⟨⟨(5,4),(5,2),none⟩,b62,3⟩]
theorem m66 : Good 4 b66 :=
  reply (sample := ⟨(7,4),(7,3),none⟩) 3 es66 (by decide) (by decide) (by decide) (by decide)
    (.cons m61 (.cons m62 (.nil)))
theorem m67 : Good 5 b67 := pick (m := ⟨(2,3),(4,1),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m64
theorem m68 : Good 5 b68 := pick (m := ⟨(5,5),(6,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m65
theorem m69 : Good 5 b69 := pick (m := ⟨(2,3),(4,1),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m66
private def es70 : List Edge := [⟨⟨(6,5),(7,4),none⟩,b67,5⟩, ⟨⟨(5,7),(5,5),none⟩,b34,1⟩, ⟨⟨(4,6),(5,5),none⟩,b60,3⟩]
theorem m70 : Good 6 b70 :=
  reply (sample := ⟨(6,5),(7,4),none⟩) 5 es70 (by decide) (by decide) (by decide) (by decide)
    (.cons m67 (.cons m34 (.cons m60 (.nil))))
private def es71 : List Edge := [⟨⟨(6,5),(7,4),none⟩,b69,5⟩, ⟨⟨(4,6),(5,5),none⟩,b38,1⟩, ⟨⟨(5,4),(5,5),none⟩,b34,1⟩]
theorem m71 : Good 6 b71 :=
  reply (sample := ⟨(6,5),(7,4),none⟩) 5 es71 (by decide) (by decide) (by decide) (by decide)
    (.cons m69 (.cons m38 (.cons m34 (.nil))))
theorem m72 : Good 7 b72 := pick (m := ⟨(7,2),(4,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m70
theorem m73 : Good 7 b73 := pick (m := ⟨(4,3),(4,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m71
private def es74 : List Edge := [⟨⟨(6,5),(5,5),none⟩,b22,1⟩, ⟨⟨(6,5),(7,4),none⟩,b55,3⟩, ⟨⟨(5,7),(5,4),none⟩,b73,7⟩]
theorem m74 : Good 8 b74 :=
  reply (sample := ⟨(6,5),(5,5),none⟩) 7 es74 (by decide) (by decide) (by decide) (by decide)
    (.cons m22 (.cons m55 (.cons m73 (.nil))))
private def es75 : List Edge := [⟨⟨(5,4),(6,5),none⟩,b72,7⟩, ⟨⟨(5,4),(5,5),none⟩,b24,1⟩, ⟨⟨(5,4),(4,4),none⟩,b53,3⟩, ⟨⟨(5,4),(4,3),none⟩,b58,3⟩]
theorem m75 : Good 8 b75 :=
  reply (sample := ⟨(5,4),(6,5),none⟩) 7 es75 (by decide) (by decide) (by decide) (by decide)
    (.cons m72 (.cons m24 (.cons m53 (.cons m58 (.nil)))))
theorem m76 : Good 9 b76 := pick (m := ⟨(5,2),(4,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m74
theorem m77 : Good 9 b77 := pick (m := ⟨(6,2),(7,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m75
private def es78 : List Edge := [⟨⟨(4,4),(5,5),none⟩,b23,1⟩, ⟨⟨(4,4),(5,4),none⟩,b77,9⟩, ⟨⟨(4,4),(4,3),none⟩,b57,3⟩, ⟨⟨(4,4),(3,3),none⟩,b59,3⟩, ⟨⟨(5,7),(5,3),none⟩,b35,1⟩]
theorem m78 : Good 10 b78 :=
  reply (sample := ⟨(4,4),(5,5),none⟩) 9 es78 (by decide) (by decide) (by decide) (by decide)
    (.cons m23 (.cons m77 (.cons m57 (.cons m59 (.cons m35 (.nil))))))
theorem m79 : Good 11 b79 := pick (m := ⟨(5,2),(6,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m78
private def es80 : List Edge := [⟨⟨(5,5),(6,5),none⟩,b76,9⟩, ⟨⟨(5,5),(4,4),none⟩,b79,11⟩]
theorem m80 : Good 12 b80 :=
  reply (sample := ⟨(5,5),(6,5),none⟩) 11 es80 (by decide) (by decide) (by decide) (by decide)
    (.cons m76 (.cons m79 (.nil)))
theorem m81 : Good 13 b81 := pick (m := ⟨(3,0),(5,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m80
private def es82 : List Edge := [⟨⟨(4,5),(5,5),none⟩,b81,13⟩, ⟨⟨(4,5),(5,4),none⟩,b52,3⟩, ⟨⟨(4,5),(4,4),none⟩,b68,5⟩, ⟨⟨(3,7),(3,4),none⟩,b63,3⟩]
theorem m82 : Good 14 b82 :=
  reply (sample := ⟨(4,5),(5,5),none⟩) 13 es82 (by decide) (by decide) (by decide) (by decide)
    (.cons m81 (.cons m52 (.cons m68 (.cons m63 (.nil)))))
theorem m83 : Good 15 b83 := pick (m := ⟨(3,4),(5,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) m82
#print axioms m83
end ChessMasterNakaMate
