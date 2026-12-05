import ChessMasterTabBoards

namespace ChessMasterTab
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem terminal_possible : CanMate p223 :=
  ChessE5Line.matePath_sound (xs := [(⟨(0,7),(1,7),none⟩,ChessDefenseAdvance.packed 0x7000000000000001000000000600004000000000000000000000000000 .white false false false false none), (⟨(0,4),(0,5),none⟩,ChessDefenseAdvance.packed 0x7000000000000001060000000000004000000000000000000000000000 .black false false false false none), (⟨(1,7),(2,7),none⟩,ChessDefenseAdvance.packed 0x70000000000000001060000000000004000000000000000000000000000 .white false false false false none), (⟨(0,5),(0,6),none⟩,ChessDefenseAdvance.packed 0x70000000006000001000000000000004000000000000000000000000000 .black false false false false none), (⟨(2,7),(3,7),none⟩,ChessDefenseAdvance.packed 0x700000000006000001000000000000004000000000000000000000000000 .white false false false false none), (⟨(0,6),(0,7),some .queen⟩,ChessDefenseAdvance.packed 0x700200000000000001000000000000004000000000000000000000000000 .black false false false false none), (⟨(3,7),(4,6),none⟩,ChessDefenseAdvance.packed 0x200070000000001000000000000004000000000000000000000000000 .white false false false false none), (⟨(0,7),(0,2),none⟩,ChessDefenseAdvance.packed 0x70000000001000000000000004000000000020000000000000000 .black false false false false none), (⟨(4,6),(3,7),none⟩,ChessDefenseAdvance.packed 0x700000000000000001000000000000004000000000020000000000000000 .white false false false false none), (⟨(0,2),(5,7),none⟩,ChessDefenseAdvance.packed 0x20700000000000000001000000000000004000000000000000000000000000 .black false false false false none)]) (by decide +kernel)
private def moves12 : List Ply := [⟨⟨(4,1),(4,3),none⟩,p1,0,(0,0),(0,0)⟩,
  ⟨⟨(3,6),(3,4),none⟩,p2,0,(0,0),(0,0)⟩,
  ⟨⟨(4,3),(3,4),none⟩,p3,0,(0,0),(0,0)⟩,
  ⟨⟨(3,7),(3,4),none⟩,p4,0,(0,0),(0,0)⟩,
  ⟨⟨(1,0),(2,2),none⟩,p5,1,(0,0),(0,0)⟩,
  ⟨⟨(3,4),(4,4),none⟩,p6,2,(0,0),(0,0)⟩,
  ⟨⟨(5,0),(4,1),none⟩,p7,3,(0,0),(0,0)⟩,
  ⟨⟨(2,7),(6,3),none⟩,p8,4,(0,0),(0,0)⟩,
  ⟨⟨(3,1),(3,3),none⟩,p9,0,(0,0),(1,0)⟩,
  ⟨⟨(6,3),(4,1),none⟩,p10,0,(0,0),(1,0)⟩,
  ⟨⟨(6,0),(4,1),none⟩,p11,0,(0,0),(1,0)⟩,
  ⟨⟨(4,4),(0,4),none⟩,p12,1,(0,0),(1,0)⟩]
private theorem verify12 : verify g0 moves12 = true := by decide +kernel
private theorem seg12 (can : CanMate p12) : CanMate p0 ∧ Played g0 12 g12 :=
  replay (g := g0) (ss := moves12) verify12 can
private def moves24 : List Ply := [⟨⟨(4,0),(6,0),none⟩,p13,2,(0,0),(1,0)⟩,
  ⟨⟨(6,7),(5,5),none⟩,p14,3,(0,0),(4,0)⟩,
  ⟨⟨(2,0),(5,3),none⟩,p15,4,(0,0),(4,0)⟩,
  ⟨⟨(1,7),(2,5),none⟩,p16,5,(0,0),(2,0)⟩,
  ⟨⟨(3,0),(3,2),none⟩,p17,6,(0,0),(2,0)⟩,
  ⟨⟨(4,7),(2,7),none⟩,p18,7,(0,0),(2,0)⟩,
  ⟨⟨(3,2),(1,4),none⟩,p19,8,(0,0),(2,0)⟩,
  ⟨⟨(0,4),(1,4),none⟩,p20,0,(0,0),(2,0)⟩,
  ⟨⟨(2,2),(1,4),none⟩,p21,0,(0,0),(2,0)⟩,
  ⟨⟨(0,6),(0,5),none⟩,p22,0,(0,0),(2,0)⟩,
  ⟨⟨(1,4),(2,6),none⟩,p23,0,(0,0),(2,0)⟩,
  ⟨⟨(2,5),(3,3),none⟩,p24,0,(0,0),(3,0)⟩]
private theorem verify24 : verify g12 moves24 = true := by decide +kernel
private theorem seg24 (can : CanMate p24) : CanMate p12 ∧ Played g12 12 g24 :=
  replay (g := g12) (ss := moves24) verify24 can
private def moves36 : List Ply := [⟨⟨(4,1),(3,3),none⟩,p25,0,(0,0),(3,0)⟩,
  ⟨⟨(3,7),(3,3),none⟩,p26,0,(0,0),(4,1)⟩,
  ⟨⟨(5,3),(4,4),none⟩,p27,1,(0,0),(4,1)⟩,
  ⟨⟨(3,3),(3,1),none⟩,p28,2,(0,0),(3,3)⟩,
  ⟨⟨(2,6),(0,7),none⟩,p29,3,(0,0),(3,1)⟩,
  ⟨⟨(5,5),(3,6),none⟩,p30,4,(0,0),(3,1)⟩,
  ⟨⟨(4,4),(5,3),none⟩,p31,5,(0,0),(3,1)⟩,
  ⟨⟨(3,1),(2,1),none⟩,p32,0,(0,0),(3,1)⟩,
  ⟨⟨(0,0),(2,0),none⟩,p33,1,(0,0),(2,1)⟩,
  ⟨⟨(2,1),(2,5),none⟩,p34,2,(0,0),(0,0)⟩,
  ⟨⟨(5,0),(3,0),none⟩,p35,3,(0,0),(0,0)⟩,
  ⟨⟨(4,6),(4,4),none⟩,p36,0,(0,0),(0,0)⟩]
private theorem verify36 : verify g24 moves36 = true := by decide +kernel
private theorem seg36 (can : CanMate p36) : CanMate p24 ∧ Played g24 12 g36 :=
  replay (g := g24) (ss := moves36) verify36 can
private def moves48 : List Ply := [⟨⟨(5,3),(4,2),none⟩,p37,1,(0,0),(0,0)⟩,
  ⟨⟨(2,5),(2,0),none⟩,p38,0,(0,0),(0,0)⟩,
  ⟨⟨(3,0),(2,0),none⟩,p39,0,(0,0),(0,0)⟩,
  ⟨⟨(2,7),(1,7),none⟩,p40,1,(0,0),(0,0)⟩,
  ⟨⟨(2,0),(3,0),none⟩,p41,2,(0,0),(0,0)⟩,
  ⟨⟨(1,7),(2,7),none⟩,p42,3,(0,0),(2,0)⟩,
  ⟨⟨(3,0),(2,0),none⟩,p43,4,(0,0),(2,0)⟩,
  ⟨⟨(2,7),(1,7),none⟩,p44,5,(0,0),(3,0)⟩,
  ⟨⟨(2,0),(3,0),none⟩,p45,6,(0,0),(2,0)⟩,
  ⟨⟨(1,7),(2,7),none⟩,p46,7,(0,0),(2,0)⟩,
  ⟨⟨(4,2),(0,6),none⟩,p47,8,(0,0),(2,0)⟩,
  ⟨⟨(5,7),(2,4),none⟩,p48,9,(0,0),(2,0)⟩]
private theorem verify48 : verify g36 moves48 = true := by decide +kernel
private theorem seg48 (can : CanMate p48) : CanMate p36 ∧ Played g36 12 g48 :=
  replay (g := g36) (ss := moves48) verify48 can
private def moves60 : List Ply := [⟨⟨(3,0),(2,0),none⟩,p49,10,(0,0),(2,0)⟩,
  ⟨⟨(1,6),(1,4),none⟩,p50,0,(0,0),(3,0)⟩,
  ⟨⟨(0,6),(2,4),none⟩,p51,0,(0,0),(3,0)⟩,
  ⟨⟨(2,7),(1,6),none⟩,p52,1,(0,0),(1,4)⟩,
  ⟨⟨(2,4),(3,5),none⟩,p53,2,(0,0),(1,4)⟩,
  ⟨⟨(1,6),(0,7),none⟩,p54,0,(0,0),(1,4)⟩,
  ⟨⟨(2,0),(2,6),none⟩,p55,1,(0,0),(1,4)⟩,
  ⟨⟨(3,6),(1,5),none⟩,p56,2,(0,0),(2,0)⟩,
  ⟨⟨(6,1),(6,2),none⟩,p57,0,(0,0),(2,0)⟩,
  ⟨⟨(7,7),(3,7),none⟩,p58,1,(0,0),(6,1)⟩,
  ⟨⟨(3,5),(4,4),none⟩,p59,0,(0,0),(6,1)⟩,
  ⟨⟨(5,6),(5,5),none⟩,p60,0,(0,0),(6,1)⟩]
private theorem verify60 : verify g48 moves60 = true := by decide +kernel
private theorem seg60 (can : CanMate p60) : CanMate p48 ∧ Played g48 12 g60 :=
  replay (g := g48) (ss := moves60) verify60 can
private def moves72 : List Ply := [⟨⟨(4,4),(2,2),none⟩,p61,1,(0,0),(6,1)⟩,
  ⟨⟨(3,7),(3,6),none⟩,p62,2,(0,0),(6,1)⟩,
  ⟨⟨(2,6),(3,6),none⟩,p63,0,(0,0),(6,1)⟩,
  ⟨⟨(1,5),(3,6),none⟩,p64,0,(0,0),(6,1)⟩,
  ⟨⟨(6,0),(6,1),none⟩,p65,1,(0,0),(6,1)⟩,
  ⟨⟨(0,7),(1,6),none⟩,p66,2,(0,0),(6,0)⟩,
  ⟨⟨(6,1),(5,2),none⟩,p67,3,(0,0),(6,0)⟩,
  ⟨⟨(1,6),(2,5),none⟩,p68,4,(0,0),(6,0)⟩,
  ⟨⟨(5,2),(4,3),none⟩,p69,5,(0,0),(6,0)⟩,
  ⟨⟨(2,5),(3,5),none⟩,p70,6,(0,0),(6,0)⟩,
  ⟨⟨(6,2),(6,3),none⟩,p71,0,(0,0),(6,0)⟩,
  ⟨⟨(3,6),(2,4),none⟩,p72,1,(0,0),(6,0)⟩]
private theorem verify72 : verify g60 moves72 = true := by decide +kernel
private theorem seg72 (can : CanMate p72) : CanMate p60 ∧ Played g60 12 g72 :=
  replay (g := g60) (ss := moves72) verify72 can
private def moves84 : List Ply := [⟨⟨(4,3),(5,4),none⟩,p73,2,(0,0),(6,0)⟩,
  ⟨⟨(2,4),(3,6),none⟩,p74,3,(0,0),(6,3)⟩,
  ⟨⟨(7,1),(7,3),none⟩,p75,0,(0,0),(6,3)⟩,
  ⟨⟨(6,6),(6,5),none⟩,p76,0,(0,0),(7,1)⟩,
  ⟨⟨(5,4),(4,3),none⟩,p77,1,(0,0),(7,1)⟩,
  ⟨⟨(3,6),(2,4),none⟩,p78,2,(0,0),(7,1)⟩,
  ⟨⟨(4,3),(4,2),none⟩,p79,3,(0,0),(7,1)⟩,
  ⟨⟨(3,5),(4,5),none⟩,p80,4,(0,0),(7,1)⟩,
  ⟨⟨(4,2),(3,3),none⟩,p81,5,(0,0),(7,1)⟩,
  ⟨⟨(2,4),(3,6),none⟩,p82,6,(0,0),(7,1)⟩,
  ⟨⟨(3,3),(4,3),none⟩,p83,7,(0,0),(7,1)⟩,
  ⟨⟨(7,6),(7,4),none⟩,p84,0,(0,0),(4,3)⟩]
private theorem verify84 : verify g72 moves84 = true := by decide +kernel
private theorem seg84 (can : CanMate p84) : CanMate p72 ∧ Played g72 12 g84 :=
  replay (g := g72) (ss := moves84) verify84 can
private def moves96 : List Ply := [⟨⟨(5,1),(5,2),none⟩,p85,0,(0,0),(4,3)⟩,
  ⟨⟨(3,6),(2,4),none⟩,p86,1,(0,0),(5,1)⟩,
  ⟨⟨(4,3),(4,2),none⟩,p87,2,(0,0),(5,1)⟩,
  ⟨⟨(2,4),(3,6),none⟩,p88,3,(0,0),(5,1)⟩,
  ⟨⟨(2,2),(3,3),none⟩,p89,4,(0,0),(5,1)⟩,
  ⟨⟨(3,6),(1,7),none⟩,p90,5,(0,0),(5,1)⟩,
  ⟨⟨(1,1),(1,2),none⟩,p91,0,(0,0),(5,1)⟩,
  ⟨⟨(1,7),(2,5),none⟩,p92,1,(0,0),(1,1)⟩,
  ⟨⟨(3,3),(2,2),none⟩,p93,2,(0,0),(1,1)⟩,
  ⟨⟨(2,5),(4,6),none⟩,p94,3,(0,0),(1,1)⟩,
  ⟨⟨(4,2),(4,3),none⟩,p95,4,(0,0),(1,1)⟩,
  ⟨⟨(4,6),(2,5),none⟩,p96,5,(0,0),(1,1)⟩]
private theorem verify96 : verify g84 moves96 = true := by decide +kernel
private theorem seg96 (can : CanMate p96) : CanMate p84 ∧ Played g84 12 g96 :=
  replay (g := g84) (ss := moves96) verify96 can
private def moves108 : List Ply := [⟨⟨(2,2),(4,0),none⟩,p97,6,(0,0),(1,1)⟩,
  ⟨⟨(2,5),(4,4),none⟩,p98,7,(0,0),(4,0)⟩,
  ⟨⟨(4,0),(6,2),none⟩,p99,8,(0,0),(4,0)⟩,
  ⟨⟨(4,4),(3,6),none⟩,p100,9,(0,0),(6,2)⟩,
  ⟨⟨(4,3),(3,3),none⟩,p101,10,(0,0),(6,2)⟩,
  ⟨⟨(5,5),(5,4),none⟩,p102,0,(0,0),(6,2)⟩,
  ⟨⟨(6,3),(7,4),none⟩,p103,0,(0,0),(6,2)⟩,
  ⟨⟨(6,5),(7,4),none⟩,p104,0,(0,0),(6,2)⟩,
  ⟨⟨(3,3),(4,2),none⟩,p105,1,(0,0),(6,2)⟩,
  ⟨⟨(3,6),(5,7),none⟩,p106,2,(0,0),(6,2)⟩,
  ⟨⟨(4,2),(3,3),none⟩,p107,3,(0,0),(6,2)⟩,
  ⟨⟨(5,7),(6,5),none⟩,p108,4,(0,0),(3,3)⟩]
private theorem verify108 : verify g96 moves108 = true := by decide +kernel
private theorem seg108 (can : CanMate p108) : CanMate p96 ∧ Played g96 12 g108 :=
  replay (g := g96) (ss := moves108) verify108 can
private def moves120 : List Ply := [⟨⟨(3,3),(2,4),none⟩,p109,5,(0,0),(3,3)⟩,
  ⟨⟨(5,4),(5,3),none⟩,p110,0,(0,0),(2,4)⟩,
  ⟨⟨(6,2),(5,1),none⟩,p111,1,(0,0),(5,3)⟩,
  ⟨⟨(6,5),(4,4),none⟩,p112,2,(0,0),(5,1)⟩,
  ⟨⟨(2,4),(1,5),none⟩,p113,3,(0,0),(5,1)⟩,
  ⟨⟨(4,5),(3,4),none⟩,p114,4,(0,0),(5,1)⟩,
  ⟨⟨(1,5),(0,5),none⟩,p115,0,(0,0),(5,1)⟩,
  ⟨⟨(3,4),(2,5),none⟩,p116,1,(0,0),(5,1)⟩,
  ⟨⟨(0,5),(0,4),none⟩,p117,2,(0,0),(5,1)⟩,
  ⟨⟨(4,4),(5,2),none⟩,p118,0,(0,0),(5,1)⟩,
  ⟨⟨(0,4),(1,3),none⟩,p119,1,(0,0),(5,1)⟩,
  ⟨⟨(5,2),(4,4),none⟩,p120,2,(0,0),(5,2)⟩]
private theorem verify120 : verify g108 moves120 = true := by decide +kernel
private theorem seg120 (can : CanMate p120) : CanMate p108 ∧ Played g108 12 g120 :=
  replay (g := g108) (ss := moves120) verify120 can
private def moves132 : List Ply := [⟨⟨(1,3),(2,2),none⟩,p121,3,(0,0),(1,3)⟩,
  ⟨⟨(4,4),(6,3),none⟩,p122,4,(0,0),(2,2)⟩,
  ⟨⟨(5,1),(0,6),none⟩,p123,5,(0,0),(2,2)⟩,
  ⟨⟨(2,5),(3,4),none⟩,p124,6,(0,0),(2,2)⟩,
  ⟨⟨(0,1),(0,3),none⟩,p125,0,(0,0),(2,2)⟩,
  ⟨⟨(1,4),(0,3),none⟩,p126,0,(0,0),(0,1)⟩,
  ⟨⟨(1,2),(0,3),none⟩,p127,0,(0,0),(0,1)⟩,
  ⟨⟨(6,3),(7,5),none⟩,p128,1,(0,0),(0,1)⟩,
  ⟨⟨(0,6),(5,1),none⟩,p129,2,(0,0),(0,1)⟩,
  ⟨⟨(7,5),(5,4),none⟩,p130,3,(0,0),(0,1)⟩,
  ⟨⟨(0,3),(0,4),none⟩,p131,0,(0,0),(0,1)⟩,
  ⟨⟨(5,3),(5,2),none⟩,p132,0,(0,0),(0,1)⟩]
private theorem verify132 : verify g120 moves132 = true := by decide +kernel
private theorem seg132 (can : CanMate p132) : CanMate p120 ∧ Played g120 12 g132 :=
  replay (g := g120) (ss := moves132) verify132 can
private def moves144 : List Ply := [⟨⟨(2,2),(1,3),none⟩,p133,1,(0,0),(0,1)⟩,
  ⟨⟨(3,4),(2,5),none⟩,p134,2,(0,0),(5,2)⟩,
  ⟨⟨(1,3),(2,3),none⟩,p135,3,(0,0),(5,2)⟩,
  ⟨⟨(2,5),(1,6),none⟩,p136,4,(0,0),(5,2)⟩,
  ⟨⟨(2,3),(1,4),none⟩,p137,5,(0,0),(5,2)⟩,
  ⟨⟨(1,6),(0,7),none⟩,p138,6,(0,0),(5,2)⟩,
  ⟨⟨(1,4),(2,5),none⟩,p139,7,(0,0),(5,2)⟩,
  ⟨⟨(5,4),(7,3),none⟩,p140,0,(0,0),(5,2)⟩,
  ⟨⟨(5,1),(7,3),none⟩,p141,0,(0,0),(7,3)⟩,
  ⟨⟨(5,2),(5,1),none⟩,p142,0,(0,0),(7,3)⟩,
  ⟨⟨(7,3),(5,1),none⟩,p143,0,(0,0),(5,1)⟩,
  ⟨⟨(7,4),(7,3),none⟩,p144,0,(0,0),(2,5)⟩]
private theorem verify144 : verify g132 moves144 = true := by decide +kernel
private theorem seg144 (can : CanMate p144) : CanMate p132 ∧ Played g132 12 g144 :=
  replay (g := g132) (ss := moves144) verify144 can
private def moves145 : List Ply := [⟨⟨(5,1),(7,3),none⟩,p145,0,(0,0),(7,3)⟩]
private theorem verify145 : verify g144 moves145 = true := by decide +kernel
private theorem seg145 (can : CanMate p145) : CanMate p144 ∧ Played g144 1 g145 :=
  replay (g := g144) (ss := moves145) verify145 can
private def moves146 : List Ply := [⟨⟨(0,7),(0,6),none⟩,p146,1,(0,0),(7,3)⟩]
private theorem verify146 : verify g145 moves146 = true := by decide +kernel
private theorem seg146 (can : CanMate p146) : CanMate p145 ∧ Played g145 1 g146 :=
  replay (g := g145) (ss := moves146) verify146 can
private def moves147 : List Ply := [⟨⟨(2,5),(1,4),none⟩,p147,2,(0,0),(7,3)⟩]
private theorem verify147 : verify g146 moves147 = true := by decide +kernel
private theorem seg147 (can : CanMate p147) : CanMate p146 ∧ Played g146 1 g147 :=
  replay (g := g146) (ss := moves147) verify147 can
private def moves148 : List Ply := [⟨⟨(0,6),(1,6),none⟩,p148,3,(0,0),(7,3)⟩]
private theorem verify148 : verify g147 moves148 = true := by decide +kernel
private theorem seg148 (can : CanMate p148) : CanMate p147 ∧ Played g147 1 g148 :=
  replay (g := g147) (ss := moves148) verify148 can
private def moves156 : List Ply := [⟨⟨(7,3),(6,4),none⟩,p149,4,(0,0),(7,3)⟩,
  ⟨⟨(1,6),(0,6),none⟩,p150,5,(0,0),(1,4)⟩,
  ⟨⟨(6,4),(3,1),none⟩,p151,6,(0,0),(1,4)⟩,
  ⟨⟨(0,6),(1,6),none⟩,p152,7,(0,0),(3,1)⟩,
  ⟨⟨(3,1),(2,2),none⟩,p153,8,(0,0),(3,1)⟩,
  ⟨⟨(1,6),(0,6),none⟩,p154,9,(2,0),(1,6)⟩,
  ⟨⟨(2,2),(1,3),none⟩,p155,10,(0,0),(0,6)⟩,
  ⟨⟨(0,6),(1,6),none⟩,p156,11,(0,0),(1,3)⟩]
private theorem verify156 : verify g148 moves156 = true := by decide +kernel
private theorem seg156 (can : CanMate p156) : CanMate p148 ∧ Played g148 8 g156 :=
  replay (g := g148) (ss := moves156) verify156 can
private def moves168 : List Ply := [⟨⟨(1,3),(2,4),none⟩,p157,12,(0,0),(1,3)⟩,
  ⟨⟨(1,6),(0,7),none⟩,p158,13,(0,0),(2,4)⟩,
  ⟨⟨(1,4),(0,5),none⟩,p159,14,(0,0),(2,4)⟩,
  ⟨⟨(0,7),(1,7),none⟩,p160,15,(0,0),(2,4)⟩,
  ⟨⟨(2,4),(1,5),none⟩,p161,16,(0,0),(2,4)⟩,
  ⟨⟨(1,7),(0,7),none⟩,p162,17,(0,0),(0,5)⟩,
  ⟨⟨(1,5),(4,2),none⟩,p163,18,(0,0),(0,5)⟩,
  ⟨⟨(0,7),(1,7),none⟩,p164,19,(0,0),(0,5)⟩,
  ⟨⟨(0,5),(1,5),none⟩,p165,20,(0,0),(0,5)⟩,
  ⟨⟨(1,7),(0,7),none⟩,p166,21,(0,0),(1,5)⟩,
  ⟨⟨(4,2),(3,1),none⟩,p167,22,(0,0),(1,5)⟩,
  ⟨⟨(0,7),(1,7),none⟩,p168,23,(0,0),(3,1)⟩]
private theorem verify168 : verify g156 moves168 = true := by decide +kernel
private theorem seg168 (can : CanMate p168) : CanMate p156 ∧ Played g156 12 g168 :=
  replay (g := g156) (ss := moves168) verify168 can
private def moves180 : List Ply := [⟨⟨(3,1),(2,2),none⟩,p169,24,(0,0),(3,1)⟩,
  ⟨⟨(1,7),(0,7),none⟩,p170,25,(0,0),(1,5)⟩,
  ⟨⟨(1,5),(2,6),none⟩,p171,26,(0,0),(1,5)⟩,
  ⟨⟨(0,7),(0,6),none⟩,p172,27,(0,0),(2,6)⟩,
  ⟨⟨(2,2),(1,3),none⟩,p173,28,(0,0),(0,6)⟩,
  ⟨⟨(0,6),(0,7),none⟩,p174,29,(0,0),(1,3)⟩,
  ⟨⟨(1,3),(4,0),none⟩,p175,30,(0,0),(1,3)⟩,
  ⟨⟨(0,7),(0,6),none⟩,p176,31,(0,0),(4,0)⟩,
  ⟨⟨(4,0),(3,1),none⟩,p177,32,(0,0),(4,0)⟩,
  ⟨⟨(0,6),(0,7),none⟩,p178,33,(0,0),(3,1)⟩,
  ⟨⟨(2,6),(2,5),none⟩,p179,34,(0,0),(3,1)⟩,
  ⟨⟨(0,7),(0,6),none⟩,p180,35,(0,0),(3,1)⟩]
private theorem verify180 : verify g168 moves180 = true := by decide +kernel
private theorem seg180 (can : CanMate p180) : CanMate p168 ∧ Played g168 12 g180 :=
  replay (g := g168) (ss := moves180) verify180 can
private def moves192 : List Ply := [⟨⟨(3,1),(2,2),none⟩,p181,36,(0,0),(3,1)⟩,
  ⟨⟨(0,6),(0,7),none⟩,p182,37,(0,1),(2,2)⟩,
  ⟨⟨(2,2),(3,3),none⟩,p183,38,(0,1),(2,2)⟩,
  ⟨⟨(0,7),(1,7),none⟩,p184,39,(0,0),(3,3)⟩,
  ⟨⟨(3,3),(4,2),none⟩,p185,40,(0,0),(3,3)⟩,
  ⟨⟨(1,7),(0,7),none⟩,p186,41,(3,0),(1,7)⟩,
  ⟨⟨(4,2),(5,1),none⟩,p187,42,(6,0),(4,2)⟩,
  ⟨⟨(0,7),(1,7),none⟩,p188,43,(5,1),(7,3)⟩,
  ⟨⟨(5,1),(6,0),none⟩,p189,44,(5,1),(7,3)⟩,
  ⟨⟨(1,7),(0,7),none⟩,p190,45,(0,0),(6,0)⟩,
  ⟨⟨(6,0),(3,3),none⟩,p191,46,(0,0),(6,0)⟩,
  ⟨⟨(0,7),(1,7),none⟩,p192,47,(0,0),(3,3)⟩]
private theorem verify192 : verify g180 moves192 = true := by decide +kernel
private theorem seg192 (can : CanMate p192) : CanMate p180 ∧ Played g180 12 g192 :=
  replay (g := g180) (ss := moves192) verify192 can
private def moves204 : List Ply := [⟨⟨(3,3),(2,4),none⟩,p193,48,(0,0),(3,3)⟩,
  ⟨⟨(1,7),(0,7),none⟩,p194,49,(0,0),(2,4)⟩,
  ⟨⟨(2,5),(1,5),none⟩,p195,50,(0,0),(2,4)⟩,
  ⟨⟨(0,7),(1,7),none⟩,p196,51,(2,0),(2,4)⟩,
  ⟨⟨(2,4),(3,3),none⟩,p197,52,(2,0),(2,4)⟩,
  ⟨⟨(1,7),(0,7),none⟩,p198,53,(0,1),(3,3)⟩,
  ⟨⟨(1,5),(1,4),none⟩,p199,54,(0,1),(3,3)⟩,
  ⟨⟨(0,7),(1,7),none⟩,p200,55,(0,1),(3,3)⟩,
  ⟨⟨(3,3),(4,4),none⟩,p201,56,(0,1),(3,3)⟩,
  ⟨⟨(1,7),(0,7),none⟩,p202,57,(0,0),(4,4)⟩,
  ⟨⟨(4,4),(5,3),none⟩,p203,58,(0,0),(4,4)⟩,
  ⟨⟨(0,7),(1,6),none⟩,p204,59,(0,0),(5,3)⟩]
private theorem verify204 : verify g192 moves204 = true := by decide +kernel
private theorem seg204 (can : CanMate p204) : CanMate p192 ∧ Played g192 12 g204 :=
  replay (g := g192) (ss := moves204) verify204 can
private def moves216 : List Ply := [⟨⟨(5,3),(6,2),none⟩,p205,60,(0,0),(5,3)⟩,
  ⟨⟨(1,6),(0,7),none⟩,p206,61,(0,1),(6,2)⟩,
  ⟨⟨(6,2),(7,1),none⟩,p207,62,(0,1),(6,2)⟩,
  ⟨⟨(0,7),(1,6),none⟩,p208,63,(0,0),(7,1)⟩,
  ⟨⟨(7,1),(6,0),none⟩,p209,64,(0,0),(7,1)⟩,
  ⟨⟨(1,6),(0,7),none⟩,p210,65,(0,0),(6,0)⟩,
  ⟨⟨(6,0),(4,2),none⟩,p211,66,(0,0),(6,0)⟩,
  ⟨⟨(0,7),(1,6),none⟩,p212,67,(6,0),(4,2)⟩,
  ⟨⟨(4,2),(3,3),none⟩,p213,68,(6,0),(4,2)⟩,
  ⟨⟨(1,6),(0,7),none⟩,p214,69,(3,3),(1,4)⟩,
  ⟨⟨(3,3),(2,4),none⟩,p215,70,(3,3),(1,4)⟩,
  ⟨⟨(0,7),(1,6),none⟩,p216,71,(1,4),(2,4)⟩]
private theorem verify216 : verify g204 moves216 = true := by decide +kernel
private theorem seg216 (can : CanMate p216) : CanMate p204 ∧ Played g204 12 g216 :=
  replay (g := g204) (ss := moves216) verify216 can
private def moves222 : List Ply := [⟨⟨(2,4),(1,5),none⟩,p217,72,(1,4),(2,4)⟩,
  ⟨⟨(1,6),(0,7),none⟩,p218,73,(0,0),(1,5)⟩,
  ⟨⟨(1,4),(2,5),none⟩,p219,74,(0,0),(1,5)⟩,
  ⟨⟨(0,7),(1,7),none⟩,p220,75,(0,0),(1,5)⟩,
  ⟨⟨(1,5),(2,4),none⟩,p221,76,(0,0),(1,5)⟩,
  ⟨⟨(1,7),(0,7),none⟩,p222,77,(1,4),(2,4)⟩]
private theorem verify222 : verify g216 moves222 = true := by decide +kernel
private theorem seg222 (can : CanMate p222) : CanMate p216 ∧ Played g216 6 g222 :=
  replay (g := g216) (ss := moves222) verify222 can
private def moves223 : List Ply := [⟨⟨(2,4),(3,3),none⟩,p223,78,(1,4),(2,4)⟩]
private theorem verify223 : verify g222 moves223 = true := by decide +kernel
private theorem seg223 (can : CanMate p223) : CanMate p222 ∧ Played g222 1 g223 :=
  replay (g := g222) (ss := moves223) verify223 can
theorem can223 : CanMate p223 := terminal_possible
theorem can222 : CanMate p222 := (seg223 can223).1
theorem can216 : CanMate p216 := (seg222 can222).1
theorem can204 : CanMate p204 := (seg216 can216).1
theorem can192 : CanMate p192 := (seg204 can204).1
theorem can180 : CanMate p180 := (seg192 can192).1
theorem can168 : CanMate p168 := (seg180 can180).1
theorem can156 : CanMate p156 := (seg168 can168).1
theorem can148 : CanMate p148 := (seg156 can156).1
theorem can147 : CanMate p147 := (seg148 can148).1
theorem can146 : CanMate p146 := (seg147 can147).1
theorem can145 : CanMate p145 := (seg146 can146).1
theorem can144 : CanMate p144 := (seg145 can145).1
theorem can132 : CanMate p132 := (seg144 can144).1
theorem can120 : CanMate p120 := (seg132 can132).1
theorem can108 : CanMate p108 := (seg120 can120).1
theorem can96 : CanMate p96 := (seg108 can108).1
theorem can84 : CanMate p84 := (seg96 can96).1
theorem can72 : CanMate p72 := (seg84 can84).1
theorem can60 : CanMate p60 := (seg72 can72).1
theorem can48 : CanMate p48 := (seg60 can60).1
theorem can36 : CanMate p36 := (seg48 can48).1
theorem can24 : CanMate p24 := (seg36 can36).1
theorem can12 : CanMate p12 := (seg24 can24).1
theorem can0 : CanMate p0 := (seg12 can12).1
theorem reached0 : Played initial 0 initial := .stop _
theorem reached12 : Played initial 12 g12 := ChessGuardedLine.joinPlay reached0 (seg12 can12).2
theorem reached24 : Played initial 24 g24 := ChessGuardedLine.joinPlay reached12 (seg24 can24).2
theorem reached36 : Played initial 36 g36 := ChessGuardedLine.joinPlay reached24 (seg36 can36).2
theorem reached48 : Played initial 48 g48 := ChessGuardedLine.joinPlay reached36 (seg48 can48).2
theorem reached60 : Played initial 60 g60 := ChessGuardedLine.joinPlay reached48 (seg60 can60).2
theorem reached72 : Played initial 72 g72 := ChessGuardedLine.joinPlay reached60 (seg72 can72).2
theorem reached84 : Played initial 84 g84 := ChessGuardedLine.joinPlay reached72 (seg84 can84).2
theorem reached96 : Played initial 96 g96 := ChessGuardedLine.joinPlay reached84 (seg96 can96).2
theorem reached108 : Played initial 108 g108 := ChessGuardedLine.joinPlay reached96 (seg108 can108).2
theorem reached120 : Played initial 120 g120 := ChessGuardedLine.joinPlay reached108 (seg120 can120).2
theorem reached132 : Played initial 132 g132 := ChessGuardedLine.joinPlay reached120 (seg132 can132).2
theorem reached144 : Played initial 144 g144 := ChessGuardedLine.joinPlay reached132 (seg144 can144).2
theorem reached145 : Played initial 145 g145 := ChessGuardedLine.joinPlay reached144 (seg145 can145).2
theorem reached146 : Played initial 146 g146 := ChessGuardedLine.joinPlay reached145 (seg146 can146).2
theorem reached147 : Played initial 147 g147 := ChessGuardedLine.joinPlay reached146 (seg147 can147).2
theorem reached148 : Played initial 148 g148 := ChessGuardedLine.joinPlay reached147 (seg148 can148).2
theorem reached156 : Played initial 156 g156 := ChessGuardedLine.joinPlay reached148 (seg156 can156).2
theorem reached168 : Played initial 168 g168 := ChessGuardedLine.joinPlay reached156 (seg168 can168).2
theorem reached180 : Played initial 180 g180 := ChessGuardedLine.joinPlay reached168 (seg180 can180).2
theorem reached192 : Played initial 192 g192 := ChessGuardedLine.joinPlay reached180 (seg192 can192).2
theorem reached204 : Played initial 204 g204 := ChessGuardedLine.joinPlay reached192 (seg204 can204).2
theorem reached216 : Played initial 216 g216 := ChessGuardedLine.joinPlay reached204 (seg216 can216).2
theorem reached222 : Played initial 222 g222 := ChessGuardedLine.joinPlay reached216 (seg222 can222).2
theorem reached223 : Played initial 223 g223 := ChessGuardedLine.joinPlay reached222 (seg223 can223).2
#print axioms reached223
end ChessMasterTab
