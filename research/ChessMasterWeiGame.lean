import ChessMasterWeiBoards

namespace ChessMasterWei
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem terminal_possible : CanMate p216 :=
  ChessE5Line.matePath_sound (xs := [(⟨(6,3),(7,3),none⟩,ChessDefenseAdvance.packed 0xa007c00060009000000000000010000000000020000000000000000000 .black false false false false none), (⟨(5,5),(4,5),none⟩,ChessDefenseAdvance.packed 0xa007c00060000900000000000010000000000020000000000000000000 .white false false false false none), (⟨(3,2),(6,2),none⟩,ChessDefenseAdvance.packed 0xa007c00060000900000000000010000000020000000000000000000000 .black false false false false none), (⟨(6,6),(5,5),none⟩,ChessDefenseAdvance.packed 0xa000c00060007900000000000010000000020000000000000000000000 .white false false false false none), (⟨(6,2),(6,4),none⟩,ChessDefenseAdvance.packed 0xa000c00060007900000200000010000000000000000000000000000000 .black false false false false none)]) (by decide +kernel)
private def moves12 : List Ply := [⟨⟨(4,1),(4,3),none⟩,p1,0,(0,0),(0,0)⟩,
  ⟨⟨(3,6),(3,4),none⟩,p2,0,(0,0),(0,0)⟩,
  ⟨⟨(4,3),(3,4),none⟩,p3,0,(0,0),(0,0)⟩,
  ⟨⟨(3,7),(3,4),none⟩,p4,0,(0,0),(0,0)⟩,
  ⟨⟨(1,0),(2,2),none⟩,p5,1,(0,0),(0,0)⟩,
  ⟨⟨(3,4),(0,4),none⟩,p6,2,(0,0),(0,0)⟩,
  ⟨⟨(3,1),(3,3),none⟩,p7,0,(0,0),(0,0)⟩,
  ⟨⟨(6,7),(5,5),none⟩,p8,1,(0,0),(0,0)⟩,
  ⟨⟨(6,0),(5,2),none⟩,p9,2,(0,0),(1,0)⟩,
  ⟨⟨(6,6),(6,5),none⟩,p10,0,(0,0),(1,0)⟩,
  ⟨⟨(5,0),(2,3),none⟩,p11,1,(0,0),(1,0)⟩,
  ⟨⟨(5,7),(6,6),none⟩,p12,2,(0,0),(1,0)⟩]
private theorem verify12 : verify g0 moves12 = true := by decide +kernel
private theorem seg12 (can : CanMate p12) : CanMate p0 ∧ Played g0 12 g12 :=
  replay (g := g0) (ss := moves12) verify12 can
private def moves24 : List Ply := [⟨⟨(7,1),(7,2),none⟩,p13,0,(0,0),(1,0)⟩,
  ⟨⟨(4,7),(6,7),none⟩,p14,1,(0,0),(5,0)⟩,
  ⟨⟨(4,0),(6,0),none⟩,p15,2,(0,0),(5,0)⟩,
  ⟨⟨(2,6),(2,4),none⟩,p16,0,(0,0),(4,0)⟩,
  ⟨⟨(3,0),(4,1),none⟩,p17,1,(0,0),(4,0)⟩,
  ⟨⟨(1,7),(2,5),none⟩,p18,2,(0,0),(3,0)⟩,
  ⟨⟨(3,3),(3,4),none⟩,p19,0,(0,0),(3,0)⟩,
  ⟨⟨(2,5),(3,3),none⟩,p20,1,(0,0),(3,0)⟩,
  ⟨⟨(5,2),(3,3),none⟩,p21,0,(0,0),(3,0)⟩,
  ⟨⟨(2,4),(3,3),none⟩,p22,0,(0,0),(3,0)⟩,
  ⟨⟨(2,2),(1,4),none⟩,p23,1,(0,0),(3,0)⟩,
  ⟨⟨(0,6),(0,5),none⟩,p24,0,(0,0),(3,0)⟩]
private theorem verify24 : verify g12 moves24 = true := by decide +kernel
private theorem seg24 (can : CanMate p24) : CanMate p12 ∧ Played g12 12 g24 :=
  replay (g := g12) (ss := moves24) verify24 can
private def moves36 : List Ply := [⟨⟨(1,4),(3,3),none⟩,p25,0,(0,0),(3,0)⟩,
  ⟨⟨(5,5),(3,4),none⟩,p26,0,(0,0),(2,2)⟩,
  ⟨⟨(5,0),(3,0),none⟩,p27,1,(0,0),(3,3)⟩,
  ⟨⟨(4,6),(4,5),none⟩,p28,0,(0,0),(3,0)⟩,
  ⟨⟨(2,1),(2,2),none⟩,p29,0,(0,0),(3,0)⟩,
  ⟨⟨(2,7),(3,6),none⟩,p30,1,(0,0),(3,0)⟩,
  ⟨⟨(3,3),(1,2),none⟩,p31,2,(0,0),(3,0)⟩,
  ⟨⟨(0,4),(2,6),none⟩,p32,3,(0,0),(3,0)⟩,
  ⟨⟨(2,3),(3,4),none⟩,p33,0,(0,0),(3,0)⟩,
  ⟨⟨(4,5),(3,4),none⟩,p34,0,(0,0),(3,0)⟩,
  ⟨⟨(4,1),(5,2),none⟩,p35,1,(0,0),(3,0)⟩,
  ⟨⟨(3,6),(0,3),none⟩,p36,2,(0,0),(2,1)⟩]
private theorem verify36 : verify g24 moves36 = true := by decide +kernel
private theorem seg36 (can : CanMate p36) : CanMate p24 ∧ Played g24 12 g36 :=
  replay (g := g24) (ss := moves36) verify36 can
private def moves48 : List Ply := [⟨⟨(2,0),(4,2),none⟩,p37,3,(0,0),(2,1)⟩,
  ⟨⟨(0,7),(3,7),none⟩,p38,4,(0,0),(2,0)⟩,
  ⟨⟨(3,0),(3,1),none⟩,p39,5,(0,0),(2,0)⟩,
  ⟨⟨(0,3),(1,2),none⟩,p40,0,(0,0),(2,0)⟩,
  ⟨⟨(0,1),(1,2),none⟩,p41,0,(0,0),(2,0)⟩,
  ⟨⟨(3,4),(3,3),none⟩,p42,0,(0,0),(2,0)⟩,
  ⟨⟨(2,2),(3,3),none⟩,p43,0,(0,0),(2,0)⟩,
  ⟨⟨(2,6),(1,5),none⟩,p44,1,(0,0),(2,0)⟩,
  ⟨⟨(4,2),(6,4),none⟩,p45,2,(0,0),(2,0)⟩,
  ⟨⟨(3,7),(3,3),none⟩,p46,0,(0,0),(0,1)⟩,
  ⟨⟨(6,4),(4,2),none⟩,p47,1,(0,0),(0,1)⟩,
  ⟨⟨(1,5),(1,3),none⟩,p48,2,(0,0),(0,1)⟩]
private theorem verify48 : verify g36 moves48 = true := by decide +kernel
private theorem seg48 (can : CanMate p48) : CanMate p36 ∧ Played g36 12 g48 :=
  replay (g := g36) (ss := moves48) verify48 can
private def moves60 : List Ply := [⟨⟨(0,0),(0,3),none⟩,p49,3,(0,0),(0,1)⟩,
  ⟨⟨(1,3),(3,1),none⟩,p50,0,(0,0),(0,0)⟩,
  ⟨⟨(4,2),(3,1),none⟩,p51,0,(0,0),(0,0)⟩,
  ⟨⟨(3,3),(3,1),none⟩,p52,0,(0,0),(0,0)⟩,
  ⟨⟨(5,2),(1,6),none⟩,p53,0,(0,0),(0,0)⟩,
  ⟨⟨(6,6),(3,3),none⟩,p54,1,(0,0),(0,0)⟩,
  ⟨⟨(0,3),(0,5),none⟩,p55,0,(0,0),(0,0)⟩,
  ⟨⟨(3,1),(5,1),none⟩,p56,0,(0,0),(0,0)⟩,
  ⟨⟨(0,5),(0,7),none⟩,p57,1,(0,0),(0,0)⟩,
  ⟨⟨(5,1),(1,1),none⟩,p58,0,(0,0),(3,1)⟩,
  ⟨⟨(6,0),(5,0),none⟩,p59,1,(0,0),(1,1)⟩,
  ⟨⟨(3,3),(2,4),none⟩,p60,2,(0,0),(5,0)⟩]
private theorem verify60 : verify g48 moves60 = true := by decide +kernel
private theorem seg60 (can : CanMate p60) : CanMate p48 ∧ Played g48 12 g60 :=
  replay (g := g48) (ss := moves60) verify60 can
private def moves72 : List Ply := [⟨⟨(0,7),(5,7),none⟩,p61,0,(0,0),(5,0)⟩,
  ⟨⟨(2,4),(5,7),none⟩,p62,0,(0,0),(5,0)⟩,
  ⟨⟨(6,1),(6,3),none⟩,p63,0,(0,0),(5,0)⟩,
  ⟨⟨(7,6),(7,5),none⟩,p64,0,(0,0),(5,0)⟩,
  ⟨⟨(1,6),(1,7),none⟩,p65,1,(0,0),(5,0)⟩,
  ⟨⟨(6,5),(6,4),none⟩,p66,0,(0,0),(5,0)⟩,
  ⟨⟨(5,0),(4,0),none⟩,p67,1,(0,0),(5,0)⟩,
  ⟨⟨(1,1),(0,1),none⟩,p68,2,(0,0),(4,0)⟩,
  ⟨⟨(1,2),(1,3),none⟩,p69,0,(0,0),(4,0)⟩,
  ⟨⟨(0,1),(0,5),none⟩,p70,1,(0,0),(4,0)⟩,
  ⟨⟨(1,3),(1,4),none⟩,p71,0,(0,0),(4,0)⟩,
  ⟨⟨(0,5),(4,5),none⟩,p72,1,(0,0),(4,0)⟩]
private theorem verify72 : verify g60 moves72 = true := by decide +kernel
private theorem seg72 (can : CanMate p72) : CanMate p60 ∧ Played g60 12 g72 :=
  replay (g := g60) (ss := moves72) verify72 can
private def moves84 : List Ply := [⟨⟨(4,0),(3,0),none⟩,p73,2,(0,0),(4,0)⟩,
  ⟨⟨(6,7),(6,6),none⟩,p74,3,(0,0),(3,0)⟩,
  ⟨⟨(1,4),(1,5),none⟩,p75,0,(0,0),(3,0)⟩,
  ⟨⟨(5,7),(3,5),none⟩,p76,1,(0,0),(3,0)⟩,
  ⟨⟨(1,7),(0,6),none⟩,p77,2,(0,0),(3,0)⟩,
  ⟨⟨(3,5),(5,3),none⟩,p78,3,(0,0),(3,0)⟩,
  ⟨⟨(1,5),(1,6),none⟩,p79,0,(0,0),(3,0)⟩,
  ⟨⟨(4,5),(3,5),none⟩,p80,1,(0,0),(3,0)⟩,
  ⟨⟨(3,0),(2,1),none⟩,p81,2,(0,0),(3,0)⟩,
  ⟨⟨(3,5),(2,5),none⟩,p82,3,(0,0),(2,1)⟩,
  ⟨⟨(2,1),(3,2),none⟩,p83,4,(0,0),(2,1)⟩,
  ⟨⟨(2,5),(3,5),none⟩,p84,5,(0,0),(3,2)⟩]
private theorem verify84 : verify g72 moves84 = true := by decide +kernel
private theorem seg84 (can : CanMate p84) : CanMate p72 ∧ Played g72 12 g84 :=
  replay (g := g72) (ss := moves84) verify84 can
private def moves96 : List Ply := [⟨⟨(3,2),(2,3),none⟩,p85,6,(0,0),(3,2)⟩,
  ⟨⟨(3,5),(2,5),none⟩,p86,7,(0,0),(2,3)⟩,
  ⟨⟨(2,3),(1,4),none⟩,p87,8,(0,0),(2,3)⟩,
  ⟨⟨(2,5),(4,5),none⟩,p88,9,(0,0),(1,4)⟩,
  ⟨⟨(0,6),(3,3),none⟩,p89,10,(0,0),(1,4)⟩,
  ⟨⟨(5,3),(4,4),none⟩,p90,11,(0,0),(3,3)⟩,
  ⟨⟨(3,3),(3,7),none⟩,p91,12,(0,0),(3,3)⟩,
  ⟨⟨(4,4),(5,3),none⟩,p92,13,(0,0),(1,4)⟩,
  ⟨⟨(1,4),(2,4),none⟩,p93,14,(0,0),(1,4)⟩,
  ⟨⟨(5,3),(4,2),none⟩,p94,15,(0,0),(2,4)⟩,
  ⟨⟨(2,4),(2,3),none⟩,p95,16,(0,0),(4,2)⟩,
  ⟨⟨(4,2),(5,3),none⟩,p96,17,(0,0),(4,2)⟩]
private theorem verify96 : verify g84 moves96 = true := by decide +kernel
private theorem seg96 (can : CanMate p96) : CanMate p84 ∧ Played g84 12 g96 :=
  replay (g := g84) (ss := moves96) verify96 can
private def moves108 : List Ply := [⟨⟨(3,7),(3,3),none⟩,p97,18,(0,0),(2,3)⟩,
  ⟨⟨(5,3),(4,4),none⟩,p98,19,(0,0),(2,3)⟩,
  ⟨⟨(3,3),(2,4),none⟩,p99,20,(0,0),(2,3)⟩,
  ⟨⟨(4,4),(5,3),none⟩,p100,21,(0,0),(2,3)⟩,
  ⟨⟨(2,3),(3,2),none⟩,p101,22,(0,0),(2,3)⟩,
  ⟨⟨(5,3),(4,4),none⟩,p102,23,(0,0),(3,2)⟩,
  ⟨⟨(2,4),(2,7),none⟩,p103,24,(0,0),(3,2)⟩,
  ⟨⟨(4,4),(5,3),none⟩,p104,25,(0,0),(3,2)⟩,
  ⟨⟨(3,2),(3,3),none⟩,p105,26,(0,0),(3,2)⟩,
  ⟨⟨(4,5),(3,5),none⟩,p106,27,(0,0),(3,3)⟩,
  ⟨⟨(3,3),(2,4),none⟩,p107,28,(0,0),(3,3)⟩,
  ⟨⟨(3,5),(4,5),none⟩,p108,29,(0,0),(2,4)⟩]
private theorem verify108 : verify g96 moves108 = true := by decide +kernel
private theorem seg108 (can : CanMate p108) : CanMate p96 ∧ Played g96 12 g108 :=
  replay (g := g96) (ss := moves108) verify108 can
private def moves120 : List Ply := [⟨⟨(2,4),(1,4),none⟩,p109,30,(0,0),(2,4)⟩,
  ⟨⟨(5,3),(4,4),none⟩,p110,31,(0,0),(1,4)⟩,
  ⟨⟨(2,7),(2,3),none⟩,p111,32,(0,0),(1,4)⟩,
  ⟨⟨(4,4),(6,2),none⟩,p112,33,(0,0),(2,3)⟩,
  ⟨⟨(2,3),(2,2),none⟩,p113,34,(0,0),(6,2)⟩,
  ⟨⟨(6,2),(4,4),none⟩,p114,35,(0,0),(2,2)⟩,
  ⟨⟨(2,2),(4,2),none⟩,p115,36,(0,0),(2,2)⟩,
  ⟨⟨(4,4),(1,7),none⟩,p116,37,(0,0),(4,2)⟩,
  ⟨⟨(4,2),(5,2),none⟩,p117,38,(0,0),(4,2)⟩,
  ⟨⟨(1,7),(4,4),none⟩,p118,39,(0,0),(5,2)⟩,
  ⟨⟨(1,4),(2,3),none⟩,p119,40,(0,0),(5,2)⟩,
  ⟨⟨(4,4),(1,7),none⟩,p120,41,(0,0),(5,2)⟩]
private theorem verify120 : verify g108 moves120 = true := by decide +kernel
private theorem seg120 (can : CanMate p120) : CanMate p108 ∧ Played g108 12 g120 :=
  replay (g := g108) (ss := moves120) verify120 can
private def moves132 : List Ply := [⟨⟨(5,2),(3,4),none⟩,p121,42,(0,0),(5,2)⟩,
  ⟨⟨(1,7),(5,3),none⟩,p122,43,(0,0),(3,4)⟩,
  ⟨⟨(3,4),(3,7),none⟩,p123,44,(0,0),(3,4)⟩,
  ⟨⟨(5,3),(4,4),none⟩,p124,45,(0,0),(3,7)⟩,
  ⟨⟨(7,2),(7,3),none⟩,p125,0,(0,0),(3,7)⟩,
  ⟨⟨(6,4),(7,3),none⟩,p126,0,(0,0),(7,2)⟩,
  ⟨⟨(3,7),(7,3),none⟩,p127,0,(0,0),(7,2)⟩,
  ⟨⟨(4,4),(5,3),none⟩,p128,1,(0,0),(7,2)⟩,
  ⟨⟨(7,3),(5,1),none⟩,p129,2,(0,0),(7,2)⟩,
  ⟨⟨(5,3),(4,4),none⟩,p130,3,(0,0),(5,1)⟩,
  ⟨⟨(5,1),(2,4),none⟩,p131,4,(0,0),(5,1)⟩,
  ⟨⟨(4,4),(5,3),none⟩,p132,5,(0,0),(7,2)⟩]
private theorem verify132 : verify g120 moves132 = true := by decide +kernel
private theorem seg132 (can : CanMate p132) : CanMate p120 ∧ Played g120 12 g132 :=
  replay (g := g120) (ss := moves132) verify132 can
private def moves144 : List Ply := [⟨⟨(2,4),(5,4),none⟩,p133,6,(0,0),(7,2)⟩,
  ⟨⟨(4,5),(5,5),none⟩,p134,7,(0,0),(5,4)⟩,
  ⟨⟨(5,4),(2,7),none⟩,p135,8,(0,0),(5,4)⟩,
  ⟨⟨(5,5),(4,5),none⟩,p136,9,(0,0),(5,5)⟩,
  ⟨⟨(2,3),(3,2),none⟩,p137,10,(3,2),(2,7)⟩,
  ⟨⟨(4,5),(4,2),none⟩,p138,11,(0,0),(3,2)⟩,
  ⟨⟨(3,2),(3,3),none⟩,p139,12,(0,0),(3,2)⟩,
  ⟨⟨(4,2),(4,5),none⟩,p140,13,(0,0),(4,2)⟩,
  ⟨⟨(3,3),(2,3),none⟩,p141,14,(0,0),(3,3)⟩,
  ⟨⟨(4,5),(6,5),none⟩,p142,15,(7,2),(2,7)⟩,
  ⟨⟨(2,3),(3,2),none⟩,p143,16,(0,0),(6,5)⟩,
  ⟨⟨(6,5),(4,5),none⟩,p144,17,(0,0),(6,5)⟩]
private theorem verify144 : verify g132 moves144 = true := by decide +kernel
private theorem seg144 (can : CanMate p144) : CanMate p132 ∧ Played g132 12 g144 :=
  replay (g := g132) (ss := moves144) verify144 can
private def moves156 : List Ply := [⟨⟨(2,7),(2,3),none⟩,p145,18,(3,2),(4,2)⟩,
  ⟨⟨(5,3),(1,7),none⟩,p146,19,(0,0),(2,3)⟩,
  ⟨⟨(2,3),(3,3),none⟩,p147,20,(0,0),(2,3)⟩,
  ⟨⟨(1,7),(4,4),none⟩,p148,21,(0,0),(3,3)⟩,
  ⟨⟨(3,3),(1,3),none⟩,p149,22,(0,0),(3,3)⟩,
  ⟨⟨(4,5),(6,5),none⟩,p150,23,(0,0),(1,3)⟩,
  ⟨⟨(1,3),(2,4),none⟩,p151,24,(0,0),(1,3)⟩,
  ⟨⟨(6,5),(4,5),none⟩,p152,25,(0,0),(2,4)⟩,
  ⟨⟨(2,4),(2,7),none⟩,p153,26,(0,0),(2,4)⟩,
  ⟨⟨(4,4),(5,3),none⟩,p154,27,(3,2),(4,4)⟩,
  ⟨⟨(3,2),(3,3),none⟩,p155,28,(3,2),(2,7)⟩,
  ⟨⟨(5,3),(4,4),none⟩,p156,29,(0,0),(3,3)⟩]
private theorem verify156 : verify g144 moves156 = true := by decide +kernel
private theorem seg156 (can : CanMate p156) : CanMate p144 ∧ Played g144 12 g156 :=
  replay (g := g144) (ss := moves156) verify156 can
private def moves168 : List Ply := [⟨⟨(3,3),(3,4),none⟩,p157,30,(0,0),(3,3)⟩,
  ⟨⟨(4,4),(5,3),none⟩,p158,31,(0,0),(3,4)⟩,
  ⟨⟨(2,7),(2,3),none⟩,p159,32,(0,0),(3,4)⟩,
  ⟨⟨(5,3),(4,4),none⟩,p160,33,(0,0),(2,3)⟩,
  ⟨⟨(2,3),(4,1),none⟩,p161,34,(0,0),(2,3)⟩,
  ⟨⟨(4,4),(5,3),none⟩,p162,35,(0,0),(4,1)⟩,
  ⟨⟨(4,1),(1,1),none⟩,p163,36,(0,0),(4,1)⟩,
  ⟨⟨(6,6),(6,7),none⟩,p164,37,(0,0),(1,1)⟩,
  ⟨⟨(1,1),(1,3),none⟩,p165,38,(0,0),(1,1)⟩,
  ⟨⟨(5,3),(1,7),none⟩,p166,39,(0,0),(1,3)⟩,
  ⟨⟨(1,3),(2,2),none⟩,p167,40,(0,0),(1,3)⟩,
  ⟨⟨(4,5),(3,5),none⟩,p168,41,(0,0),(2,2)⟩]
private theorem verify168 : verify g156 moves168 = true := by decide +kernel
private theorem seg168 (can : CanMate p168) : CanMate p156 ∧ Played g156 12 g168 :=
  replay (g := g156) (ss := moves168) verify168 can
private def moves180 : List Ply := [⟨⟨(3,4),(4,3),none⟩,p169,42,(0,0),(2,2)⟩,
  ⟨⟨(3,5),(4,5),none⟩,p170,43,(0,0),(2,2)⟩,
  ⟨⟨(4,3),(5,4),none⟩,p171,44,(0,0),(2,2)⟩,
  ⟨⟨(1,7),(3,5),none⟩,p172,45,(0,0),(2,2)⟩,
  ⟨⟨(2,2),(3,3),none⟩,p173,46,(0,0),(2,2)⟩,
  ⟨⟨(6,7),(7,6),none⟩,p174,47,(0,0),(3,3)⟩,
  ⟨⟨(6,3),(6,4),none⟩,p175,0,(0,0),(3,3)⟩,
  ⟨⟨(7,5),(6,4),none⟩,p176,0,(0,0),(5,4)⟩,
  ⟨⟨(5,4),(6,4),none⟩,p177,0,(0,0),(5,4)⟩,
  ⟨⟨(3,5),(4,6),none⟩,p178,1,(0,0),(6,4)⟩,
  ⟨⟨(6,4),(5,4),none⟩,p179,2,(0,0),(6,4)⟩,
  ⟨⟨(4,6),(3,5),none⟩,p180,3,(0,0),(5,4)⟩]
private theorem verify180 : verify g168 moves180 = true := by decide +kernel
private theorem seg180 (can : CanMate p180) : CanMate p168 ∧ Played g168 12 g180 :=
  replay (g := g168) (ss := moves180) verify180 can
private def moves192 : List Ply := [⟨⟨(3,3),(7,3),none⟩,p181,4,(0,0),(5,4)⟩,
  ⟨⟨(7,6),(6,6),none⟩,p182,5,(0,0),(7,3)⟩,
  ⟨⟨(7,3),(6,4),none⟩,p183,6,(0,0),(7,3)⟩,
  ⟨⟨(4,5),(6,5),none⟩,p184,7,(0,0),(6,4)⟩,
  ⟨⟨(6,4),(3,7),none⟩,p185,8,(0,0),(6,4)⟩,
  ⟨⟨(3,5),(6,2),none⟩,p186,9,(0,0),(6,5)⟩,
  ⟨⟨(3,7),(3,3),none⟩,p187,10,(0,0),(6,2)⟩,
  ⟨⟨(6,6),(6,7),none⟩,p188,11,(0,0),(6,2)⟩,
  ⟨⟨(3,3),(3,7),none⟩,p189,12,(0,0),(6,2)⟩,
  ⟨⟨(6,7),(6,6),none⟩,p190,13,(0,0),(6,2)⟩,
  ⟨⟨(3,7),(3,2),none⟩,p191,14,(0,0),(6,2)⟩,
  ⟨⟨(6,5),(5,5),none⟩,p192,15,(0,0),(3,2)⟩]
private theorem verify192 : verify g180 moves192 = true := by decide +kernel
private theorem seg192 (can : CanMate p192) : CanMate p180 ∧ Played g180 12 g192 :=
  replay (g := g180) (ss := moves192) verify192 can
private def moves204 : List Ply := [⟨⟨(5,4),(4,3),none⟩,p193,16,(0,0),(3,2)⟩,
  ⟨⟨(5,5),(4,5),none⟩,p194,17,(0,0),(3,2)⟩,
  ⟨⟨(4,3),(5,4),none⟩,p195,18,(0,0),(3,2)⟩,
  ⟨⟨(4,5),(5,5),none⟩,p196,19,(0,0),(3,2)⟩,
  ⟨⟨(5,4),(6,3),none⟩,p197,20,(0,0),(3,2)⟩,
  ⟨⟨(6,2),(4,4),none⟩,p198,21,(0,0),(3,2)⟩,
  ⟨⟨(3,2),(3,4),none⟩,p199,22,(0,0),(3,2)⟩,
  ⟨⟨(4,4),(1,7),none⟩,p200,23,(0,0),(6,3)⟩,
  ⟨⟨(3,4),(3,3),none⟩,p201,24,(0,0),(6,3)⟩,
  ⟨⟨(6,6),(6,5),none⟩,p202,25,(0,0),(6,3)⟩,
  ⟨⟨(3,3),(3,2),none⟩,p203,26,(0,0),(6,3)⟩,
  ⟨⟨(6,5),(6,6),none⟩,p204,27,(0,0),(6,3)⟩]
private theorem verify204 : verify g192 moves204 = true := by decide +kernel
private theorem seg204 (can : CanMate p204) : CanMate p192 ∧ Played g192 12 g204 :=
  replay (g := g192) (ss := moves204) verify204 can
private def moves208 : List Ply := [⟨⟨(3,2),(3,3),none⟩,p205,28,(0,0),(6,3)⟩,
  ⟨⟨(6,6),(6,5),none⟩,p206,29,(3,2),(6,3)⟩,
  ⟨⟨(3,3),(3,2),none⟩,p207,30,(0,0),(6,5)⟩,
  ⟨⟨(6,5),(6,6),none⟩,p208,31,(0,0),(6,5)⟩]
private theorem verify208 : verify g204 moves208 = true := by decide +kernel
private theorem seg208 (can : CanMate p208) : CanMate p204 ∧ Played g204 4 g208 :=
  replay (g := g204) (ss := moves208) verify208 can
private def moves210 : List Ply := [⟨⟨(3,2),(2,2),none⟩,p209,32,(3,2),(6,2)⟩,
  ⟨⟨(6,6),(6,5),none⟩,p210,33,(2,2),(6,2)⟩]
private theorem verify210 : verify g208 moves210 = true := by decide +kernel
private theorem seg210 (can : CanMate p210) : CanMate p208 ∧ Played g208 2 g210 :=
  replay (g := g208) (ss := moves210) verify210 can
private def moves214 : List Ply := [⟨⟨(2,2),(2,1),none⟩,p211,34,(0,0),(6,5)⟩,
  ⟨⟨(6,5),(6,6),none⟩,p212,35,(0,0),(2,1)⟩,
  ⟨⟨(2,1),(2,2),none⟩,p213,36,(0,0),(2,1)⟩,
  ⟨⟨(6,6),(6,5),none⟩,p214,37,(2,2),(6,3)⟩]
private theorem verify214 : verify g210 moves214 = true := by decide +kernel
private theorem seg214 (can : CanMate p214) : CanMate p210 ∧ Played g210 4 g214 :=
  replay (g := g210) (ss := moves214) verify214 can
private def moves216 : List Ply := [⟨⟨(2,2),(3,2),none⟩,p215,38,(0,0),(6,5)⟩,
  ⟨⟨(6,5),(6,6),none⟩,p216,39,(0,0),(6,5)⟩]
private theorem verify216 : verify g214 moves216 = true := by decide +kernel
private theorem seg216 (can : CanMate p216) : CanMate p214 ∧ Played g214 2 g216 :=
  replay (g := g214) (ss := moves216) verify216 can
theorem can216 : CanMate p216 := terminal_possible
theorem can214 : CanMate p214 := (seg216 can216).1
theorem can210 : CanMate p210 := (seg214 can214).1
theorem can208 : CanMate p208 := (seg210 can210).1
theorem can204 : CanMate p204 := (seg208 can208).1
theorem can192 : CanMate p192 := (seg204 can204).1
theorem can180 : CanMate p180 := (seg192 can192).1
theorem can168 : CanMate p168 := (seg180 can180).1
theorem can156 : CanMate p156 := (seg168 can168).1
theorem can144 : CanMate p144 := (seg156 can156).1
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
theorem reached156 : Played initial 156 g156 := ChessGuardedLine.joinPlay reached144 (seg156 can156).2
theorem reached168 : Played initial 168 g168 := ChessGuardedLine.joinPlay reached156 (seg168 can168).2
theorem reached180 : Played initial 180 g180 := ChessGuardedLine.joinPlay reached168 (seg180 can180).2
theorem reached192 : Played initial 192 g192 := ChessGuardedLine.joinPlay reached180 (seg192 can192).2
theorem reached204 : Played initial 204 g204 := ChessGuardedLine.joinPlay reached192 (seg204 can204).2
theorem reached208 : Played initial 208 g208 := ChessGuardedLine.joinPlay reached204 (seg208 can208).2
theorem reached210 : Played initial 210 g210 := ChessGuardedLine.joinPlay reached208 (seg210 can210).2
theorem reached214 : Played initial 214 g214 := ChessGuardedLine.joinPlay reached210 (seg214 can214).2
theorem reached216 : Played initial 216 g216 := ChessGuardedLine.joinPlay reached214 (seg216 can216).2
#print axioms reached216
end ChessMasterWei
