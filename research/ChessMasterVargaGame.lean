import ChessMasterVargaBoards

namespace ChessMasterVarga
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem terminal_possible : CanMate p96 :=
  ChessE5Line.matePath_sound (xs := [(⟨(5,4),(4,4),none⟩,ChessDefenseAdvance.packed 0x100000000000c00000c070000000000000020 .black false false false false none), (⟨(2,2),(2,1),none⟩,ChessDefenseAdvance.packed 0x100000000000c0000000700000c0000000020 .white false false false false none), (⟨(1,0),(2,1),none⟩,ChessDefenseAdvance.packed 0x100000000000c000000070000020000000000 .black false false false false none), (⟨(0,2),(1,3),none⟩,ChessDefenseAdvance.packed 0x100000000007c000000000000020000000000 .white false false false false none), (⟨(4,4),(3,5),none⟩,ChessDefenseAdvance.packed 0x1000000000000000007c000000000000020000000000 .black false false false false none), (⟨(1,3),(1,4),none⟩,ChessDefenseAdvance.packed 0x1000000000700000000c000000000000020000000000 .white false false false false none), (⟨(2,1),(2,4),none⟩,ChessDefenseAdvance.packed 0x1000000002700000000c000000000000000000000000 .black false false false false none), (⟨(1,4),(0,5),none⟩,ChessDefenseAdvance.packed 0x1007000002000000000c000000000000000000000000 .white false false false false none), (⟨(3,5),(2,5),none⟩,ChessDefenseAdvance.packed 0x107000002000000000c000000000000000000000000 .black false false false false none), (⟨(0,3),(0,2),none⟩,ChessDefenseAdvance.packed 0x10700000200000000000000000c0000000000000000 .white false false false false none), (⟨(2,4),(1,5),none⟩,ChessDefenseAdvance.packed 0x12700000000000000000000000c0000000000000000 .black false false false false none)]) (by decide +kernel)
private def moves5 : List Ply := [⟨⟨(4,1),(4,3),none⟩,p1,0,(0,0),(0,0)⟩,
  ⟨⟨(3,6),(3,4),none⟩,p2,0,(0,0),(0,0)⟩,
  ⟨⟨(4,3),(3,4),none⟩,p3,0,(0,0),(0,0)⟩,
  ⟨⟨(6,7),(5,5),none⟩,p4,1,(0,0),(0,0)⟩,
  ⟨⟨(1,0),(2,2),none⟩,p5,2,(0,0),(0,0)⟩]
private theorem verify5 : verify g0 moves5 = true := by decide +kernel
private theorem seg5 (can : CanMate p5) : CanMate p0 ∧ ChessPawnRoomLine.Played g0 5 g5 :=
  replay (g := g0) (ss := moves5) verify5 can
private def moves6 : List Ply := [⟨⟨(2,7),(6,3),none⟩,p6,3,(0,0),(0,0)⟩]
private theorem verify6 : verify g5 moves6 = true := by decide +kernel
private theorem seg6 (can : CanMate p6) : CanMate p5 ∧ ChessPawnRoomLine.Played g5 1 g6 :=
  replay (g := g5) (ss := moves6) verify6 can
private def moves12 : List Ply := [⟨⟨(5,0),(4,1),none⟩,p7,4,(0,0),(0,0)⟩,
  ⟨⟨(6,3),(4,1),none⟩,p8,0,(0,0),(0,0)⟩,
  ⟨⟨(3,0),(4,1),none⟩,p9,0,(0,0),(1,0)⟩,
  ⟨⟨(1,7),(3,6),none⟩,p10,1,(0,0),(1,0)⟩,
  ⟨⟨(3,1),(3,3),none⟩,p11,0,(0,0),(1,0)⟩,
  ⟨⟨(3,6),(1,5),none⟩,p12,1,(0,0),(1,0)⟩]
private theorem verify12 : verify g6 moves12 = true := by decide +kernel
private theorem seg12 (can : CanMate p12) : CanMate p6 ∧ ChessPawnRoomLine.Played g6 6 g12 :=
  replay (g := g6) (ss := moves12) verify12 can
private def moves24 : List Ply := [⟨⟨(4,1),(1,4),none⟩,p13,2,(0,0),(1,0)⟩,
  ⟨⟨(3,7),(3,6),none⟩,p14,3,(0,0),(3,0)⟩,
  ⟨⟨(1,4),(3,6),none⟩,p15,0,(0,0),(3,0)⟩,
  ⟨⟨(4,7),(3,6),none⟩,p16,0,(0,0),(3,0)⟩,
  ⟨⟨(6,0),(5,2),none⟩,p17,1,(0,0),(3,0)⟩,
  ⟨⟨(1,5),(3,4),none⟩,p18,0,(0,0),(6,0)⟩,
  ⟨⟨(2,2),(3,4),none⟩,p19,0,(0,0),(6,0)⟩,
  ⟨⟨(5,5),(3,4),none⟩,p20,0,(0,0),(6,0)⟩,
  ⟨⟨(2,1),(2,3),none⟩,p21,0,(0,0),(6,0)⟩,
  ⟨⟨(3,4),(1,3),none⟩,p22,1,(0,0),(6,0)⟩,
  ⟨⟨(4,0),(6,0),none⟩,p23,2,(0,0),(6,0)⟩,
  ⟨⟨(4,6),(4,5),none⟩,p24,0,(0,0),(4,0)⟩]
private theorem verify24 : verify g12 moves24 = true := by decide +kernel
private theorem seg24 (can : CanMate p24) : CanMate p12 ∧ ChessPawnRoomLine.Played g12 12 g24 :=
  replay (g := g12) (ss := moves24) verify24 can
private def moves36 : List Ply := [⟨⟨(5,0),(3,0),none⟩,p25,1,(0,0),(4,0)⟩,
  ⟨⟨(5,6),(5,5),none⟩,p26,0,(0,0),(3,0)⟩,
  ⟨⟨(0,1),(0,2),none⟩,p27,0,(0,0),(3,0)⟩,
  ⟨⟨(1,3),(0,5),none⟩,p28,1,(0,0),(3,0)⟩,
  ⟨⟨(1,1),(1,3),none⟩,p29,0,(0,0),(3,0)⟩,
  ⟨⟨(2,6),(2,5),none⟩,p30,0,(0,0),(3,0)⟩,
  ⟨⟨(5,2),(3,1),none⟩,p31,1,(0,0),(3,0)⟩,
  ⟨⟨(0,5),(2,6),none⟩,p32,2,(0,0),(3,0)⟩,
  ⟨⟨(3,1),(4,3),none⟩,p33,3,(0,0),(3,0)⟩,
  ⟨⟨(5,7),(4,6),none⟩,p34,4,(0,0),(0,1)⟩,
  ⟨⟨(2,0),(5,3),none⟩,p35,5,(0,0),(0,1)⟩,
  ⟨⟨(1,6),(1,5),none⟩,p36,0,(0,0),(2,0)⟩]
private theorem verify36 : verify g24 moves36 = true := by decide +kernel
private theorem seg36 (can : CanMate p36) : CanMate p24 ∧ ChessPawnRoomLine.Played g24 12 g36 :=
  replay (g := g24) (ss := moves36) verify36 can
private def moves48 : List Ply := [⟨⟨(0,0),(2,0),none⟩,p37,1,(0,0),(2,0)⟩,
  ⟨⟨(6,6),(6,4),none⟩,p38,0,(0,0),(0,0)⟩,
  ⟨⟨(5,3),(2,6),none⟩,p39,0,(0,0),(0,0)⟩,
  ⟨⟨(3,6),(2,6),none⟩,p40,0,(0,0),(0,0)⟩,
  ⟨⟨(3,3),(3,4),none⟩,p41,0,(0,0),(0,0)⟩,
  ⟨⟨(0,7),(3,7),none⟩,p42,1,(0,0),(0,0)⟩,
  ⟨⟨(3,4),(4,5),none⟩,p43,0,(0,0),(0,0)⟩,
  ⟨⟨(3,7),(3,0),none⟩,p44,0,(0,0),(0,0)⟩,
  ⟨⟨(2,0),(3,0),none⟩,p45,0,(0,0),(0,0)⟩,
  ⟨⟨(7,7),(3,7),none⟩,p46,1,(0,0),(2,0)⟩,
  ⟨⟨(3,0),(3,7),none⟩,p47,0,(0,0),(2,0)⟩,
  ⟨⟨(2,6),(3,7),none⟩,p48,0,(0,0),(2,0)⟩]
private theorem verify48 : verify g36 moves48 = true := by decide +kernel
private theorem seg48 (can : CanMate p48) : CanMate p36 ∧ ChessPawnRoomLine.Played g36 12 g48 :=
  replay (g := g36) (ss := moves48) verify48 can
private def moves60 : List Ply := [⟨⟨(6,1),(6,3),none⟩,p49,0,(0,0),(2,0)⟩,
  ⟨⟨(0,6),(0,5),none⟩,p50,0,(0,0),(2,0)⟩,
  ⟨⟨(5,1),(5,3),none⟩,p51,0,(0,0),(2,0)⟩,
  ⟨⟨(6,4),(5,3),none⟩,p52,0,(0,0),(2,0)⟩,
  ⟨⟨(6,0),(6,1),none⟩,p53,1,(0,0),(2,0)⟩,
  ⟨⟨(2,5),(2,4),none⟩,p54,0,(0,0),(3,0)⟩,
  ⟨⟨(1,3),(2,4),none⟩,p55,0,(0,0),(3,0)⟩,
  ⟨⟨(4,6),(2,4),none⟩,p56,0,(0,0),(6,0)⟩,
  ⟨⟨(4,3),(2,4),none⟩,p57,0,(0,0),(6,0)⟩,
  ⟨⟨(1,5),(2,4),none⟩,p58,0,(0,0),(6,0)⟩,
  ⟨⟨(6,1),(5,2),none⟩,p59,1,(0,0),(6,0)⟩,
  ⟨⟨(3,7),(4,6),none⟩,p60,2,(0,0),(6,0)⟩]
private theorem verify60 : verify g48 moves60 = true := by decide +kernel
private theorem seg60 (can : CanMate p60) : CanMate p48 ∧ ChessPawnRoomLine.Played g48 12 g60 :=
  replay (g := g48) (ss := moves60) verify60 can
private def moves72 : List Ply := [⟨⟨(5,2),(5,3),none⟩,p61,0,(0,0),(6,0)⟩,
  ⟨⟨(4,6),(4,5),none⟩,p62,0,(0,0),(6,1)⟩,
  ⟨⟨(0,2),(0,3),none⟩,p63,0,(0,0),(6,1)⟩,
  ⟨⟨(0,5),(0,4),none⟩,p64,0,(0,0),(0,2)⟩,
  ⟨⟨(5,3),(4,3),none⟩,p65,1,(0,0),(0,2)⟩,
  ⟨⟨(4,5),(3,5),none⟩,p66,2,(0,0),(0,2)⟩,
  ⟨⟨(7,1),(7,2),none⟩,p67,0,(0,0),(0,2)⟩,
  ⟨⟨(3,5),(4,5),none⟩,p68,1,(0,0),(7,1)⟩,
  ⟨⟨(7,2),(7,3),none⟩,p69,0,(0,0),(7,1)⟩,
  ⟨⟨(4,5),(3,5),none⟩,p70,1,(0,0),(7,1)⟩,
  ⟨⟨(4,3),(5,4),none⟩,p71,2,(0,0),(7,1)⟩,
  ⟨⟨(3,5),(4,6),none⟩,p72,3,(0,0),(7,1)⟩]
private theorem verify72 : verify g60 moves72 = true := by decide +kernel
private theorem seg72 (can : CanMate p72) : CanMate p60 ∧ ChessPawnRoomLine.Played g60 12 g72 :=
  replay (g := g60) (ss := moves72) verify72 can
private def moves84 : List Ply := [⟨⟨(7,3),(7,4),none⟩,p73,0,(0,0),(7,1)⟩,
  ⟨⟨(4,6),(5,6),none⟩,p74,1,(0,0),(7,1)⟩,
  ⟨⟨(6,3),(6,4),none⟩,p75,0,(0,0),(7,1)⟩,
  ⟨⟨(5,5),(6,4),none⟩,p76,0,(0,0),(5,4)⟩,
  ⟨⟨(5,4),(6,4),none⟩,p77,0,(0,0),(5,4)⟩,
  ⟨⟨(5,6),(4,5),none⟩,p78,1,(0,0),(6,4)⟩,
  ⟨⟨(6,4),(7,5),none⟩,p79,2,(0,0),(6,4)⟩,
  ⟨⟨(4,5),(4,4),none⟩,p80,3,(0,0),(7,4)⟩,
  ⟨⟨(7,5),(7,6),none⟩,p81,0,(0,0),(4,4)⟩,
  ⟨⟨(4,4),(3,3),none⟩,p82,1,(0,0),(4,4)⟩,
  ⟨⟨(7,6),(6,5),none⟩,p83,2,(0,0),(3,3)⟩,
  ⟨⟨(3,3),(2,3),none⟩,p84,0,(0,0),(3,3)⟩]
private theorem verify84 : verify g72 moves84 = true := by decide +kernel
private theorem seg84 (can : CanMate p84) : CanMate p72 ∧ ChessPawnRoomLine.Played g72 12 g84 :=
  replay (g := g72) (ss := moves84) verify84 can
private def moves95 : List Ply := [⟨⟨(7,4),(7,5),none⟩,p85,0,(0,0),(2,3)⟩,
  ⟨⟨(2,3),(1,2),none⟩,p86,1,(0,0),(2,3)⟩,
  ⟨⟨(7,5),(7,6),none⟩,p87,0,(0,0),(1,2)⟩,
  ⟨⟨(2,4),(2,3),none⟩,p88,0,(0,0),(1,2)⟩,
  ⟨⟨(7,6),(7,7),some .queen⟩,p89,0,(0,0),(1,2)⟩,
  ⟨⟨(2,3),(2,2),none⟩,p90,0,(0,0),(1,2)⟩,
  ⟨⟨(7,7),(1,7),none⟩,p91,1,(0,0),(1,2)⟩,
  ⟨⟨(1,2),(0,3),none⟩,p92,0,(0,0),(1,2)⟩,
  ⟨⟨(1,7),(1,0),none⟩,p93,1,(0,0),(2,2)⟩,
  ⟨⟨(0,3),(0,2),none⟩,p94,2,(0,0),(1,0)⟩,
  ⟨⟨(6,5),(5,4),none⟩,p95,3,(0,0),(1,0)⟩]
private theorem verify95 : verify g84 moves95 = true := by decide +kernel
private theorem seg95 (can : CanMate p95) : CanMate p84 ∧ ChessPawnRoomLine.Played g84 11 g95 :=
  replay (g := g84) (ss := moves95) verify95 can
private def moves96 : List Ply := [⟨⟨(0,4),(0,3),none⟩,p96,0,(0,0),(1,0)⟩]
private theorem verify96 : verify g95 moves96 = true := by decide +kernel
private theorem seg96 (can : CanMate p96) : CanMate p95 ∧ ChessPawnRoomLine.Played g95 1 g96 :=
  replay (g := g95) (ss := moves96) verify96 can
theorem can96 : CanMate p96 := terminal_possible
theorem can95 : CanMate p95 := (seg96 can96).1
theorem can84 : CanMate p84 := (seg95 can95).1
theorem can72 : CanMate p72 := (seg84 can84).1
theorem can60 : CanMate p60 := (seg72 can72).1
theorem can48 : CanMate p48 := (seg60 can60).1
theorem can36 : CanMate p36 := (seg48 can48).1
theorem can24 : CanMate p24 := (seg36 can36).1
theorem can12 : CanMate p12 := (seg24 can24).1
theorem can6 : CanMate p6 := (seg12 can12).1
theorem can5 : CanMate p5 := (seg6 can6).1
theorem can0 : CanMate p0 := (seg5 can5).1
theorem reached0 : ChessPawnRoomLine.Played initial 0 initial := .stop _
theorem reached5 : ChessPawnRoomLine.Played initial 5 g5 := ChessGuardedLine.joinPlay reached0 (seg5 can5).2
theorem reached6 : ChessPawnRoomLine.Played initial 6 g6 := ChessGuardedLine.joinPlay reached5 (seg6 can6).2
theorem reached12 : ChessPawnRoomLine.Played initial 12 g12 := ChessGuardedLine.joinPlay reached6 (seg12 can12).2
theorem reached24 : ChessPawnRoomLine.Played initial 24 g24 := ChessGuardedLine.joinPlay reached12 (seg24 can24).2
theorem reached36 : ChessPawnRoomLine.Played initial 36 g36 := ChessGuardedLine.joinPlay reached24 (seg36 can36).2
theorem reached48 : ChessPawnRoomLine.Played initial 48 g48 := ChessGuardedLine.joinPlay reached36 (seg48 can48).2
theorem reached60 : ChessPawnRoomLine.Played initial 60 g60 := ChessGuardedLine.joinPlay reached48 (seg60 can60).2
theorem reached72 : ChessPawnRoomLine.Played initial 72 g72 := ChessGuardedLine.joinPlay reached60 (seg72 can72).2
theorem reached84 : ChessPawnRoomLine.Played initial 84 g84 := ChessGuardedLine.joinPlay reached72 (seg84 can84).2
theorem reached95 : ChessPawnRoomLine.Played initial 95 g95 := ChessGuardedLine.joinPlay reached84 (seg95 can95).2
theorem reached96 : ChessPawnRoomLine.Played initial 96 g96 := ChessGuardedLine.joinPlay reached95 (seg96 can96).2
#print axioms reached96
end ChessMasterVarga
