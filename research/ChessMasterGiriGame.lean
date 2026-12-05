import ChessMasterGiriBoards

namespace ChessMasterGiri
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem terminal_possible : CanMate p84 :=
  ChessE5Line.matePath_sound (xs := [(⟨(1,3),(1,4),none⟩,ChessDefenseAdvance.packed 0x70000000c0090cccbc00c00005006060000006060306100060900000030000 .black false false false false none), (⟨(2,6),(2,2),none⟩,ChessDefenseAdvance.packed 0x70000000c0000cccbc00c00005006060000006060309100060900000030000 .white false false false false none), (⟨(1,2),(1,3),none⟩,ChessDefenseAdvance.packed 0x70000000c0000cccbc00c00005006060000016060309000060900000030000 .black false false false false none), (⟨(5,5),(3,4),none⟩,ChessDefenseAdvance.packed 0x70000000c0000ccc0c00c00005b06060000016060309000060900000030000 .white false false false false none)]) (by decide +kernel)
private def moves12 : List Ply := [⟨⟨(4,1),(4,3),none⟩,p1,0,(0,0),(0,0)⟩,
  ⟨⟨(3,6),(3,4),none⟩,p2,0,(0,0),(0,0)⟩,
  ⟨⟨(4,3),(3,4),none⟩,p3,0,(0,0),(0,0)⟩,
  ⟨⟨(3,7),(3,4),none⟩,p4,0,(0,0),(0,0)⟩,
  ⟨⟨(1,0),(2,2),none⟩,p5,1,(0,0),(0,0)⟩,
  ⟨⟨(3,4),(3,5),none⟩,p6,2,(0,0),(0,0)⟩,
  ⟨⟨(3,1),(3,3),none⟩,p7,0,(0,0),(0,0)⟩,
  ⟨⟨(6,7),(5,5),none⟩,p8,1,(0,0),(0,0)⟩,
  ⟨⟨(6,0),(5,2),none⟩,p9,2,(0,0),(1,0)⟩,
  ⟨⟨(2,6),(2,5),none⟩,p10,0,(0,0),(1,0)⟩,
  ⟨⟨(5,2),(4,4),none⟩,p11,1,(0,0),(1,0)⟩,
  ⟨⟨(1,7),(3,6),none⟩,p12,2,(0,0),(1,0)⟩]
private theorem verify12 : verify g0 moves12 = true := by decide +kernel
private theorem seg12 (can : CanMate p12) : CanMate p0 ∧ Played g0 12 g12 :=
  replay (g := g0) (ss := moves12) verify12 can
private def moves24 : List Ply := [⟨⟨(4,4),(2,3),none⟩,p13,3,(0,0),(1,0)⟩,
  ⟨⟨(3,5),(2,6),none⟩,p14,4,(0,0),(6,0)⟩,
  ⟨⟨(3,0),(5,2),none⟩,p15,5,(0,0),(6,0)⟩,
  ⟨⟨(3,6),(1,5),none⟩,p16,6,(0,0),(3,0)⟩,
  ⟨⟨(2,0),(5,3),none⟩,p17,7,(0,0),(3,0)⟩,
  ⟨⟨(2,6),(3,7),none⟩,p18,8,(0,0),(2,0)⟩,
  ⟨⟨(5,3),(4,4),none⟩,p19,9,(0,0),(2,0)⟩,
  ⟨⟨(2,7),(4,5),none⟩,p20,10,(0,0),(2,0)⟩,
  ⟨⟨(2,3),(4,2),none⟩,p21,11,(0,0),(2,0)⟩,
  ⟨⟨(6,6),(6,5),none⟩,p22,0,(0,0),(2,0)⟩,
  ⟨⟨(4,0),(2,0),none⟩,p23,1,(0,0),(2,0)⟩,
  ⟨⟨(5,7),(7,5),none⟩,p24,2,(0,0),(0,0)⟩]
private theorem verify24 : verify g12 moves24 = true := by decide +kernel
private theorem seg24 (can : CanMate p24) : CanMate p12 ∧ Played g12 12 g24 :=
  replay (g := g12) (ss := moves24) verify24 can
private def moves36 : List Ply := [⟨⟨(2,0),(1,0),none⟩,p25,3,(0,0),(0,0)⟩,
  ⟨⟨(7,5),(4,2),none⟩,p26,0,(0,0),(0,0)⟩,
  ⟨⟨(5,2),(4,2),none⟩,p27,0,(0,0),(0,0)⟩,
  ⟨⟨(5,5),(6,3),none⟩,p28,1,(0,0),(0,0)⟩,
  ⟨⟨(4,2),(4,0),none⟩,p29,2,(0,0),(0,0)⟩,
  ⟨⟨(6,3),(4,4),none⟩,p30,0,(0,0),(0,0)⟩,
  ⟨⟨(4,0),(4,4),none⟩,p31,0,(0,0),(0,0)⟩,
  ⟨⟨(4,7),(6,7),none⟩,p32,1,(0,0),(1,0)⟩,
  ⟨⟨(7,1),(7,3),none⟩,p33,0,(0,0),(1,0)⟩,
  ⟨⟨(1,5),(3,4),none⟩,p34,1,(0,0),(7,1)⟩,
  ⟨⟨(2,2),(4,3),none⟩,p35,2,(0,0),(7,1)⟩,
  ⟨⟨(3,7),(1,5),none⟩,p36,3,(0,0),(7,1)⟩]
private theorem verify36 : verify g24 moves36 = true := by decide +kernel
private theorem seg36 (can : CanMate p36) : CanMate p24 ∧ Played g24 12 g36 :=
  replay (g := g24) (ss := moves36) verify36 can
private def moves48 : List Ply := [⟨⟨(5,0),(2,3),none⟩,p37,4,(0,0),(7,1)⟩,
  ⟨⟨(1,5),(2,6),none⟩,p38,5,(0,0),(5,0)⟩,
  ⟨⟨(4,4),(6,4),none⟩,p39,6,(0,0),(5,0)⟩,
  ⟨⟨(2,6),(5,3),none⟩,p40,7,(0,0),(5,0)⟩,
  ⟨⟨(7,0),(4,0),none⟩,p41,8,(0,0),(5,0)⟩,
  ⟨⟨(7,6),(7,5),none⟩,p42,0,(0,0),(4,0)⟩,
  ⟨⟨(6,4),(5,3),none⟩,p43,0,(0,0),(4,0)⟩,
  ⟨⟨(3,4),(5,3),none⟩,p44,0,(0,0),(4,0)⟩,
  ⟨⟨(2,3),(5,0),none⟩,p45,1,(0,0),(4,0)⟩,
  ⟨⟨(1,6),(1,5),none⟩,p46,0,(0,0),(4,0)⟩,
  ⟨⟨(6,1),(6,2),none⟩,p47,0,(0,0),(4,0)⟩,
  ⟨⟨(5,3),(3,4),none⟩,p48,1,(0,0),(4,0)⟩]
private theorem verify48 : verify g36 moves48 = true := by decide +kernel
private theorem seg48 (can : CanMate p48) : CanMate p36 ∧ Played g36 12 g48 :=
  replay (g := g36) (ss := moves48) verify48 can
private def moves60 : List Ply := [⟨⟨(1,0),(2,0),none⟩,p49,2,(0,0),(4,0)⟩,
  ⟨⟨(0,7),(3,7),none⟩,p50,3,(0,0),(1,0)⟩,
  ⟨⟨(2,1),(2,2),none⟩,p51,0,(0,0),(1,0)⟩,
  ⟨⟨(5,7),(4,7),none⟩,p52,1,(0,0),(1,0)⟩,
  ⟨⟨(4,3),(3,1),none⟩,p53,2,(0,0),(1,0)⟩,
  ⟨⟨(3,4),(5,5),none⟩,p54,3,(0,0),(1,0)⟩,
  ⟨⟨(5,0),(2,3),none⟩,p55,4,(0,0),(1,0)⟩,
  ⟨⟨(4,5),(3,4),none⟩,p56,5,(0,0),(2,1)⟩,
  ⟨⟨(0,1),(0,3),none⟩,p57,0,(0,0),(2,1)⟩,
  ⟨⟨(6,7),(5,7),none⟩,p58,1,(0,0),(0,1)⟩,
  ⟨⟨(2,0),(2,1),none⟩,p59,2,(0,0),(0,1)⟩,
  ⟨⟨(3,7),(2,7),none⟩,p60,3,(0,0),(0,1)⟩]
private theorem verify60 : verify g48 moves60 = true := by decide +kernel
private theorem seg60 (can : CanMate p60) : CanMate p48 ∧ Played g48 12 g60 :=
  replay (g := g48) (ss := moves60) verify60 can
private def moves72 : List Ply := [⟨⟨(4,0),(4,1),none⟩,p61,4,(0,0),(0,1)⟩,
  ⟨⟨(4,7),(3,7),none⟩,p62,5,(0,0),(0,1)⟩,
  ⟨⟨(3,0),(4,0),none⟩,p63,6,(0,0),(0,1)⟩,
  ⟨⟨(3,4),(2,3),none⟩,p64,0,(0,0),(3,0)⟩,
  ⟨⟨(3,1),(2,3),none⟩,p65,0,(0,0),(3,0)⟩,
  ⟨⟨(2,5),(2,4),none⟩,p66,0,(0,0),(3,0)⟩,
  ⟨⟨(3,3),(2,4),none⟩,p67,0,(0,0),(3,0)⟩,
  ⟨⟨(2,7),(2,4),none⟩,p68,0,(0,0),(3,0)⟩,
  ⟨⟨(2,3),(4,4),none⟩,p69,1,(0,0),(3,0)⟩,
  ⟨⟨(4,6),(4,5),none⟩,p70,0,(0,0),(3,0)⟩,
  ⟨⟨(4,1),(4,2),none⟩,p71,1,(0,0),(3,0)⟩,
  ⟨⟨(3,7),(3,4),none⟩,p72,2,(0,0),(4,2)⟩]
private theorem verify72 : verify g60 moves72 = true := by decide +kernel
private theorem seg72 (can : CanMate p72) : CanMate p60 ∧ Played g60 12 g72 :=
  replay (g := g60) (ss := moves72) verify72 can
private def moves83 : List Ply := [⟨⟨(1,1),(1,3),none⟩,p73,0,(0,0),(4,2)⟩,
  ⟨⟨(2,4),(2,6),none⟩,p74,1,(0,0),(1,1)⟩,
  ⟨⟨(2,1),(1,2),none⟩,p75,2,(0,0),(1,1)⟩,
  ⟨⟨(3,4),(3,1),none⟩,p76,3,(0,0),(1,1)⟩,
  ⟨⟨(4,2),(4,1),none⟩,p77,4,(0,0),(1,1)⟩,
  ⟨⟨(3,1),(3,7),none⟩,p78,5,(0,0),(1,1)⟩,
  ⟨⟨(4,1),(4,2),none⟩,p79,6,(0,0),(1,1)⟩,
  ⟨⟨(3,7),(3,1),none⟩,p80,7,(0,0),(1,1)⟩,
  ⟨⟨(4,2),(4,1),none⟩,p81,8,(0,0),(1,1)⟩,
  ⟨⟨(3,1),(3,7),none⟩,p82,9,(0,0),(3,1)⟩,
  ⟨⟨(4,1),(4,2),none⟩,p83,10,(0,0),(1,2)⟩]
private theorem verify83 : verify g72 moves83 = true := by decide +kernel
private theorem seg83 (can : CanMate p83) : CanMate p72 ∧ Played g72 11 g83 :=
  replay (g := g72) (ss := moves83) verify83 can
private def moves84 : List Ply := [⟨⟨(3,7),(3,1),none⟩,p84,11,(1,1),(3,1)⟩]
private theorem verify84 : verify g83 moves84 = true := by decide +kernel
private theorem seg84 (can : CanMate p84) : CanMate p83 ∧ Played g83 1 g84 :=
  replay (g := g83) (ss := moves84) verify84 can
theorem can84 : CanMate p84 := terminal_possible
theorem can83 : CanMate p83 := (seg84 can84).1
theorem can72 : CanMate p72 := (seg83 can83).1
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
theorem reached83 : Played initial 83 g83 := ChessGuardedLine.joinPlay reached72 (seg83 can83).2
theorem reached84 : Played initial 84 g84 := ChessGuardedLine.joinPlay reached83 (seg84 can84).2
#print axioms reached84
end ChessMasterGiri
