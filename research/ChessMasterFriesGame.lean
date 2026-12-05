import ChessMasterFriesBoards

namespace ChessMasterFries
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem terminal_possible : CanMate p62 :=
  ChessE5Line.matePath_sound (xs := [(⟨(3,2),(6,5),none⟩,ChessDefenseAdvance.packed 0x9000b7000c0625c008c0000c00000606000000009060000060003000100 .black false false false false none), (⟨(5,6),(5,7),none⟩,ChessDefenseAdvance.packed 0x7009000b0000c0625c008c0000c00000606000000009060000060003000100 .white false false false false none), (⟨(6,5),(6,6),none⟩,ChessDefenseAdvance.packed 0x700900020000c0605c008c0000c00000606000000009060000060003000100 .black false false false false none)]) (by decide +kernel)
private def moves5 : List Ply := [⟨⟨(4,1),(4,3),none⟩,p1,0,(0,0),(0,0)⟩,
  ⟨⟨(2,6),(2,5),none⟩,p2,0,(0,0),(0,0)⟩,
  ⟨⟨(1,0),(2,2),none⟩,p3,1,(0,0),(0,0)⟩,
  ⟨⟨(3,6),(3,4),none⟩,p4,0,(0,0),(0,0)⟩,
  ⟨⟨(4,3),(3,4),none⟩,p5,0,(0,0),(0,0)⟩]
private theorem verify5 : verify g0 moves5 = true := by decide +kernel
private theorem seg5 (can : CanMate p5) : CanMate p0 ∧ ChessPawnRoomLine.Played g0 5 g5 :=
  replay (g := g0) (ss := moves5) verify5 can
private def moves6 : List Ply := [⟨⟨(2,5),(3,4),none⟩,p6,0,(0,0),(0,0)⟩]
private theorem verify6 : verify g5 moves6 = true := by decide +kernel
private theorem seg6 (can : CanMate p6) : CanMate p5 ∧ ChessPawnRoomLine.Played g5 1 g6 :=
  replay (g := g5) (ss := moves6) verify6 can
private def moves12 : List Ply := [⟨⟨(3,1),(3,3),none⟩,p7,0,(0,0),(0,0)⟩,
  ⟨⟨(1,7),(2,5),none⟩,p8,1,(0,0),(0,0)⟩,
  ⟨⟨(2,0),(5,3),none⟩,p9,2,(0,0),(1,0)⟩,
  ⟨⟨(0,6),(0,5),none⟩,p10,0,(0,0),(1,0)⟩,
  ⟨⟨(6,0),(4,1),none⟩,p11,1,(0,0),(1,0)⟩,
  ⟨⟨(6,7),(5,5),none⟩,p12,2,(0,0),(2,0)⟩]
private theorem verify12 : verify g6 moves12 = true := by decide +kernel
private theorem seg12 (can : CanMate p12) : CanMate p6 ∧ ChessPawnRoomLine.Played g6 6 g12 :=
  replay (g := g6) (ss := moves12) verify12 can
private def moves24 : List Ply := [⟨⟨(3,0),(3,1),none⟩,p13,3,(0,0),(2,0)⟩,
  ⟨⟨(2,7),(5,4),none⟩,p14,4,(0,0),(2,0)⟩,
  ⟨⟨(4,1),(6,2),none⟩,p15,5,(0,0),(2,0)⟩,
  ⟨⟨(5,4),(6,5),none⟩,p16,6,(0,0),(2,0)⟩,
  ⟨⟨(7,1),(7,3),none⟩,p17,0,(0,0),(2,0)⟩,
  ⟨⟨(7,6),(7,5),none⟩,p18,0,(0,0),(3,0)⟩,
  ⟨⟨(7,3),(7,4),none⟩,p19,0,(0,0),(3,0)⟩,
  ⟨⟨(6,5),(7,6),none⟩,p20,1,(0,0),(3,0)⟩,
  ⟨⟨(5,0),(3,2),none⟩,p21,2,(0,0),(3,0)⟩,
  ⟨⟨(7,6),(3,2),none⟩,p22,0,(0,0),(5,0)⟩,
  ⟨⟨(3,1),(3,2),none⟩,p23,0,(0,0),(5,0)⟩,
  ⟨⟨(4,6),(4,5),none⟩,p24,0,(0,0),(5,0)⟩]
private theorem verify24 : verify g12 moves24 = true := by decide +kernel
private theorem seg24 (can : CanMate p24) : CanMate p12 ∧ ChessPawnRoomLine.Played g12 12 g24 :=
  replay (g := g12) (ss := moves24) verify24 can
private def moves36 : List Ply := [⟨⟨(0,1),(0,2),none⟩,p25,0,(0,0),(5,0)⟩,
  ⟨⟨(5,7),(3,5),none⟩,p26,1,(0,0),(5,0)⟩,
  ⟨⟨(6,2),(4,1),none⟩,p27,2,(0,0),(5,0)⟩,
  ⟨⟨(3,5),(5,3),none⟩,p28,0,(0,0),(5,0)⟩,
  ⟨⟨(4,1),(5,3),none⟩,p29,0,(0,0),(5,0)⟩,
  ⟨⟨(3,7),(1,5),none⟩,p30,1,(0,0),(0,1)⟩,
  ⟨⟨(4,0),(2,0),none⟩,p31,2,(0,0),(0,1)⟩,
  ⟨⟨(4,7),(6,7),none⟩,p32,3,(0,0),(0,0)⟩,
  ⟨⟨(6,1),(6,3),none⟩,p33,0,(0,0),(0,0)⟩,
  ⟨⟨(5,7),(3,7),none⟩,p34,1,(0,0),(0,0)⟩,
  ⟨⟨(7,0),(6,0),none⟩,p35,2,(0,0),(0,0)⟩,
  ⟨⟨(5,5),(4,3),none⟩,p36,3,(0,0),(0,0)⟩]
private theorem verify36 : verify g24 moves36 = true := by decide +kernel
private theorem seg36 (can : CanMate p36) : CanMate p24 ∧ ChessPawnRoomLine.Played g24 12 g36 :=
  replay (g := g24) (ss := moves36) verify36 can
private def moves48 : List Ply := [⟨⟨(6,3),(6,4),none⟩,p37,0,(0,0),(0,0)⟩,
  ⟨⟨(7,5),(6,4),none⟩,p38,0,(0,0),(0,0)⟩,
  ⟨⟨(5,3),(7,2),none⟩,p39,1,(0,0),(0,0)⟩,
  ⟨⟨(5,6),(5,5),none⟩,p40,0,(0,0),(6,0)⟩,
  ⟨⟨(5,1),(5,2),none⟩,p41,0,(0,0),(6,0)⟩,
  ⟨⟨(4,3),(2,2),none⟩,p42,0,(0,0),(6,0)⟩,
  ⟨⟨(1,1),(2,2),none⟩,p43,0,(0,0),(6,0)⟩,
  ⟨⟨(2,5),(4,6),none⟩,p44,1,(0,0),(1,1)⟩,
  ⟨⟨(5,2),(5,3),none⟩,p45,0,(0,0),(1,1)⟩,
  ⟨⟨(6,4),(6,3),none⟩,p46,0,(0,0),(1,1)⟩,
  ⟨⟨(6,0),(6,3),none⟩,p47,0,(0,0),(1,1)⟩,
  ⟨⟨(4,6),(5,4),none⟩,p48,1,(0,0),(6,0)⟩]
private theorem verify48 : verify g36 moves48 = true := by decide +kernel
private theorem seg48 (can : CanMate p48) : CanMate p36 ∧ ChessPawnRoomLine.Played g36 12 g48 :=
  replay (g := g36) (ss := moves48) verify48 can
private def moves60 : List Ply := [⟨⟨(3,0),(6,0),none⟩,p49,2,(0,0),(6,0)⟩,
  ⟨⟨(3,7),(3,6),none⟩,p50,3,(0,0),(3,0)⟩,
  ⟨⟨(6,3),(6,5),none⟩,p51,4,(0,0),(3,0)⟩,
  ⟨⟨(3,6),(5,6),none⟩,p52,5,(0,0),(3,0)⟩,
  ⟨⟨(7,4),(7,5),none⟩,p53,0,(0,0),(3,0)⟩,
  ⟨⟨(0,7),(2,7),none⟩,p54,1,(0,0),(3,0)⟩,
  ⟨⟨(7,2),(5,1),none⟩,p55,2,(0,0),(3,0)⟩,
  ⟨⟨(5,6),(2,6),none⟩,p56,3,(0,0),(3,0)⟩,
  ⟨⟨(5,1),(6,3),none⟩,p57,4,(0,0),(3,0)⟩,
  ⟨⟨(2,6),(2,2),none⟩,p58,0,(0,0),(6,3)⟩,
  ⟨⟨(6,3),(5,5),none⟩,p59,0,(0,0),(2,2)⟩,
  ⟨⟨(6,7),(5,6),none⟩,p60,1,(0,0),(2,2)⟩]
private theorem verify60 : verify g48 moves60 = true := by decide +kernel
private theorem seg60 (can : CanMate p60) : CanMate p48 ∧ ChessPawnRoomLine.Played g48 12 g60 :=
  replay (g := g48) (ss := moves60) verify60 can
private def moves61 : List Ply := [⟨⟨(6,5),(6,6),none⟩,p61,0,(0,0),(2,2)⟩]
private theorem verify61 : verify g60 moves61 = true := by decide +kernel
private theorem seg61 (can : CanMate p61) : CanMate p60 ∧ ChessPawnRoomLine.Played g60 1 g61 :=
  replay (g := g60) (ss := moves61) verify61 can
private def moves62 : List Ply := [⟨⟨(5,4),(6,6),none⟩,p62,0,(0,0),(2,2)⟩]
private theorem verify62 : verify g61 moves62 = true := by decide +kernel
private theorem seg62 (can : CanMate p62) : CanMate p61 ∧ ChessPawnRoomLine.Played g61 1 g62 :=
  replay (g := g61) (ss := moves62) verify62 can
theorem can62 : CanMate p62 := terminal_possible
theorem can61 : CanMate p61 := (seg62 can62).1
theorem can60 : CanMate p60 := (seg61 can61).1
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
theorem reached61 : ChessPawnRoomLine.Played initial 61 g61 := ChessGuardedLine.joinPlay reached60 (seg61 can61).2
theorem reached62 : ChessPawnRoomLine.Played initial 62 g62 := ChessGuardedLine.joinPlay reached61 (seg62 can62).2
#print axioms reached62
end ChessMasterFries
