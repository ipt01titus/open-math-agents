import ChessMasterNakaBoards

namespace ChessMasterNaka
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem terminal_possible : CanMate p37 :=
  ChessE5Line.matePath_sound (xs := [(⟨(3,3),(2,3),none⟩,ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0000000700020000006660064601000030 .white false false false false none), (⟨(6,2),(1,2),none⟩,ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0000000700000000206660064601000030 .black false false false false none)]) (by decide +kernel)
private def moves12 : List Ply := [⟨⟨(4,1),(4,3),none⟩,p1,0,(0,0),(0,0)⟩,
  ⟨⟨(3,6),(3,4),none⟩,p2,0,(0,0),(0,0)⟩,
  ⟨⟨(4,3),(3,4),none⟩,p3,0,(0,0),(0,0)⟩,
  ⟨⟨(3,7),(3,4),none⟩,p4,0,(0,0),(0,0)⟩,
  ⟨⟨(1,0),(2,2),none⟩,p5,1,(0,0),(0,0)⟩,
  ⟨⟨(3,4),(0,4),none⟩,p6,2,(0,0),(0,0)⟩,
  ⟨⟨(1,1),(1,3),none⟩,p7,0,(0,0),(0,0)⟩,
  ⟨⟨(0,4),(1,3),none⟩,p8,0,(0,0),(0,0)⟩,
  ⟨⟨(0,0),(1,0),none⟩,p9,1,(0,0),(1,0)⟩,
  ⟨⟨(1,3),(3,5),none⟩,p10,2,(0,0),(0,0)⟩,
  ⟨⟨(3,1),(3,3),none⟩,p11,0,(0,0),(0,0)⟩,
  ⟨⟨(3,5),(3,7),none⟩,p12,1,(0,0),(0,0)⟩]
private theorem verify12 : verify g0 moves12 = true := by decide +kernel
private theorem seg12 (can : CanMate p12) : CanMate p0 ∧ Played g0 12 g12 :=
  replay (g := g0) (ss := moves12) verify12 can
private def moves24 : List Ply := [⟨⟨(5,0),(2,3),none⟩,p13,2,(0,0),(0,0)⟩,
  ⟨⟨(6,7),(5,5),none⟩,p14,3,(0,0),(0,0)⟩,
  ⟨⟨(6,0),(5,2),none⟩,p15,4,(0,0),(0,0)⟩,
  ⟨⟨(4,6),(4,5),none⟩,p16,0,(0,0),(0,0)⟩,
  ⟨⟨(4,0),(6,0),none⟩,p17,1,(0,0),(0,0)⟩,
  ⟨⟨(5,7),(4,6),none⟩,p18,2,(0,0),(4,0)⟩,
  ⟨⟨(5,2),(4,4),none⟩,p19,3,(0,0),(4,0)⟩,
  ⟨⟨(4,7),(6,7),none⟩,p20,4,(0,0),(4,0)⟩,
  ⟨⟨(5,0),(4,0),none⟩,p21,5,(0,0),(4,0)⟩,
  ⟨⟨(2,6),(2,4),none⟩,p22,0,(0,0),(4,0)⟩,
  ⟨⟨(3,3),(3,4),none⟩,p23,0,(0,0),(4,0)⟩,
  ⟨⟨(4,5),(3,4),none⟩,p24,0,(0,0),(4,0)⟩]
private theorem verify24 : verify g12 moves24 = true := by decide +kernel
private theorem seg24 (can : CanMate p24) : CanMate p12 ∧ Played g12 12 g24 :=
  replay (g := g12) (ss := moves24) verify24 can
private def moves29 : List Ply := [⟨⟨(2,2),(3,4),none⟩,p25,0,(0,0),(4,0)⟩,
  ⟨⟨(2,7),(4,5),none⟩,p26,1,(0,0),(4,0)⟩,
  ⟨⟨(4,4),(5,6),none⟩,p27,0,(0,0),(4,0)⟩,
  ⟨⟨(6,7),(5,6),none⟩,p28,0,(0,0),(4,0)⟩,
  ⟨⟨(4,0),(4,5),none⟩,p29,0,(0,0),(4,0)⟩]
private theorem verify29 : verify g24 moves29 = true := by decide +kernel
private theorem seg29 (can : CanMate p29) : CanMate p24 ∧ Played g24 5 g29 :=
  replay (g := g24) (ss := moves29) verify29 can
private def moves30 : List Ply := [⟨⟨(5,6),(4,5),none⟩,p30,0,(0,0),(4,0)⟩]
private theorem verify30 : verify g29 moves30 = true := by decide +kernel
private theorem seg30 (can : CanMate p30) : CanMate p29 ∧ Played g29 1 g30 :=
  replay (g := g29) (ss := moves30) verify30 can
private def moves31 : List Ply := [⟨⟨(3,4),(5,5),none⟩,p31,0,(0,0),(4,0)⟩]
private theorem verify31 : verify g30 moves31 = true := by decide +kernel
private theorem seg31 (can : CanMate p31) : CanMate p30 ∧ Played g30 1 g31 :=
  replay (g := g30) (ss := moves31) verify31 can
private def moves32 : List Ply := [⟨⟨(4,5),(5,5),none⟩,p32,0,(0,0),(4,0)⟩]
private theorem verify32 : verify g31 moves32 = true := by decide +kernel
private theorem seg32 (can : CanMate p32) : CanMate p31 ∧ Played g31 1 g32 :=
  replay (g := g31) (ss := moves32) verify32 can
private def moves34 : List Ply := [⟨⟨(3,0),(5,2),none⟩,p33,1,(0,0),(4,0)⟩,
  ⟨⟨(5,5),(4,4),none⟩,p34,2,(0,0),(3,0)⟩]
private theorem verify34 : verify g32 moves34 = true := by decide +kernel
private theorem seg34 (can : CanMate p34) : CanMate p32 ∧ Played g32 2 g34 :=
  replay (g := g32) (ss := moves34) verify34 can
private def moves36 : List Ply := [⟨⟨(5,2),(6,2),none⟩,p35,3,(0,0),(3,0)⟩,
  ⟨⟨(4,4),(3,3),none⟩,p36,4,(0,0),(3,0)⟩]
private theorem verify36 : verify g34 moves36 = true := by decide +kernel
private theorem seg36 (can : CanMate p36) : CanMate p34 ∧ Played g34 2 g36 :=
  replay (g := g34) (ss := moves36) verify36 can
private def moves37 : List Ply := [⟨⟨(2,0),(1,1),none⟩,p37,5,(0,0),(3,0)⟩]
private theorem verify37 : verify g36 moves37 = true := by decide +kernel
private theorem seg37 (can : CanMate p37) : CanMate p36 ∧ Played g36 1 g37 :=
  replay (g := g36) (ss := moves37) verify37 can
theorem can37 : CanMate p37 := terminal_possible
theorem can36 : CanMate p36 := (seg37 can37).1
theorem can34 : CanMate p34 := (seg36 can36).1
theorem can32 : CanMate p32 := (seg34 can34).1
theorem can31 : CanMate p31 := (seg32 can32).1
theorem can30 : CanMate p30 := (seg31 can31).1
theorem can29 : CanMate p29 := (seg30 can30).1
theorem can24 : CanMate p24 := (seg29 can29).1
theorem can12 : CanMate p12 := (seg24 can24).1
theorem can0 : CanMate p0 := (seg12 can12).1
theorem reached0 : Played initial 0 initial := .stop _
theorem reached12 : Played initial 12 g12 := ChessGuardedLine.joinPlay reached0 (seg12 can12).2
theorem reached24 : Played initial 24 g24 := ChessGuardedLine.joinPlay reached12 (seg24 can24).2
theorem reached29 : Played initial 29 g29 := ChessGuardedLine.joinPlay reached24 (seg29 can29).2
theorem reached30 : Played initial 30 g30 := ChessGuardedLine.joinPlay reached29 (seg30 can30).2
theorem reached31 : Played initial 31 g31 := ChessGuardedLine.joinPlay reached30 (seg31 can31).2
theorem reached32 : Played initial 32 g32 := ChessGuardedLine.joinPlay reached31 (seg32 can32).2
theorem reached34 : Played initial 34 g34 := ChessGuardedLine.joinPlay reached32 (seg34 can34).2
theorem reached36 : Played initial 36 g36 := ChessGuardedLine.joinPlay reached34 (seg36 can36).2
theorem reached37 : Played initial 37 g37 := ChessGuardedLine.joinPlay reached36 (seg37 can37).2
#print axioms reached37
end ChessMasterNaka
