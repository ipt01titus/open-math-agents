import ChessTalKristiansenBoards

namespace ChessTalKristiansen
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem can60 : CanMate p60 := ChessE5Line.matePath_sound (xs := [(⟨(4,5),(7,2),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac050000000c00b000000080c0250000006630060601000000 .black false false false false none), (⟨(7,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac070000000c00b000000080c0250000006630060601000000 .white false false false false none), (⟨(7,2),(7,4),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac070000002c00b000000080c0050000006630060601000000 .black false false false false none)]) (by decide +kernel)
private def moves60 : List Ply := [⟨⟨(6,7),(7,6),none⟩,p60,10,(0,0),(4,5)⟩]
private theorem seg60 : CanMate p59 ∧ Played g59 1 g60 := replay (g := g59) (ss := moves60) (by decide +kernel) can60
private theorem can59 : CanMate p59 := seg60.1
private def moves59 : List Ply := [⟨⟨(5,4),(4,5),none⟩,p59,9,(0,0),(5,4)⟩]
private theorem seg59 : CanMate p58 ∧ Played g58 1 g59 := replay (g := g58) (ss := moves59) (by decide +kernel) can59
private theorem can58 : CanMate p58 := seg59.1
private def moves58 : List Ply := [⟨⟨(7,6),(6,7),none⟩,p58,8,(0,0),(3,3)⟩]
private theorem seg58 : CanMate p57 ∧ Played g57 1 g58 := replay (g := g57) (ss := moves58) (by decide +kernel) can58
private theorem can57 : CanMate p57 := seg58.1
private def moves57 : List Ply := [⟨⟨(4,5),(5,4),none⟩,p57,7,(0,0),(5,1)⟩]
private theorem seg57 : CanMate p56 ∧ Played g56 1 g57 := replay (g := g56) (ss := moves57) (by decide +kernel) can57
private theorem can56 : CanMate p56 := seg57.1
private def moves56 : List Ply := [⟨⟨(6,7),(7,6),none⟩,p56,6,(0,0),(5,1)⟩]
private theorem seg56 : CanMate p55 ∧ Played g55 1 g56 := replay (g := g55) (ss := moves56) (by decide +kernel) can56
private theorem can55 : CanMate p55 := seg56.1
private def moves55 : List Ply := [⟨⟨(7,2),(4,5),none⟩,p55,5,(0,0),(5,1)⟩]
private theorem seg55 : CanMate p54 ∧ Played g54 1 g55 := replay (g := g54) (ss := moves55) (by decide +kernel) can55
private theorem can54 : CanMate p54 := seg55.1
private def moves54 : List Ply := [⟨⟨(7,6),(6,7),none⟩,p54,4,(0,0),(5,1)⟩]
private theorem seg54 : CanMate p53 ∧ Played g53 1 g54 := replay (g := g53) (ss := moves54) (by decide +kernel) can54
private theorem can53 : CanMate p53 := seg54.1
private def moves53 : List Ply := [⟨⟨(4,5),(7,2),none⟩,p53,3,(0,0),(5,0)⟩]
private theorem seg53 : CanMate p52 ∧ Played g52 1 g53 := replay (g := g52) (ss := moves53) (by decide +kernel) can53
private theorem can52 : CanMate p52 := seg53.1
private def moves52 : List Ply := [⟨⟨(6,7),(7,6),none⟩,p52,2,(0,0),(5,0)⟩]
private theorem seg52 : CanMate p51 ∧ Played g51 1 g52 := replay (g := g51) (ss := moves52) (by decide +kernel) can52
private theorem can51 : CanMate p51 := seg52.1
private def moves51 : List Ply := [⟨⟨(4,3),(4,5),none⟩,p51,1,(0,0),(5,0)⟩]
private theorem seg51 : CanMate p50 ∧ Played g50 1 g51 := replay (g := g50) (ss := moves51) (by decide +kernel) can51
private theorem can50 : CanMate p50 := seg51.1
private def moves50 : List Ply := [⟨⟨(4,1),(5,1),none⟩,p49,3,(0,0),(5,0)⟩, ⟨⟨(5,5),(3,3),none⟩,p50,0,(0,0),(5,0)⟩]
private theorem seg50 : CanMate p48 ∧ Played g48 2 g50 := replay (g := g48) (ss := moves50) (by decide +kernel) can50
private theorem can48 : CanMate p48 := seg50.1
private def moves48 : List Ply := [⟨⟨(5,3),(7,3),none⟩,p41,2,(0,0),(4,0)⟩, ⟨⟨(5,6),(5,5),none⟩,p42,0,(0,0),(4,0)⟩, ⟨⟨(4,4),(6,5),none⟩,p43,0,(0,0),(4,0)⟩, ⟨⟨(5,5),(6,4),none⟩,p44,0,(0,0),(4,0)⟩, ⟨⟨(5,0),(5,7),none⟩,p45,0,(0,0),(4,0)⟩, ⟨⟨(3,7),(5,7),none⟩,p46,0,(0,0),(4,0)⟩, ⟨⟨(7,3),(4,3),none⟩,p47,1,(0,0),(4,0)⟩, ⟨⟨(5,7),(5,5),none⟩,p48,2,(0,0),(5,0)⟩]
private theorem seg48 : CanMate p40 ∧ Played g40 8 g48 := replay (g := g40) (ss := moves48) (by decide +kernel) can48
private theorem can40 : CanMate p40 := seg48.1
private def moves40 : List Ply := [⟨⟨(5,2),(4,4),none⟩,p33,0,(0,0),(4,1)⟩, ⟨⟨(2,3),(2,2),none⟩,p34,0,(0,0),(4,1)⟩, ⟨⟨(1,1),(2,2),none⟩,p35,0,(0,0),(4,1)⟩, ⟨⟨(3,4),(2,2),none⟩,p36,0,(0,0),(1,1)⟩, ⟨⟨(3,1),(5,3),none⟩,p37,1,(0,0),(1,1)⟩, ⟨⟨(2,2),(4,1),none⟩,p38,0,(0,0),(1,1)⟩, ⟨⟨(4,0),(4,1),none⟩,p39,0,(0,0),(1,1)⟩, ⟨⟨(1,5),(3,4),none⟩,p40,1,(0,0),(4,0)⟩]
private theorem seg40 : CanMate p32 ∧ Played g32 8 g40 := replay (g := g32) (ss := moves40) (by decide +kernel) can40
private theorem can32 : CanMate p32 := seg40.1
private def moves32 : List Ply := [⟨⟨(4,3),(4,4),none⟩,p25,0,(0,0),(0,0)⟩, ⟨⟨(2,4),(2,3),none⟩,p26,0,(0,0),(0,0)⟩, ⟨⟨(3,2),(4,1),none⟩,p27,1,(0,0),(0,0)⟩, ⟨⟨(5,5),(3,4),none⟩,p28,2,(0,0),(4,1)⟩, ⟨⟨(5,3),(5,4),none⟩,p29,0,(0,0),(4,1)⟩, ⟨⟨(3,5),(4,4),none⟩,p30,0,(0,0),(4,1)⟩, ⟨⟨(5,4),(6,5),none⟩,p31,0,(0,0),(4,1)⟩, ⟨⟨(7,6),(6,5),none⟩,p32,0,(0,0),(4,1)⟩]
private theorem seg32 : CanMate p24 ∧ Played g24 8 g32 := replay (g := g24) (ss := moves32) (by decide +kernel) can32
private theorem can24 : CanMate p24 := seg32.1
private def moves24 : List Ply := [⟨⟨(4,0),(6,0),none⟩,p17,5,(0,0),(3,0)⟩, ⟨⟨(4,7),(6,7),none⟩,p18,6,(0,0),(4,0)⟩, ⟨⟨(0,0),(4,0),none⟩,p19,7,(0,0),(4,0)⟩, ⟨⟨(1,4),(1,3),none⟩,p20,0,(0,0),(0,0)⟩, ⟨⟨(2,2),(4,1),none⟩,p21,1,(0,0),(0,0)⟩, ⟨⟨(2,5),(2,4),none⟩,p22,0,(0,0),(0,0)⟩, ⟨⟨(4,1),(6,2),none⟩,p23,1,(0,0),(0,0)⟩, ⟨⟨(2,7),(1,6),none⟩,p24,2,(0,0),(0,0)⟩]
private theorem seg24 : CanMate p16 ∧ Played g16 8 g24 := replay (g := g16) (ss := moves24) (by decide +kernel) can24
private theorem can16 : CanMate p16 := seg24.1
private def moves16 : List Ply := [⟨⟨(3,0),(3,1),none⟩,p9,1,(0,0),(1,0)⟩, ⟨⟨(1,7),(3,6),none⟩,p10,2,(0,0),(1,0)⟩, ⟨⟨(5,1),(5,3),none⟩,p11,0,(0,0),(1,0)⟩, ⟨⟨(1,6),(1,4),none⟩,p12,0,(0,0),(1,0)⟩, ⟨⟨(6,0),(5,2),none⟩,p13,1,(0,0),(1,0)⟩, ⟨⟨(6,7),(5,5),none⟩,p14,2,(0,0),(2,0)⟩, ⟨⟨(5,0),(3,2),none⟩,p15,3,(0,0),(2,0)⟩, ⟨⟨(3,6),(1,5),none⟩,p16,4,(0,0),(3,0)⟩]
private theorem seg16 : CanMate p8 ∧ Played g8 8 g16 := replay (g := g8) (ss := moves16) (by decide +kernel) can16
private theorem can8 : CanMate p8 := seg16.1
private def moves8 : List Ply := [⟨⟨(4,1),(4,3),none⟩,p1,0,(0,0),(0,0)⟩, ⟨⟨(6,6),(6,5),none⟩,p2,0,(0,0),(0,0)⟩, ⟨⟨(3,1),(3,3),none⟩,p3,0,(0,0),(0,0)⟩, ⟨⟨(5,7),(6,6),none⟩,p4,1,(0,0),(0,0)⟩, ⟨⟨(1,0),(2,2),none⟩,p5,2,(0,0),(0,0)⟩, ⟨⟨(3,6),(3,5),none⟩,p6,0,(0,0),(0,0)⟩, ⟨⟨(2,0),(6,4),none⟩,p7,1,(0,0),(0,0)⟩, ⟨⟨(2,6),(2,5),none⟩,p8,0,(0,0),(0,0)⟩]
private theorem seg8 : CanMate p0 ∧ Played g0 8 g8 := replay (g := g0) (ss := moves8) (by decide +kernel) can8
private theorem can0 : CanMate p0 := seg8.1
private theorem reached0 : Played initial 0 initial := .stop _
theorem reached8 : Played initial 8 g8 := ChessGuardedLine.joinPlay reached0 seg8.2
theorem reached16 : Played initial 16 g16 := ChessGuardedLine.joinPlay reached8 seg16.2
theorem reached24 : Played initial 24 g24 := ChessGuardedLine.joinPlay reached16 seg24.2
theorem reached32 : Played initial 32 g32 := ChessGuardedLine.joinPlay reached24 seg32.2
theorem reached40 : Played initial 40 g40 := ChessGuardedLine.joinPlay reached32 seg40.2
theorem reached48 : Played initial 48 g48 := ChessGuardedLine.joinPlay reached40 seg48.2
theorem reached50 : Played initial 50 g50 := ChessGuardedLine.joinPlay reached48 seg50.2
theorem reached51 : Played initial 51 g51 := ChessGuardedLine.joinPlay reached50 seg51.2
theorem reached52 : Played initial 52 g52 := ChessGuardedLine.joinPlay reached51 seg52.2
theorem reached53 : Played initial 53 g53 := ChessGuardedLine.joinPlay reached52 seg53.2
theorem reached54 : Played initial 54 g54 := ChessGuardedLine.joinPlay reached53 seg54.2
theorem reached55 : Played initial 55 g55 := ChessGuardedLine.joinPlay reached54 seg55.2
theorem reached56 : Played initial 56 g56 := ChessGuardedLine.joinPlay reached55 seg56.2
theorem reached57 : Played initial 57 g57 := ChessGuardedLine.joinPlay reached56 seg57.2
theorem reached58 : Played initial 58 g58 := ChessGuardedLine.joinPlay reached57 seg58.2
theorem reached59 : Played initial 59 g59 := ChessGuardedLine.joinPlay reached58 seg59.2
theorem reached60 : Played initial 60 g60 := ChessGuardedLine.joinPlay reached59 seg60.2
#print axioms reached59
#print axioms reached60
end ChessTalKristiansen
