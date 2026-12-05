import ChessPletnevBoards

namespace ChessPletnev
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private theorem canEnd : CanMate p86 :=
  ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c000800b0c003006c00046000000000000000010000 .black false false false false none), (⟨(7,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x90000c00000c07c20c000800b0c003006c00046000000000000000010000 .white false false false false none), (⟨(4,5),(5,4),none⟩,ChessDefenseAdvance.packed 0x90000c00000c07c00c000820b0c003006c00046000000000000000010000 .black false false false false none), (⟨(6,5),(7,4),none⟩,ChessDefenseAdvance.packed 0x90000c00000c00c00c007820b0c003006c00046000000000000000010000 .white false false false false none), (⟨(6,3),(7,3),none⟩,ChessDefenseAdvance.packed 0x90000c00000c00c00c007820b0c030006c00046000000000000000010000 .black false false false false none)]) (by decide +kernel)
private def moves8 : List Ply := [⟨⟨(1,0),(2,2),none⟩,p1,1,(0,0),(0,0)⟩,
  ⟨⟨(3,6),(3,4),none⟩,p2,0,(0,0),(0,0)⟩,
  ⟨⟨(4,1),(4,3),none⟩,p3,0,(0,0),(0,0)⟩,
  ⟨⟨(4,6),(4,5),none⟩,p4,0,(0,0),(0,0)⟩,
  ⟨⟨(4,3),(3,4),none⟩,p5,0,(0,0),(0,0)⟩,
  ⟨⟨(4,5),(3,4),none⟩,p6,0,(0,0),(0,0)⟩,
  ⟨⟨(6,0),(5,2),none⟩,p7,1,(0,0),(0,0)⟩,
  ⟨⟨(6,7),(5,5),none⟩,p8,2,(0,0),(0,0)⟩]
private theorem seg8 (can : CanMate p8) : CanMate p0 ∧ Played g0 8 g8 :=
  replay (g := g0) (ss := moves8) (by decide +kernel) can
private def moves16 : List Ply := [⟨⟨(3,1),(3,3),none⟩,p9,0,(0,0),(1,0)⟩,
  ⟨⟨(5,7),(4,6),none⟩,p10,1,(0,0),(6,0)⟩,
  ⟨⟨(5,0),(3,2),none⟩,p11,2,(0,0),(6,0)⟩,
  ⟨⟨(2,7),(6,3),none⟩,p12,3,(0,0),(5,0)⟩,
  ⟨⟨(7,1),(7,2),none⟩,p13,0,(0,0),(5,0)⟩,
  ⟨⟨(6,3),(7,4),none⟩,p14,1,(0,0),(5,0)⟩,
  ⟨⟨(4,0),(6,0),none⟩,p15,2,(0,0),(5,0)⟩,
  ⟨⟨(4,7),(6,7),none⟩,p16,3,(0,0),(4,0)⟩]
private theorem seg16 (can : CanMate p16) : CanMate p8 ∧ Played g8 8 g16 :=
  replay (g := g8) (ss := moves16) (by decide +kernel) can
private def moves24 : List Ply := [⟨⟨(6,1),(6,3),none⟩,p17,0,(0,0),(4,0)⟩,
  ⟨⟨(7,4),(6,5),none⟩,p18,1,(0,0),(4,0)⟩,
  ⟨⟨(3,2),(6,5),none⟩,p19,0,(0,0),(4,0)⟩,
  ⟨⟨(7,6),(6,5),none⟩,p20,0,(0,0),(4,0)⟩,
  ⟨⟨(2,0),(5,3),none⟩,p21,1,(0,0),(4,0)⟩,
  ⟨⟨(1,7),(3,6),none⟩,p22,2,(0,0),(2,0)⟩,
  ⟨⟨(5,0),(4,0),none⟩,p23,3,(0,0),(2,0)⟩,
  ⟨⟨(4,6),(1,3),none⟩,p24,4,(0,0),(2,0)⟩]
private theorem seg24 (can : CanMate p24) : CanMate p16 ∧ Played g16 8 g24 :=
  replay (g := g16) (ss := moves24) (by decide +kernel) can
private def moves32 : List Ply := [⟨⟨(5,2),(3,1),none⟩,p25,5,(0,0),(2,0)⟩,
  ⟨⟨(2,6),(2,5),none⟩,p26,0,(0,0),(2,0)⟩,
  ⟨⟨(0,1),(0,2),none⟩,p27,0,(0,0),(2,0)⟩,
  ⟨⟨(1,3),(2,2),none⟩,p28,0,(0,0),(2,0)⟩,
  ⟨⟨(1,1),(2,2),none⟩,p29,0,(0,0),(2,0)⟩,
  ⟨⟨(3,7),(0,4),none⟩,p30,1,(0,0),(4,0)⟩,
  ⟨⟨(3,0),(5,2),none⟩,p31,2,(0,0),(4,0)⟩,
  ⟨⟨(5,7),(4,7),none⟩,p32,3,(0,0),(3,0)⟩]
private theorem seg32 (can : CanMate p32) : CanMate p24 ∧ Played g24 8 g32 :=
  replay (g := g24) (ss := moves32) (by decide +kernel) can
private def moves40 : List Ply := [⟨⟨(5,3),(3,5),none⟩,p33,4,(0,0),(3,0)⟩,
  ⟨⟨(0,4),(0,3),none⟩,p34,5,(0,0),(3,0)⟩,
  ⟨⟨(5,2),(3,2),none⟩,p35,6,(0,0),(3,0)⟩,
  ⟨⟨(1,6),(1,4),none⟩,p36,0,(0,0),(3,0)⟩,
  ⟨⟨(6,0),(6,1),none⟩,p37,1,(0,0),(3,0)⟩,
  ⟨⟨(3,6),(1,5),none⟩,p38,2,(0,0),(3,0)⟩,
  ⟨⟨(5,1),(5,2),none⟩,p39,0,(0,0),(3,0)⟩,
  ⟨⟨(1,5),(2,3),none⟩,p40,1,(0,0),(5,1)⟩]
private theorem seg40 (can : CanMate p40) : CanMate p32 ∧ Played g32 8 g40 :=
  replay (g := g32) (ss := moves40) (by decide +kernel) can
private def moves48 : List Ply := [⟨⟨(3,1),(2,3),none⟩,p41,0,(0,0),(5,1)⟩,
  ⟨⟨(3,4),(2,3),none⟩,p42,0,(0,0),(5,1)⟩,
  ⟨⟨(3,2),(3,1),none⟩,p43,1,(0,0),(5,1)⟩,
  ⟨⟨(5,5),(3,4),none⟩,p44,2,(0,0),(3,1)⟩,
  ⟨⟨(7,2),(7,3),none⟩,p45,0,(0,0),(3,1)⟩,
  ⟨⟨(0,7),(3,7),none⟩,p46,1,(0,0),(3,1)⟩,
  ⟨⟨(3,5),(4,4),none⟩,p47,2,(0,0),(3,1)⟩,
  ⟨⟨(5,6),(5,5),none⟩,p48,0,(0,0),(3,1)⟩]
private theorem seg48 (can : CanMate p48) : CanMate p40 ∧ Played g40 8 g48 :=
  replay (g := g40) (ss := moves48) (by decide +kernel) can
private def moves56 : List Ply := [⟨⟨(4,4),(6,2),none⟩,p49,1,(0,0),(3,1)⟩,
  ⟨⟨(4,7),(4,0),none⟩,p50,0,(0,0),(3,1)⟩,
  ⟨⟨(0,0),(4,0),none⟩,p51,0,(0,0),(4,0)⟩,
  ⟨⟨(0,3),(0,2),none⟩,p52,0,(0,0),(0,0)⟩,
  ⟨⟨(3,1),(4,1),none⟩,p53,1,(0,0),(0,0)⟩,
  ⟨⟨(0,2),(2,2),none⟩,p54,0,(0,0),(0,0)⟩,
  ⟨⟨(4,1),(4,5),none⟩,p55,1,(0,0),(0,0)⟩,
  ⟨⟨(6,7),(7,6),none⟩,p56,2,(0,0),(0,0)⟩]
private theorem seg56 (can : CanMate p56) : CanMate p48 ∧ Played g48 8 g56 :=
  replay (g := g48) (ss := moves56) (by decide +kernel) can
private def moves64 : List Ply := [⟨⟨(7,3),(7,4),none⟩,p57,0,(0,0),(0,0)⟩,
  ⟨⟨(2,2),(2,1),none⟩,p58,0,(0,0),(0,0)⟩,
  ⟨⟨(4,0),(4,1),none⟩,p59,1,(0,0),(0,0)⟩,
  ⟨⟨(2,1),(3,2),none⟩,p60,2,(0,0),(4,0)⟩,
  ⟨⟨(7,4),(6,5),none⟩,p61,0,(0,0),(4,0)⟩,
  ⟨⟨(7,6),(6,5),none⟩,p62,0,(0,0),(4,0)⟩,
  ⟨⟨(4,1),(4,3),none⟩,p63,1,(0,0),(4,0)⟩,
  ⟨⟨(6,5),(7,6),none⟩,p64,2,(0,0),(4,0)⟩]
private theorem seg64 (can : CanMate p64) : CanMate p56 ∧ Played g56 8 g64 :=
  replay (g := g56) (ss := moves64) (by decide +kernel) can
private def moves72 : List Ply := [⟨⟨(6,3),(6,4),none⟩,p65,0,(0,0),(4,0)⟩,
  ⟨⟨(3,2),(3,1),none⟩,p66,1,(0,0),(4,0)⟩,
  ⟨⟨(6,1),(6,0),none⟩,p67,2,(0,0),(4,0)⟩,
  ⟨⟨(3,1),(2,0),none⟩,p68,3,(0,0),(6,0)⟩,
  ⟨⟨(6,0),(6,1),none⟩,p69,4,(0,0),(2,0)⟩,
  ⟨⟨(2,0),(3,1),none⟩,p70,5,(0,0),(2,0)⟩,
  ⟨⟨(6,1),(6,0),none⟩,p71,6,(0,0),(3,1)⟩,
  ⟨⟨(3,1),(2,0),none⟩,p72,7,(0,0),(6,0)⟩]
private theorem seg72 (can : CanMate p72) : CanMate p64 ∧ Played g64 8 g72 :=
  replay (g := g64) (ss := moves72) (by decide +kernel) can
private def moves73 : List Ply := [⟨⟨(6,0),(6,1),none⟩,p73,8,(0,0),(2,0)⟩]
private theorem seg73 (can : CanMate p73) : CanMate p72 ∧ Played g72 1 g73 :=
  replay (g := g72) (ss := moves73) (by decide +kernel) can
private def moves74 : List Ply := [⟨⟨(2,0),(3,1),none⟩,p74,9,(0,0),(2,0)⟩]
private theorem seg74 (can : CanMate p74) : CanMate p73 ∧ Played g73 1 g74 :=
  replay (g := g73) (ss := moves74) (by decide +kernel) can
private def moves75 : List Ply := [⟨⟨(6,1),(6,0),none⟩,p75,10,(0,0),(3,1)⟩]
private theorem seg75 (can : CanMate p75) : CanMate p74 ∧ Played g74 1 g75 :=
  replay (g := g74) (ss := moves75) (by decide +kernel) can
private def moves76 : List Ply := [⟨⟨(3,1),(2,0),none⟩,p76,11,(0,0),(6,0)⟩]
private theorem seg76 (can : CanMate p76) : CanMate p75 ∧ Played g75 1 g76 :=
  replay (g := g75) (ss := moves76) (by decide +kernel) can
private def moves77 : List Ply := [⟨⟨(6,0),(6,1),none⟩,p77,12,(0,0),(2,0)⟩]
private theorem seg77 (can : CanMate p77) : CanMate p76 ∧ Played g76 1 g77 :=
  replay (g := g76) (ss := moves77) (by decide +kernel) can
private def moves78 : List Ply := [⟨⟨(2,0),(6,4),none⟩,p78,0,(0,0),(2,0)⟩]
private theorem seg78 (can : CanMate p78) : CanMate p77 ∧ Played g77 1 g78 :=
  replay (g := g77) (ss := moves78) (by decide +kernel) can
private def moves80 : List Ply := [⟨⟨(4,3),(6,3),none⟩,p79,1,(0,0),(6,4)⟩,
  ⟨⟨(3,4),(4,2),none⟩,p80,2,(0,0),(6,3)⟩]
private theorem seg80 (can : CanMate p80) : CanMate p78 ∧ Played g78 2 g80 :=
  replay (g := g78) (ss := moves80) (by decide +kernel) can
private def moves86 : List Ply := [⟨⟨(6,1),(5,1),none⟩,p81,3,(0,0),(4,2)⟩,
  ⟨⟨(4,2),(3,4),none⟩,p82,4,(0,0),(5,1)⟩,
  ⟨⟨(5,1),(6,1),none⟩,p83,5,(0,0),(5,1)⟩,
  ⟨⟨(7,6),(6,5),none⟩,p84,6,(0,0),(6,3)⟩,
  ⟨⟨(6,1),(5,1),none⟩,p85,7,(0,0),(6,3)⟩,
  ⟨⟨(6,5),(7,6),none⟩,p86,8,(0,0),(5,1)⟩]
private theorem seg86 (can : CanMate p86) : CanMate p80 ∧ Played g80 6 g86 :=
  replay (g := g80) (ss := moves86) (by decide +kernel) can
private theorem can86 : CanMate p86 := canEnd
private theorem can80 : CanMate p80 := (seg86 can86).1
private theorem can78 : CanMate p78 := (seg80 can80).1
private theorem can77 : CanMate p77 := (seg78 can78).1
private theorem can76 : CanMate p76 := (seg77 can77).1
private theorem can75 : CanMate p75 := (seg76 can76).1
private theorem can74 : CanMate p74 := (seg75 can75).1
private theorem can73 : CanMate p73 := (seg74 can74).1
private theorem can72 : CanMate p72 := (seg73 can73).1
private theorem can64 : CanMate p64 := (seg72 can72).1
private theorem can56 : CanMate p56 := (seg64 can64).1
private theorem can48 : CanMate p48 := (seg56 can56).1
private theorem can40 : CanMate p40 := (seg48 can48).1
private theorem can32 : CanMate p32 := (seg40 can40).1
private theorem can24 : CanMate p24 := (seg32 can32).1
private theorem can16 : CanMate p16 := (seg24 can24).1
private theorem can8 : CanMate p8 := (seg16 can16).1
private theorem can0 : CanMate p0 := (seg8 can8).1
theorem reached0 : Played initial 0 initial := .stop _
theorem reached8 : Played initial 8 g8 := ChessGuardedLine.joinPlay reached0 (seg8 can8).2
theorem reached16 : Played initial 16 g16 := ChessGuardedLine.joinPlay reached8 (seg16 can16).2
theorem reached24 : Played initial 24 g24 := ChessGuardedLine.joinPlay reached16 (seg24 can24).2
theorem reached32 : Played initial 32 g32 := ChessGuardedLine.joinPlay reached24 (seg32 can32).2
theorem reached40 : Played initial 40 g40 := ChessGuardedLine.joinPlay reached32 (seg40 can40).2
theorem reached48 : Played initial 48 g48 := ChessGuardedLine.joinPlay reached40 (seg48 can48).2
theorem reached56 : Played initial 56 g56 := ChessGuardedLine.joinPlay reached48 (seg56 can56).2
theorem reached64 : Played initial 64 g64 := ChessGuardedLine.joinPlay reached56 (seg64 can64).2
theorem reached72 : Played initial 72 g72 := ChessGuardedLine.joinPlay reached64 (seg72 can72).2
theorem reached73 : Played initial 73 g73 := ChessGuardedLine.joinPlay reached72 (seg73 can73).2
theorem reached74 : Played initial 74 g74 := ChessGuardedLine.joinPlay reached73 (seg74 can74).2
theorem reached75 : Played initial 75 g75 := ChessGuardedLine.joinPlay reached74 (seg75 can75).2
theorem reached76 : Played initial 76 g76 := ChessGuardedLine.joinPlay reached75 (seg76 can76).2
theorem reached77 : Played initial 77 g77 := ChessGuardedLine.joinPlay reached76 (seg77 can77).2
theorem reached78 : Played initial 78 g78 := ChessGuardedLine.joinPlay reached77 (seg78 can78).2
theorem reached80 : Played initial 80 g80 := ChessGuardedLine.joinPlay reached78 (seg80 can80).2
theorem reached86 : Played initial 86 g86 := ChessGuardedLine.joinPlay reached80 (seg86 can86).2
#print axioms reached86
end ChessPletnev
