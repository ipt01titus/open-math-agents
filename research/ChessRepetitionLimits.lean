import ChessMasterReplay
import ChessRepetitionClock

namespace ChessRepetitionLimits
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private abbrev p0 := initial.pos
private abbrev g0 := initial
private def p1 := ChessDefenseAdvance.packed 0x9ba78ab9cccccccc000000000000000000000000005000006666666630412453 .black true true true true none
private def p2 := ChessDefenseAdvance.packed 0x90a78ab9cccccccc00b000000000000000000000005000006666666630412453 .white true true true true none
private def p3 := ChessDefenseAdvance.packed 0x90a78ab9cccccccc00b000000000000000000000000000006666666635412453 .black true true true true none
private def p4 := ChessDefenseAdvance.packed 0x9ba78ab9cccccccc000000000000000000000000000000006666666635412453 .white true true true true none
private def p5 := ChessDefenseAdvance.packed 0x9ba78ab9cccccccc000000000000000000000000005000006666666630412453 .black true true true true none
private def p6 := ChessDefenseAdvance.packed 0x90a78ab9cccccccc00b000000000000000000000005000006666666630412453 .white true true true true none
private def p7 := ChessDefenseAdvance.packed 0x90a78ab9cccccccc00b000000000000000000000000000006666666635412453 .black true true true true none
private def p8 := ChessDefenseAdvance.packed 0x9ba78ab9cccccccc000000000000000000000000000000006666666635412453 .white true true true true none
private def p9 := ChessDefenseAdvance.packed 0x9ba78ab9cccccccc000000000000000000000000005000006666666630412453 .black true true true true none
private def p10 := ChessDefenseAdvance.packed 0x90a78ab9cccccccc00b000000000000000000000005000006666666630412453 .white true true true true none
private def p11 := ChessDefenseAdvance.packed 0x90a78ab9cccccccc00b000000000000000000000000000006666666635412453 .black true true true true none
private def p12 := ChessDefenseAdvance.packed 0x9ba78ab9cccccccc000000000000000000000000000000006666666635412453 .white true true true true none
private def p13 := ChessDefenseAdvance.packed 0x9ba78ab9cccccccc000000000000000000000000005000006666666630412453 .black true true true true none
private def p14 := ChessDefenseAdvance.packed 0x90a78ab9cccccccc00b000000000000000000000005000006666666630412453 .white true true true true none
private def p15 := ChessDefenseAdvance.packed 0x90a78ab9cccccccc00b000000000000000000000000000006666666635412453 .black true true true true none
private def p16 := ChessDefenseAdvance.packed 0x9ba78ab9cccccccc000000000000000000000000000000006666666635412453 .white true true true true none
def g7 : Game := ⟨p7,7,[p6,p5,p4,p3,p2,p1,p0]⟩
def g8 : Game := ⟨p8,8,[p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g15 : Game := ⟨p15,15,[p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g16 : Game := ⟨p16,16,[p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
private theorem can16 : CanMate p16 := ChessE5Line.matePath_sound (xs := [(⟨(5,1),(5,2),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9cccccccc000000000000000000000000006000006606666635412453 .black true true true true none), (⟨(4,6),(4,4),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9ccc0cccc00000000000c000000000000006000006606666635412453 .white true true true true (some (4,5))), (⟨(6,1),(6,3),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9ccc0cccc00000000000c000006000000006000006006666635412453 .black true true true true (some (6,2))), (⟨(3,7),(7,3),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0cccc00000000000c000086000000006000006006666635412453 .white true true true true none)]) (by decide +kernel)
private def steps16 : List Ply := [⟨⟨(5,5),(6,7),none⟩,p16,16,(0,0),(6,0)⟩]
private theorem seg16 : CanMate p15 ∧ Played g15 1 g16 := replay (g := g15) (ss := steps16) (by decide +kernel) can16
private theorem can15 : CanMate p15 := seg16.1
private def steps15 : List Ply := [⟨⟨(6,0),(5,2),none⟩,p9,9,(0,0),(6,0)⟩, ⟨⟨(6,7),(5,5),none⟩,p10,10,(0,0),(6,0)⟩, ⟨⟨(5,2),(6,0),none⟩,p11,11,(0,0),(6,0)⟩, ⟨⟨(5,5),(6,7),none⟩,p12,12,(0,0),(6,0)⟩, ⟨⟨(6,0),(5,2),none⟩,p13,13,(0,0),(6,0)⟩, ⟨⟨(6,7),(5,5),none⟩,p14,14,(0,0),(6,0)⟩, ⟨⟨(5,2),(6,0),none⟩,p15,15,(0,0),(6,0)⟩]
private theorem seg15 : CanMate p8 ∧ Played g8 7 g15 := replay (g := g8) (ss := steps15) (by decide +kernel) can15
private theorem can8 : CanMate p8 := seg15.1
private def steps8 : List Ply := [⟨⟨(5,5),(6,7),none⟩,p8,8,(0,0),(0,0)⟩]
private theorem seg8 : CanMate p7 ∧ Played g7 1 g8 := replay (g := g7) (ss := steps8) (by decide +kernel) can8
private theorem can7 : CanMate p7 := seg8.1
private def steps7 : List Ply := [⟨⟨(6,0),(5,2),none⟩,p1,1,(0,0),(0,0)⟩, ⟨⟨(6,7),(5,5),none⟩,p2,2,(0,0),(0,0)⟩, ⟨⟨(5,2),(6,0),none⟩,p3,3,(0,0),(0,0)⟩, ⟨⟨(5,5),(6,7),none⟩,p4,4,(0,0),(0,0)⟩, ⟨⟨(6,0),(5,2),none⟩,p5,5,(0,0),(0,0)⟩, ⟨⟨(6,7),(5,5),none⟩,p6,6,(0,0),(0,0)⟩, ⟨⟨(5,2),(6,0),none⟩,p7,7,(0,0),(0,0)⟩]
private theorem seg7 : CanMate p0 ∧ Played g0 7 g7 := replay (g := g0) (ss := steps7) (by decide +kernel) can7
private theorem can0 : CanMate p0 := seg7.1
private theorem reached0 : Played initial 0 initial := .stop _
theorem reached7 : Played initial 7 g7 := ChessGuardedLine.joinPlay reached0 seg7.2
theorem reached8 : Played initial 8 g8 := ChessGuardedLine.joinPlay reached7 seg8.2
theorem reached15 : Played initial 15 g15 := ChessGuardedLine.joinPlay reached8 seg15.2
theorem reached16 : Played initial 16 g16 := ChessGuardedLine.joinPlay reached15 seg16.2
theorem firstClaim : CanClaimDraw g7 ∧ ¬ Repeated 3 g7 := by
  refine ⟨.inr (.inr ⟨⟨(5,5),(6,7),none⟩,by decide,.inl (by decide +kernel)⟩),by decide +kernel⟩
theorem firstThree : Repeated 3 g8 := by decide +kernel
theorem firstFive : Repeated 5 g16 ∧ Ended g16 .draw := by
  have r : Repeated 5 g16 := by decide +kernel
  exact ⟨r,.inr ⟨by decide,rfl,.inr (.inr (.inl r))⟩⟩
#print axioms reached16
#print axioms firstClaim
#print axioms firstThree
#print axioms firstFive
end ChessRepetitionLimits
