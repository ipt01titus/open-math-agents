import ChessHistoryTrim
import ChessMasterReplay

namespace ChessRepeatedMateWitness
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessMasterReplay
open ChessCheckingMate ChessPawnRoomLine ChessHistorySignature ChessReachableHistory ChessHistoryTrim
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
private def p0 := ChessDefenseAdvance.packed 0x9ba78ab9cccccccc000000000000000000060000000000006660666635412453 .black true true true true (some (4,2))
private def p1 := ChessDefenseAdvance.packed 0x9ba78ab9ccc0cccc00000000000c000000060000000000006660666635412453 .white true true true true (some (4,5))
private def p2 := ChessDefenseAdvance.packed 0x9ba78ab9ccc0cccc00000000000c000000060000000000006664666635012453 .black true true true true none
private def p3 := ChessDefenseAdvance.packed 0x9b078ab9cccacccc00000000000c000000060000000000006664666635012453 .white true true true true none
private def p4 := ChessDefenseAdvance.packed 0x9b078ab9cccacccc00000000000c000000060400000000006660666635012453 .black true true true true none
private def p5 := ChessDefenseAdvance.packed 0x9b078ab9ccc0cccc00000000000c0a0000060400000000006660666635012453 .white true true true true none
private def p6 := ChessDefenseAdvance.packed 0x9b078ab9ccc0cccc00000000000c0a0000060400002000006660666635010453 .black true true true true none
private def p7 := ChessDefenseAdvance.packed 0x9b070ab9ccc0cccc00800000000c0a0000060400002000006660666635010453 .white true true true true none
private def p8 := ChessDefenseAdvance.packed 0x9b070ab9ccc0cccc00800000000c0a0000060400020000006660666635010453 .black true true true true none
private def p9 := ChessDefenseAdvance.packed 0x9b070ab9ccc8cccc00000000000c0a0000060400020000006660666635010453 .white true true true true none
private def p10 := ChessDefenseAdvance.packed 0x9b070ab9ccc8cccc00000000000c0a0000060400200000006660666635010453 .black true true true true none
private def p11 := ChessDefenseAdvance.packed 0x9b078ab9ccc0cccc00000000000c0a0000060400200000006660666635010453 .white true true true true none
private def p12 := ChessDefenseAdvance.packed 0x9b078ab9ccc0cccc00000000200c0a0000060400000000006660666635010453 .black true true true true none
private def p13 := ChessDefenseAdvance.packed 0x90078ab9ccc0cccc00b00000200c0a0000060400000000006660666635010453 .white true true true true none
private def p14 := ChessDefenseAdvance.packed 0x90078ab9ccc0cccc00b00000200c0a0000060400000005006660666635010403 .black true true true true none
private def p15 := ChessDefenseAdvance.packed 0x90078a09ccc0cccc00b00b00200c0a0000060400000005006660666635010403 .white true true true true none
private def p16 := ChessDefenseAdvance.packed 0x90078a09ccc0cccc00b00b00200c0a0000060400000000006660666635010453 .black true true true true none
private def p17 := ChessDefenseAdvance.packed 0x90078ab9cc20cccc00b00000000c0a0000060400000000006660666635010453 .black true true true true none
private def p18 := ChessDefenseAdvance.packed 0x9ba78ab9ccc0cccc00000000000c000000060400000000006660666635012453 .black true true true true none
def mateMove : Move := ⟨(7,4),(5,6),none⟩
private theorem canFinish : CanMate p13 :=
  ChessE5Line.matePath_sound (xs := [(mateMove,p17)]) (by decide +kernel)
def third : Game := ⟨p13,20,[p16, p15, p14, p13, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0, initial.pos]⟩
private def thirdLine : List Ply := [⟨⟨(4,1),(4,3),none⟩,p0,0,(0,0),(0,0)⟩,
  ⟨⟨(4,6),(4,4),none⟩,p1,0,(0,0),(0,0)⟩,
  ⟨⟨(5,0),(4,1),none⟩,p2,1,(0,0),(0,0)⟩,
  ⟨⟨(5,7),(4,6),none⟩,p3,2,(0,0),(0,0)⟩,
  ⟨⟨(4,1),(2,3),none⟩,p4,3,(0,0),(0,0)⟩,
  ⟨⟨(4,6),(2,4),none⟩,p5,4,(0,0),(0,0)⟩,
  ⟨⟨(3,0),(5,2),none⟩,p6,5,(0,0),(0,0)⟩,
  ⟨⟨(3,7),(5,5),none⟩,p7,6,(0,0),(0,0)⟩,
  ⟨⟨(5,2),(6,2),none⟩,p8,7,(0,0),(3,0)⟩,
  ⟨⟨(5,5),(4,6),none⟩,p9,8,(0,0),(3,0)⟩,
  ⟨⟨(6,2),(7,2),none⟩,p10,9,(0,0),(3,0)⟩,
  ⟨⟨(4,6),(3,7),none⟩,p11,10,(0,0),(3,0)⟩,
  ⟨⟨(7,2),(7,4),none⟩,p12,11,(0,0),(3,0)⟩,
  ⟨⟨(6,7),(5,5),none⟩,p13,12,(0,0),(3,0)⟩,
  ⟨⟨(1,0),(2,2),none⟩,p14,13,(0,0),(3,0)⟩,
  ⟨⟨(1,7),(2,5),none⟩,p15,14,(0,0),(1,0)⟩,
  ⟨⟨(2,2),(1,0),none⟩,p16,15,(0,0),(1,0)⟩,
  ⟨⟨(2,5),(1,7),none⟩,p13,16,(0,0),(7,4)⟩,
  ⟨⟨(1,0),(2,2),none⟩,p14,17,(0,0),(7,4)⟩,
  ⟨⟨(1,7),(2,5),none⟩,p15,18,(0,0),(1,0)⟩,
  ⟨⟨(2,2),(1,0),none⟩,p16,19,(0,0),(1,0)⟩,
  ⟨⟨(2,5),(1,7),none⟩,p13,20,(0,0),(2,5)⟩]
theorem thirdReached : Played initial 22 third :=
  (replay (g := initial) (ss := thirdLine) (by decide +kernel) (show CanMate p13 from canFinish)).2
def fifth : Game := ⟨p13,20,[p16, p15, p14, p13, p16, p15, p14, p13, p16, p15, p14, p13, p16, p15, p14, p13, p12, p5, p18, p1, p0, initial.pos]⟩
private def fifthLine : List Ply := [⟨⟨(4,1),(4,3),none⟩,p0,0,(0,0),(0,0)⟩,
  ⟨⟨(4,6),(4,4),none⟩,p1,0,(0,0),(0,0)⟩,
  ⟨⟨(5,0),(2,3),none⟩,p18,1,(0,0),(0,0)⟩,
  ⟨⟨(5,7),(2,4),none⟩,p5,2,(0,0),(0,0)⟩,
  ⟨⟨(3,0),(7,4),none⟩,p12,3,(0,0),(0,0)⟩,
  ⟨⟨(6,7),(5,5),none⟩,p13,4,(0,0),(0,0)⟩,
  ⟨⟨(1,0),(2,2),none⟩,p14,5,(0,0),(0,0)⟩,
  ⟨⟨(1,7),(2,5),none⟩,p15,6,(0,0),(0,0)⟩,
  ⟨⟨(2,2),(1,0),none⟩,p16,7,(0,0),(1,0)⟩,
  ⟨⟨(2,5),(1,7),none⟩,p13,8,(0,0),(1,0)⟩,
  ⟨⟨(1,0),(2,2),none⟩,p14,9,(0,0),(3,0)⟩,
  ⟨⟨(1,7),(2,5),none⟩,p15,10,(0,0),(1,0)⟩,
  ⟨⟨(2,2),(1,0),none⟩,p16,11,(0,0),(1,0)⟩,
  ⟨⟨(2,5),(1,7),none⟩,p13,12,(0,0),(2,5)⟩,
  ⟨⟨(1,0),(2,2),none⟩,p14,13,(1,0),(3,0)⟩,
  ⟨⟨(1,7),(2,5),none⟩,p15,14,(0,0),(1,0)⟩,
  ⟨⟨(2,2),(1,0),none⟩,p16,15,(0,0),(1,0)⟩,
  ⟨⟨(2,5),(1,7),none⟩,p13,16,(0,0),(2,5)⟩,
  ⟨⟨(1,0),(2,2),none⟩,p14,17,(1,0),(3,0)⟩,
  ⟨⟨(1,7),(2,5),none⟩,p15,18,(0,0),(1,0)⟩,
  ⟨⟨(2,2),(1,0),none⟩,p16,19,(0,0),(1,0)⟩,
  ⟨⟨(2,5),(1,7),none⟩,p13,20,(0,0),(2,5)⟩]
theorem fifthReached : Played initial 22 fifth :=
  (replay (g := initial) (ss := fifthLine) (by decide +kernel) (show CanMate p13 from canFinish)).2

theorem sameBoardClock : third.pos = fifth.pos ∧ third.clock = fifth.clock ∧ third.clock = 20 := ⟨rfl,rfl,rfl⟩

private def agrees (p : Position) := decide (twice third p ↔ twice fifth p)
private theorem comparisons : (third.earlier ++ fifth.earlier).all agrees = true := by decide +kernel

theorem sameTwice (p : Position) : twice third p ↔ twice fifth p := by
  classical
  by_cases found : ∃ q ∈ third.earlier ++ fifth.earlier, Same p q
  · obtain ⟨q,mem,eq⟩ := found
    have result : twice third q ↔ twice fifth q := of_decide_eq_true (List.all_eq_true.mp comparisons q mem)
    unfold twice
    rw [visits_same eq,visits_same eq]; exact result
  · have zero (xs : List Position) (inc : ∀ q ∈ xs, q ∈ third.earlier ++ fifth.earlier) : visits p xs = 0 := by
      have never (q) (h : q ∈ xs) : ¬ Same p q := fun same => found ⟨q,inc q h,same⟩
      simpa [visits,List.filter_eq_nil_iff] using never
    simp [twice,zero third.earlier (fun _ h => List.mem_append_left _ h),
      zero fifth.earlier (fun _ h => List.mem_append_right _ h)]

theorem optionalThird : Repeated 3 third ∧ ¬ Repeated 5 third := by decide +kernel

theorem whiteWins : Guarantees .white (fun o => o = .whiteWins) third := by
  have moveOK : Legal third.pos mateMove := by decide
  have live := ChessGuardedLine.live_of moveOK (fun dead => dead canFinish) optionalThird.2 (by decide : third.clock < 150)
  exact .move mateMove live rfl moveOK (ChessCheckingMate.mate_end rfl (by decide +kernel))

theorem fifthEnded : Ended fifth .draw := by
  have noMate : ¬ Checkmate fifth.pos := fun h => h.2 ⟨mateMove,by decide⟩
  exact Or.inr ⟨noMate,rfl,Or.inr (Or.inr (Or.inl (by decide +kernel)))⟩

theorem differentBlackValues : ¬ ChessRestart.Safe .black third ∧ ChessRestart.Safe .black fifth := by
  constructor
  · exact ChessClockDefense.loss_incompatible (c := .black) whiteWins
  · exact .ended fifthEnded (by intro h; cases h)

#print axioms thirdReached
#print axioms fifthReached
#print axioms sameTwice
#print axioms differentBlackValues
end ChessRepeatedMateWitness
