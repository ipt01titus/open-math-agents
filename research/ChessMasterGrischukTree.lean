import ChessMasterGrischukBoards
import ChessClockBounded

namespace ChessMasterGrischukTree
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessClockSearch ChessClockAttack
def b0 := ChessDefenseAdvance.packed 0x7000009aa90800020000c00030000c0000000006000640000000c6003000010 .white false false false false none
def b1 := ChessDefenseAdvance.packed 0x7000009aa90800020000c00030000c000000000600064000000016003000000 .black false false false false none
def b2 := ChessDefenseAdvance.packed 0x7000009aa90000020000c00030000c000000000600084000000016003000000 .white false false false false none
def b3 := ChessDefenseAdvance.packed 0x7000009aa90000020000c00030000c000000000600084100000006003000000 .black false false false false none
def b4 := ChessDefenseAdvance.packed 0x7000009aa90000020000c00030000c000000800600004100000006003000000 .white false false false false none
theorem t4 : test .white 3 b4 2 = true := by
  apply (ChessClockBounded.defender (by decide : b4.turn = .white)).mpr
  exact .inl (isMate (by decide) (by decide))
theorem t3 : test .white 4 b3 1 = true := by
  apply (ChessClockBounded.attacker (by decide : b3.turn ≠ .white)).mpr
  refine ⟨by decide,⟨(3,2),(2,3),none⟩,by decide,?_⟩
  have eq : play b3 ⟨(3,2),(2,3),none⟩ = b4 := ChessSafetyGraph.posEq_sound (by decide)
  have clock : nextClock b3 ⟨(3,2),(2,3),none⟩ 1 = 2 := by decide
  rw [eq,clock]; exact t4
def b5 := ChessDefenseAdvance.packed 0x7000009aa90000020000c00030000c000000000600084000000006003000100 .black false false false false none
def b6 := ChessDefenseAdvance.packed 0x7000000aa90000020000c00030000c000000000600084000000006003000109 .white false false false false none
theorem t6 : test .white 3 b6 2 = true := by
  apply (ChessClockBounded.defender (by decide : b6.turn = .white)).mpr
  exact .inl (isMate (by decide) (by decide))
theorem t5 : test .white 4 b5 1 = true := by
  apply (ChessClockBounded.attacker (by decide : b5.turn ≠ .white)).mpr
  refine ⟨by decide,⟨(0,7),(0,0),none⟩,by decide,?_⟩
  have eq : play b5 ⟨(0,7),(0,0),none⟩ = b6 := ChessSafetyGraph.posEq_sound (by decide)
  have clock : nextClock b5 ⟨(0,7),(0,0),none⟩ 1 = 2 := by decide
  rw [eq,clock]; exact t6
theorem t2 : test .white 5 b2 0 = true := by
  apply (ChessClockBounded.defender (by decide : b2.turn = .white)).mpr
  refine .inr ⟨⟨by decide,⟨(2,1),(1,2),none⟩,by decide⟩,?_⟩
  intro m hm
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(2,1),(1,2),none⟩,⟨(2,1),(2,0),none⟩]) (by decide) hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · refine ⟨by decide,?_⟩
    have eq : play b2 ⟨(2,1),(1,2),none⟩ = b3 := ChessSafetyGraph.posEq_sound (by decide)
    have clock : nextClock b2 ⟨(2,1),(1,2),none⟩ 0 = 1 := by decide
    rw [eq,clock]; exact t3
  · refine ⟨by decide,?_⟩
    have eq : play b2 ⟨(2,1),(2,0),none⟩ = b5 := ChessSafetyGraph.posEq_sound (by decide)
    have clock : nextClock b2 ⟨(2,1),(2,0),none⟩ 0 = 1 := by decide
    rw [eq,clock]; exact t5
theorem t1 : test .white 6 b1 0 = true := by
  apply (ChessClockBounded.attacker (by decide : b1.turn ≠ .white)).mpr
  refine ⟨by decide,⟨(3,6),(3,2),none⟩,by decide,?_⟩
  have eq : play b1 ⟨(3,6),(3,2),none⟩ = b2 := ChessSafetyGraph.posEq_sound (by decide)
  have clock : nextClock b1 ⟨(3,6),(3,2),none⟩ 0 = 0 := by decide
  rw [eq,clock]; exact t2
def b7 := ChessDefenseAdvance.packed 0x7000009aa90800020000c00030000c0000000006000640000000c6003000100 .black false false false false none
def b8 := ChessDefenseAdvance.packed 0x7000000aa90800020000c00030000c0000000006000640000000c6003000109 .white false false false false none
def b9 := ChessDefenseAdvance.packed 0x7000000aa90800020000c00030000c0000000006000640000001c6003000009 .black false false false false none
def b10 := ChessDefenseAdvance.packed 0x7000000aa90000020000c00030000c0000000006000840000001c6003000009 .white false false false false none
theorem t10 : test .white 3 b10 0 = true := by
  apply (ChessClockBounded.defender (by decide : b10.turn = .white)).mpr
  exact .inl (isMate (by decide) (by decide))
theorem t9 : test .white 4 b9 3 = true := by
  apply (ChessClockBounded.attacker (by decide : b9.turn ≠ .white)).mpr
  refine ⟨by decide,⟨(3,6),(3,2),none⟩,by decide,?_⟩
  have eq : play b9 ⟨(3,6),(3,2),none⟩ = b10 := ChessSafetyGraph.posEq_sound (by decide)
  have clock : nextClock b9 ⟨(3,6),(3,2),none⟩ 3 = 0 := by decide
  rw [eq,clock]; exact t10
def b11 := ChessDefenseAdvance.packed 0x7000000aa90800020000c00030000c000000000600064000000016003000009 .black false false false false none
def b12 := ChessDefenseAdvance.packed 0x7000000aa90000020000c00030000c000000000600084000000016003000009 .white false false false false none
def b13 := ChessDefenseAdvance.packed 0x7000000aa90000020000c00030000c000000000600084100000006003000009 .black false false false false none
def b14 := ChessDefenseAdvance.packed 0x7000000aa90000020000c00030000c000000800600004100000006003000009 .white false false false false none
theorem t14 : test .white 1 b14 2 = true := by
  apply (ChessClockBounded.defender (by decide : b14.turn = .white)).mpr
  exact .inl (isMate (by decide) (by decide))
theorem t13 : test .white 2 b13 1 = true := by
  apply (ChessClockBounded.attacker (by decide : b13.turn ≠ .white)).mpr
  refine ⟨by decide,⟨(3,2),(2,3),none⟩,by decide,?_⟩
  have eq : play b13 ⟨(3,2),(2,3),none⟩ = b14 := ChessSafetyGraph.posEq_sound (by decide)
  have clock : nextClock b13 ⟨(3,2),(2,3),none⟩ 1 = 2 := by decide
  rw [eq,clock]; exact t14
theorem t12 : test .white 3 b12 0 = true := by
  apply (ChessClockBounded.defender (by decide : b12.turn = .white)).mpr
  refine .inr ⟨⟨by decide,⟨(2,1),(1,2),none⟩,by decide⟩,?_⟩
  intro m hm
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(2,1),(1,2),none⟩]) (by decide) hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨by decide,?_⟩
    have eq : play b12 ⟨(2,1),(1,2),none⟩ = b13 := ChessSafetyGraph.posEq_sound (by decide)
    have clock : nextClock b12 ⟨(2,1),(1,2),none⟩ 0 = 1 := by decide
    rw [eq,clock]; exact t13
theorem t11 : test .white 4 b11 0 = true := by
  apply (ChessClockBounded.attacker (by decide : b11.turn ≠ .white)).mpr
  refine ⟨by decide,⟨(3,6),(3,2),none⟩,by decide,?_⟩
  have eq : play b11 ⟨(3,6),(3,2),none⟩ = b12 := ChessSafetyGraph.posEq_sound (by decide)
  have clock : nextClock b11 ⟨(3,6),(3,2),none⟩ 0 = 0 := by decide
  rw [eq,clock]; exact t12
theorem t8 : test .white 5 b8 2 = true := by
  apply (ChessClockBounded.defender (by decide : b8.turn = .white)).mpr
  refine .inr ⟨⟨by decide,⟨(2,0),(3,1),none⟩,by decide⟩,?_⟩
  intro m hm
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(2,0),(3,1),none⟩,⟨(2,0),(2,1),none⟩]) (by decide) hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · refine ⟨by decide,?_⟩
    have eq : play b8 ⟨(2,0),(3,1),none⟩ = b9 := ChessSafetyGraph.posEq_sound (by decide)
    have clock : nextClock b8 ⟨(2,0),(3,1),none⟩ 2 = 3 := by decide
    rw [eq,clock]; exact t9
  · refine ⟨by decide,?_⟩
    have eq : play b8 ⟨(2,0),(2,1),none⟩ = b11 := ChessSafetyGraph.posEq_sound (by decide)
    have clock : nextClock b8 ⟨(2,0),(2,1),none⟩ 2 = 0 := by decide
    rw [eq,clock]; exact t11
theorem t7 : test .white 6 b7 1 = true := by
  apply (ChessClockBounded.attacker (by decide : b7.turn ≠ .white)).mpr
  refine ⟨by decide,⟨(0,7),(0,0),none⟩,by decide,?_⟩
  have eq : play b7 ⟨(0,7),(0,0),none⟩ = b8 := ChessSafetyGraph.posEq_sound (by decide)
  have clock : nextClock b7 ⟨(0,7),(0,0),none⟩ 1 = 2 := by decide
  rw [eq,clock]; exact t8
theorem t0 : test .white 7 b0 0 = true := by
  apply (ChessClockBounded.defender (by decide : b0.turn = .white)).mpr
  refine .inr ⟨⟨by decide,⟨(1,0),(2,1),none⟩,by decide⟩,?_⟩
  intro m hm
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(1,0),(2,1),none⟩,⟨(1,0),(2,0),none⟩]) (by decide) hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · refine ⟨by decide,?_⟩
    have eq : play b0 ⟨(1,0),(2,1),none⟩ = b1 := ChessSafetyGraph.posEq_sound (by decide)
    have clock : nextClock b0 ⟨(1,0),(2,1),none⟩ 0 = 0 := by decide
    rw [eq,clock]; exact t1
  · refine ⟨by decide,?_⟩
    have eq : play b0 ⟨(1,0),(2,0),none⟩ = b7 := ChessSafetyGraph.posEq_sound (by decide)
    have clock : nextClock b0 ⟨(1,0),(2,0),none⟩ 0 = 1 := by decide
    rw [eq,clock]; exact t7
theorem tree : test .white 7 ChessMasterGrischuk.p62 0 = true := t0
#print axioms tree
end ChessMasterGrischukTree
