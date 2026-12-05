import ChessMasterMaterial
import ChessMasterWeiBoards

namespace ChessMasterWeiF1
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessMasterMaterial ChessBareKing
private def q0 := ChessDefenseAdvance.packed 0xa007c00090000000000000000000000000000000000100000000000000 .white false false false false none
private theorem n0 : Holds q0 := by
  exact bare (by decide)
private def q1 := ChessDefenseAdvance.packed 0xa007c00060000000000000000000000000000000000100000000000090 .black false false false false none
private theorem n1 : Holds q1 := by
  exact pick (m := ⟨(1,0),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n0
private def q2 := ChessDefenseAdvance.packed 0xa007c00090000000000000000001000000000000000000000000000000 .white false false false false none
private theorem n2 : Holds q2 := by
  exact bare (by decide)
private def q3 := ChessDefenseAdvance.packed 0xa007c00060000000000000000001000000000000000000000000000090 .black false false false false none
private theorem n3 : Holds q3 := by
  exact pick (m := ⟨(1,0),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n2
private def q4 := ChessDefenseAdvance.packed 0xa007c00090000000000000000010000000000000000000000000000000 .white false false false false none
private theorem n4 : Holds q4 := by
  exact bare (by decide)
private def q5 := ChessDefenseAdvance.packed 0xa007c00060000000000000000010000000000000000000000000000090 .black false false false false none
private theorem n5 : Holds q5 := by
  exact pick (m := ⟨(1,0),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n4
private def q6 := ChessDefenseAdvance.packed 0xa007c00060000000000000000000000000100000000000000000000090 .white false false false false none
private theorem n6 : Holds q6 := by
  apply cover (sample := ⟨(7,2),(6,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,2),(6,1),none⟩, ⟨(7,2),(6,3),none⟩, ⟨(7,2),(7,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have eq : play q6 ⟨(7,2),(6,1),none⟩ = q1 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n1
  · have eq : play q6 ⟨(7,2),(6,3),none⟩ = q3 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n3
  · have eq : play q6 ⟨(7,2),(7,3),none⟩ = q5 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n5
private def q7 := ChessDefenseAdvance.packed 0xa007c00060000000000000000000000000100000000000000000900000 .black false false false false none
private theorem n7 : Holds q7 := by
  exact pick (m := ⟨(5,0),(1,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n6
private def q8 := ChessDefenseAdvance.packed 0xa007c00090000000000000000000000000100000000000000000000000 .white false false false false none
private theorem n8 : Holds q8 := by
  exact bare (by decide)
private def q9 := ChessDefenseAdvance.packed 0xa007c00060000000000000000000000000100000000000000000000090 .black false false false false none
private theorem n9 : Holds q9 := by
  exact pick (m := ⟨(1,0),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n8
private def q10 := ChessDefenseAdvance.packed 0xa007c00090000000000100000000000000000000000000000000000000 .white false false false false none
private theorem n10 : Holds q10 := by
  exact bare (by decide)
private def q11 := ChessDefenseAdvance.packed 0xa007c00060000000000100000000000000000000000000000000000090 .black false false false false none
private theorem n11 : Holds q11 := by
  exact pick (m := ⟨(1,0),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n10
private def q12 := ChessDefenseAdvance.packed 0xa007c00090000000001000000000000000000000000000000000000000 .white false false false false none
private theorem n12 : Holds q12 := by
  exact bare (by decide)
private def q13 := ChessDefenseAdvance.packed 0xa007c00060000000001000000000000000000000000000000000000090 .black false false false false none
private theorem n13 : Holds q13 := by
  exact pick (m := ⟨(1,0),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n12
private def q14 := ChessDefenseAdvance.packed 0xa007c00060000000000000000010000000000000000000000000000090 .white false false false false none
private theorem n14 : Holds q14 := by
  apply cover (sample := ⟨(7,3),(7,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,3),(7,2),none⟩, ⟨(7,3),(6,3),none⟩, ⟨(7,3),(6,4),none⟩, ⟨(7,3),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q14 ⟨(7,3),(7,2),none⟩ = q9 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n9
  · have eq : play q14 ⟨(7,3),(6,3),none⟩ = q3 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n3
  · have eq : play q14 ⟨(7,3),(6,4),none⟩ = q11 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n11
  · have eq : play q14 ⟨(7,3),(7,4),none⟩ = q13 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n13
private def q15 := ChessDefenseAdvance.packed 0xa007c00060000000000000000010000000000000000000000000900000 .black false false false false none
private theorem n15 : Holds q15 := by
  exact pick (m := ⟨(5,0),(1,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n14
private def q16 := ChessDefenseAdvance.packed 0xa007c00090000000000010000000000000000000000000000000000000 .white false false false false none
private theorem n16 : Holds q16 := by
  exact bare (by decide)
private def q17 := ChessDefenseAdvance.packed 0xa007c00060000000000010000000000000000000000000000000000090 .black false false false false none
private theorem n17 : Holds q17 := by
  exact pick (m := ⟨(1,0),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n16
private def q18 := ChessDefenseAdvance.packed 0xa007c00060000000000100000000000000000000000000000000000090 .white false false false false none
private theorem n18 : Holds q18 := by
  apply cover (sample := ⟨(6,4),(6,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,4),(6,3),none⟩, ⟨(6,4),(7,3),none⟩, ⟨(6,4),(5,4),none⟩, ⟨(6,4),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q18 ⟨(6,4),(6,3),none⟩ = q3 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n3
  · have eq : play q18 ⟨(6,4),(7,3),none⟩ = q5 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n5
  · have eq : play q18 ⟨(6,4),(5,4),none⟩ = q17 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n17
  · have eq : play q18 ⟨(6,4),(7,4),none⟩ = q13 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n13
private def q19 := ChessDefenseAdvance.packed 0xa007c00060000000000100000000000000000000000000000000900000 .black false false false false none
private theorem n19 : Holds q19 := by
  exact pick (m := ⟨(5,0),(1,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n18
private def q20 := ChessDefenseAdvance.packed 0xa007c00060000000001000000000000000000000000000000000000090 .white false false false false none
private theorem n20 : Holds q20 := by
  apply cover (sample := ⟨(7,4),(6,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,4),(6,3),none⟩, ⟨(7,4),(7,3),none⟩, ⟨(7,4),(6,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have eq : play q20 ⟨(7,4),(6,3),none⟩ = q3 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n3
  · have eq : play q20 ⟨(7,4),(7,3),none⟩ = q5 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n5
  · have eq : play q20 ⟨(7,4),(6,4),none⟩ = q11 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n11
private def q21 := ChessDefenseAdvance.packed 0xa007c00060000000001000000000000000000000000000000000900000 .black false false false false none
private theorem n21 : Holds q21 := by
  exact pick (m := ⟨(5,0),(1,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n20
private def q22 := ChessDefenseAdvance.packed 0xa007c00060000000000000000001000000000000000000000000900000 .white false false false false none
private theorem n22 : Holds q22 := by
  apply cover (sample := ⟨(6,3),(7,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,3),(7,2),none⟩, ⟨(6,3),(7,3),none⟩, ⟨(6,3),(6,4),none⟩, ⟨(6,3),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q22 ⟨(6,3),(7,2),none⟩ = q7 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n7
  · have eq : play q22 ⟨(6,3),(7,3),none⟩ = q15 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n15
  · have eq : play q22 ⟨(6,3),(6,4),none⟩ = q19 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n19
  · have eq : play q22 ⟨(6,3),(7,4),none⟩ = q21 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n21
private def q23 := ChessDefenseAdvance.packed 0xa007c00060009000000000000001000000000000000000000000200000 .black false false false false none
private theorem n23 : Holds q23 := by
  exact pick (m := ⟨(5,5),(5,0),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n22
theorem block : Holds (play ChessMasterWei.g216.pos ⟨(3,2),(5,0),none⟩) := by
  have eq : play ChessMasterWei.g216.pos ⟨(3,2),(5,0),none⟩ = q23 := ChessSafetyGraph.posEq_sound (by decide)
  exact eq ▸ n23
#print axioms block
end ChessMasterWeiF1
