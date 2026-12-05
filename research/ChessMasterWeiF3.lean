import ChessMasterMaterial
import ChessMasterWeiBoards

namespace ChessMasterWeiF3
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessMasterMaterial ChessBareKing
private def q0 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000000000000000000000010 .white false false false false none
private theorem n0 : Holds q0 := by
  exact bare (by decide)
private def q1 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000000000000010 .black false false false false none
private theorem n1 : Holds q1 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n0
private def q2 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000000000000000000001000 .white false false false false none
private theorem n2 : Holds q2 := by
  exact bare (by decide)
private def q3 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000000000001000 .black false false false false none
private theorem n3 : Holds q3 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n2
private def q4 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000000000000001000000000 .white false false false false none
private theorem n4 : Holds q4 := by
  exact bare (by decide)
private def q5 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000001000000000 .black false false false false none
private theorem n5 : Holds q5 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n4
private def q6 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000000000000010000000000 .white false false false false none
private theorem n6 : Holds q6 := by
  exact bare (by decide)
private def q7 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000010000000000 .black false false false false none
private theorem n7 : Holds q7 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n6
private def q8 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000000000000100000000000 .white false false false false none
private theorem n8 : Holds q8 := by
  exact bare (by decide)
private def q9 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000100000000000 .black false false false false none
private theorem n9 : Holds q9 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n8
private def q10 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000000000000100 .white false false false false none
private theorem n10 : Holds q10 := by
  apply cover (sample := ⟨(2,0),(1,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(2,0),(1,0),none⟩, ⟨(2,0),(3,0),none⟩, ⟨(2,0),(1,1),none⟩, ⟨(2,0),(2,1),none⟩, ⟨(2,0),(3,1),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · have eq : play q10 ⟨(2,0),(1,0),none⟩ = q1 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n1
  · have eq : play q10 ⟨(2,0),(3,0),none⟩ = q3 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n3
  · have eq : play q10 ⟨(2,0),(1,1),none⟩ = q5 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n5
  · have eq : play q10 ⟨(2,0),(2,1),none⟩ = q7 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n7
  · have eq : play q10 ⟨(2,0),(3,1),none⟩ = q9 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n9
private def q11 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000000000000000100 .black false false false false none
private theorem n11 : Holds q11 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n10
private def q12 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000000000000000000100000 .white false false false false none
private theorem n12 : Holds q12 := by
  exact bare (by decide)
private def q13 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000000000100000 .black false false false false none
private theorem n13 : Holds q13 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n12
private def q14 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000000000001000000000000 .white false false false false none
private theorem n14 : Holds q14 := by
  exact bare (by decide)
private def q15 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000001000000000000 .black false false false false none
private theorem n15 : Holds q15 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n14
private def q16 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000000000010000000000000 .white false false false false none
private theorem n16 : Holds q16 := by
  exact bare (by decide)
private def q17 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000010000000000000 .black false false false false none
private theorem n17 : Holds q17 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n16
private def q18 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000000000010000 .white false false false false none
private theorem n18 : Holds q18 := by
  apply cover (sample := ⟨(4,0),(3,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(4,0),(3,0),none⟩, ⟨(4,0),(5,0),none⟩, ⟨(4,0),(3,1),none⟩, ⟨(4,0),(4,1),none⟩, ⟨(4,0),(5,1),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · have eq : play q18 ⟨(4,0),(3,0),none⟩ = q3 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n3
  · have eq : play q18 ⟨(4,0),(5,0),none⟩ = q13 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n13
  · have eq : play q18 ⟨(4,0),(3,1),none⟩ = q9 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n9
  · have eq : play q18 ⟨(4,0),(4,1),none⟩ = q15 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n15
  · have eq : play q18 ⟨(4,0),(5,1),none⟩ = q17 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n17
private def q19 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000000000000010000 .black false false false false none
private theorem n19 : Holds q19 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n18
private def q20 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000000000000000000000100 .white false false false false none
private theorem n20 : Holds q20 := by
  exact bare (by decide)
private def q21 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000000000000100 .black false false false false none
private theorem n21 : Holds q21 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n20
private def q22 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000000100000000000000000 .white false false false false none
private theorem n22 : Holds q22 := by
  exact bare (by decide)
private def q23 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000100000000000000000 .black false false false false none
private theorem n23 : Holds q23 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n22
private def q24 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000001000000000000000000 .white false false false false none
private theorem n24 : Holds q24 := by
  exact bare (by decide)
private def q25 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000001000000000000000000 .black false false false false none
private theorem n25 : Holds q25 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n24
private def q26 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000010000000000000000000 .white false false false false none
private theorem n26 : Holds q26 := by
  exact bare (by decide)
private def q27 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000010000000000000000000 .black false false false false none
private theorem n27 : Holds q27 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n26
private def q28 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000010000000000 .white false false false false none
private theorem n28 : Holds q28 := by
  apply cover (sample := ⟨(2,1),(1,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(2,1),(1,0),none⟩, ⟨(2,1),(2,0),none⟩, ⟨(2,1),(3,0),none⟩, ⟨(2,1),(1,1),none⟩, ⟨(2,1),(3,1),none⟩, ⟨(2,1),(1,2),none⟩, ⟨(2,1),(2,2),none⟩, ⟨(2,1),(3,2),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q28 ⟨(2,1),(1,0),none⟩ = q1 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n1
  · have eq : play q28 ⟨(2,1),(2,0),none⟩ = q21 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n21
  · have eq : play q28 ⟨(2,1),(3,0),none⟩ = q3 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n3
  · have eq : play q28 ⟨(2,1),(1,1),none⟩ = q5 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n5
  · have eq : play q28 ⟨(2,1),(3,1),none⟩ = q9 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n9
  · have eq : play q28 ⟨(2,1),(1,2),none⟩ = q23 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n23
  · have eq : play q28 ⟨(2,1),(2,2),none⟩ = q25 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n25
  · have eq : play q28 ⟨(2,1),(3,2),none⟩ = q27 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n27
private def q29 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000000010000000000 .black false false false false none
private theorem n29 : Holds q29 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n28
private def q30 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000000000000000000010000 .white false false false false none
private theorem n30 : Holds q30 := by
  exact bare (by decide)
private def q31 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000000000010000 .black false false false false none
private theorem n31 : Holds q31 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n30
private def q32 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000100000000000000000000 .white false false false false none
private theorem n32 : Holds q32 := by
  exact bare (by decide)
private def q33 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000100000000000000000000 .black false false false false none
private theorem n33 : Holds q33 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n32
private def q34 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000100000000000 .white false false false false none
private theorem n34 : Holds q34 := by
  apply cover (sample := ⟨(3,1),(2,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(3,1),(2,0),none⟩, ⟨(3,1),(3,0),none⟩, ⟨(3,1),(4,0),none⟩, ⟨(3,1),(2,1),none⟩, ⟨(3,1),(4,1),none⟩, ⟨(3,1),(2,2),none⟩, ⟨(3,1),(3,2),none⟩, ⟨(3,1),(4,2),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q34 ⟨(3,1),(2,0),none⟩ = q21 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n21
  · have eq : play q34 ⟨(3,1),(3,0),none⟩ = q3 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n3
  · have eq : play q34 ⟨(3,1),(4,0),none⟩ = q31 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n31
  · have eq : play q34 ⟨(3,1),(2,1),none⟩ = q7 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n7
  · have eq : play q34 ⟨(3,1),(4,1),none⟩ = q15 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n15
  · have eq : play q34 ⟨(3,1),(2,2),none⟩ = q25 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n25
  · have eq : play q34 ⟨(3,1),(3,2),none⟩ = q27 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n27
  · have eq : play q34 ⟨(3,1),(4,2),none⟩ = q33 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n33
private def q35 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000000100000000000 .black false false false false none
private theorem n35 : Holds q35 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n34
private def q36 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000001000000000000000000000 .white false false false false none
private theorem n36 : Holds q36 := by
  exact bare (by decide)
private def q37 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000001000000000000000000000 .black false false false false none
private theorem n37 : Holds q37 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n36
private def q38 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000001000000000000 .white false false false false none
private theorem n38 : Holds q38 := by
  apply cover (sample := ⟨(4,1),(3,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(4,1),(3,0),none⟩, ⟨(4,1),(4,0),none⟩, ⟨(4,1),(5,0),none⟩, ⟨(4,1),(3,1),none⟩, ⟨(4,1),(5,1),none⟩, ⟨(4,1),(3,2),none⟩, ⟨(4,1),(4,2),none⟩, ⟨(4,1),(5,2),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q38 ⟨(4,1),(3,0),none⟩ = q3 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n3
  · have eq : play q38 ⟨(4,1),(4,0),none⟩ = q31 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n31
  · have eq : play q38 ⟨(4,1),(5,0),none⟩ = q13 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n13
  · have eq : play q38 ⟨(4,1),(3,1),none⟩ = q9 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n9
  · have eq : play q38 ⟨(4,1),(5,1),none⟩ = q17 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n17
  · have eq : play q38 ⟨(4,1),(3,2),none⟩ = q27 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n27
  · have eq : play q38 ⟨(4,1),(4,2),none⟩ = q33 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n33
  · have eq : play q38 ⟨(4,1),(5,2),none⟩ = q37 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n37
private def q39 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000001000000000000 .black false false false false none
private theorem n39 : Holds q39 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n38
private def q40 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000000000000001000 .white false false false false none
private theorem n40 : Holds q40 := by
  apply cover (sample := ⟨(3,0),(2,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(3,0),(2,0),none⟩, ⟨(3,0),(4,0),none⟩, ⟨(3,0),(2,1),none⟩, ⟨(3,0),(3,1),none⟩, ⟨(3,0),(4,1),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · have eq : play q40 ⟨(3,0),(2,0),none⟩ = q11 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n11
  · have eq : play q40 ⟨(3,0),(4,0),none⟩ = q19 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n19
  · have eq : play q40 ⟨(3,0),(2,1),none⟩ = q29 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n29
  · have eq : play q40 ⟨(3,0),(3,1),none⟩ = q35 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n35
  · have eq : play q40 ⟨(3,0),(4,1),none⟩ = q39 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n39
private def q41 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000000000000000000000001000 .black false false false false none
private theorem n41 : Holds q41 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n40
private def q42 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000000000001000 .white false false false false none
private theorem n42 : Holds q42 := by
  apply cover (sample := ⟨(3,0),(2,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(3,0),(2,0),none⟩, ⟨(3,0),(4,0),none⟩, ⟨(3,0),(2,1),none⟩, ⟨(3,0),(3,1),none⟩, ⟨(3,0),(4,1),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · have eq : play q42 ⟨(3,0),(2,0),none⟩ = q21 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n21
  · have eq : play q42 ⟨(3,0),(4,0),none⟩ = q31 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n31
  · have eq : play q42 ⟨(3,0),(2,1),none⟩ = q7 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n7
  · have eq : play q42 ⟨(3,0),(3,1),none⟩ = q9 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n9
  · have eq : play q42 ⟨(3,0),(4,1),none⟩ = q15 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n15
private def q43 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000000000000001000 .black false false false false none
private theorem n43 : Holds q43 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n42
private def q44 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000000000000000001000000 .white false false false false none
private theorem n44 : Holds q44 := by
  exact bare (by decide)
private def q45 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000000001000000 .black false false false false none
private theorem n45 : Holds q45 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n44
private def q46 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000000000100000000000000 .white false false false false none
private theorem n46 : Holds q46 := by
  exact bare (by decide)
private def q47 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000100000000000000 .black false false false false none
private theorem n47 : Holds q47 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n46
private def q48 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000000000100000 .white false false false false none
private theorem n48 : Holds q48 := by
  apply cover (sample := ⟨(5,0),(4,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(5,0),(4,0),none⟩, ⟨(5,0),(6,0),none⟩, ⟨(5,0),(4,1),none⟩, ⟨(5,0),(5,1),none⟩, ⟨(5,0),(6,1),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · have eq : play q48 ⟨(5,0),(4,0),none⟩ = q31 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n31
  · have eq : play q48 ⟨(5,0),(6,0),none⟩ = q45 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n45
  · have eq : play q48 ⟨(5,0),(4,1),none⟩ = q15 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n15
  · have eq : play q48 ⟨(5,0),(5,1),none⟩ = q17 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n17
  · have eq : play q48 ⟨(5,0),(6,1),none⟩ = q47 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n47
private def q49 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000000000000100000 .black false false false false none
private theorem n49 : Holds q49 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n48
private def q50 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000010000000000000000000000 .white false false false false none
private theorem n50 : Holds q50 := by
  exact bare (by decide)
private def q51 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000010000000000000000000000 .black false false false false none
private theorem n51 : Holds q51 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n50
private def q52 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000010000000000000 .white false false false false none
private theorem n52 : Holds q52 := by
  apply cover (sample := ⟨(5,1),(4,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(5,1),(4,0),none⟩, ⟨(5,1),(5,0),none⟩, ⟨(5,1),(6,0),none⟩, ⟨(5,1),(4,1),none⟩, ⟨(5,1),(6,1),none⟩, ⟨(5,1),(4,2),none⟩, ⟨(5,1),(5,2),none⟩, ⟨(5,1),(6,2),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q52 ⟨(5,1),(4,0),none⟩ = q31 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n31
  · have eq : play q52 ⟨(5,1),(5,0),none⟩ = q13 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n13
  · have eq : play q52 ⟨(5,1),(6,0),none⟩ = q45 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n45
  · have eq : play q52 ⟨(5,1),(4,1),none⟩ = q15 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n15
  · have eq : play q52 ⟨(5,1),(6,1),none⟩ = q47 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n47
  · have eq : play q52 ⟨(5,1),(4,2),none⟩ = q33 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n33
  · have eq : play q52 ⟨(5,1),(5,2),none⟩ = q37 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n37
  · have eq : play q52 ⟨(5,1),(6,2),none⟩ = q51 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n51
private def q53 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000010000000000000 .black false false false false none
private theorem n53 : Holds q53 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n52
private def q54 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000000000000010000 .white false false false false none
private theorem n54 : Holds q54 := by
  apply cover (sample := ⟨(4,0),(3,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(4,0),(3,0),none⟩, ⟨(4,0),(5,0),none⟩, ⟨(4,0),(3,1),none⟩, ⟨(4,0),(4,1),none⟩, ⟨(4,0),(5,1),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · have eq : play q54 ⟨(4,0),(3,0),none⟩ = q43 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n43
  · have eq : play q54 ⟨(4,0),(5,0),none⟩ = q49 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n49
  · have eq : play q54 ⟨(4,0),(3,1),none⟩ = q35 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n35
  · have eq : play q54 ⟨(4,0),(4,1),none⟩ = q39 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n39
  · have eq : play q54 ⟨(4,0),(5,1),none⟩ = q53 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n53
private def q55 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000000000000000000000010000 .black false false false false none
private theorem n55 : Holds q55 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n54
private def q56 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000000000000000010000000 .white false false false false none
private theorem n56 : Holds q56 := by
  exact bare (by decide)
private def q57 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000000010000000 .black false false false false none
private theorem n57 : Holds q57 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n56
private def q58 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000000000001000000000000000 .white false false false false none
private theorem n58 : Holds q58 := by
  exact bare (by decide)
private def q59 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000001000000000000000 .black false false false false none
private theorem n59 : Holds q59 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n58
private def q60 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000000001000000 .white false false false false none
private theorem n60 : Holds q60 := by
  apply cover (sample := ⟨(6,0),(5,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,0),(5,0),none⟩, ⟨(6,0),(7,0),none⟩, ⟨(6,0),(5,1),none⟩, ⟨(6,0),(6,1),none⟩, ⟨(6,0),(7,1),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · have eq : play q60 ⟨(6,0),(5,0),none⟩ = q13 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n13
  · have eq : play q60 ⟨(6,0),(7,0),none⟩ = q57 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n57
  · have eq : play q60 ⟨(6,0),(5,1),none⟩ = q17 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n17
  · have eq : play q60 ⟨(6,0),(6,1),none⟩ = q47 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n47
  · have eq : play q60 ⟨(6,0),(7,1),none⟩ = q59 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n59
private def q61 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000000000001000000 .black false false false false none
private theorem n61 : Holds q61 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n60
private def q62 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000000100000000000000000000000 .white false false false false none
private theorem n62 : Holds q62 := by
  exact bare (by decide)
private def q63 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000100000000000000000000000 .black false false false false none
private theorem n63 : Holds q63 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n62
private def q64 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000100000000000000 .white false false false false none
private theorem n64 : Holds q64 := by
  apply cover (sample := ⟨(6,1),(5,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,1),(5,0),none⟩, ⟨(6,1),(6,0),none⟩, ⟨(6,1),(7,0),none⟩, ⟨(6,1),(5,1),none⟩, ⟨(6,1),(7,1),none⟩, ⟨(6,1),(7,2),none⟩, ⟨(6,1),(5,2),none⟩, ⟨(6,1),(6,2),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q64 ⟨(6,1),(5,0),none⟩ = q13 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n13
  · have eq : play q64 ⟨(6,1),(6,0),none⟩ = q45 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n45
  · have eq : play q64 ⟨(6,1),(7,0),none⟩ = q57 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n57
  · have eq : play q64 ⟨(6,1),(5,1),none⟩ = q17 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n17
  · have eq : play q64 ⟨(6,1),(7,1),none⟩ = q59 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n59
  · have eq : play q64 ⟨(6,1),(7,2),none⟩ = q63 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n63
  · have eq : play q64 ⟨(6,1),(5,2),none⟩ = q37 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n37
  · have eq : play q64 ⟨(6,1),(6,2),none⟩ = q51 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n51
private def q65 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000100000000000000 .black false false false false none
private theorem n65 : Holds q65 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n64
private def q66 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000000000000100000 .white false false false false none
private theorem n66 : Holds q66 := by
  apply cover (sample := ⟨(5,0),(4,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(5,0),(4,0),none⟩, ⟨(5,0),(6,0),none⟩, ⟨(5,0),(4,1),none⟩, ⟨(5,0),(5,1),none⟩, ⟨(5,0),(6,1),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · have eq : play q66 ⟨(5,0),(4,0),none⟩ = q19 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n19
  · have eq : play q66 ⟨(5,0),(6,0),none⟩ = q61 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n61
  · have eq : play q66 ⟨(5,0),(4,1),none⟩ = q39 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n39
  · have eq : play q66 ⟨(5,0),(5,1),none⟩ = q53 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n53
  · have eq : play q66 ⟨(5,0),(6,1),none⟩ = q65 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n65
private def q67 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000000000000000000000100000 .black false false false false none
private theorem n67 : Holds q67 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n66
private def q68 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000010000000000000000000000000 .white false false false false none
private theorem n68 : Holds q68 := by
  exact bare (by decide)
private def q69 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000010000000000000000000000000 .black false false false false none
private theorem n69 : Holds q69 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n68
private def q70 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000000100000000000000000000000000 .white false false false false none
private theorem n70 : Holds q70 := by
  exact bare (by decide)
private def q71 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000100000000000000000000000000 .black false false false false none
private theorem n71 : Holds q71 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n70
private def q72 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000001000000000000000000000000000 .white false false false false none
private theorem n72 : Holds q72 := by
  exact bare (by decide)
private def q73 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000001000000000000000000000000000 .black false false false false none
private theorem n73 : Holds q73 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n72
private def q74 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000001000000000000000000 .white false false false false none
private theorem n74 : Holds q74 := by
  apply cover (sample := ⟨(2,2),(1,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(2,2),(1,1),none⟩, ⟨(2,2),(2,1),none⟩, ⟨(2,2),(3,1),none⟩, ⟨(2,2),(1,2),none⟩, ⟨(2,2),(3,2),none⟩, ⟨(2,2),(1,3),none⟩, ⟨(2,2),(2,3),none⟩, ⟨(2,2),(3,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q74 ⟨(2,2),(1,1),none⟩ = q5 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n5
  · have eq : play q74 ⟨(2,2),(2,1),none⟩ = q7 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n7
  · have eq : play q74 ⟨(2,2),(3,1),none⟩ = q9 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n9
  · have eq : play q74 ⟨(2,2),(1,2),none⟩ = q23 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n23
  · have eq : play q74 ⟨(2,2),(3,2),none⟩ = q27 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n27
  · have eq : play q74 ⟨(2,2),(1,3),none⟩ = q69 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n69
  · have eq : play q74 ⟨(2,2),(2,3),none⟩ = q71 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n71
  · have eq : play q74 ⟨(2,2),(3,3),none⟩ = q73 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n73
private def q75 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000001000000000000000000 .black false false false false none
private theorem n75 : Holds q75 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n74
private def q76 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000010000000000000000000000000000 .white false false false false none
private theorem n76 : Holds q76 := by
  exact bare (by decide)
private def q77 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000010000000000000000000000000000 .black false false false false none
private theorem n77 : Holds q77 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n76
private def q78 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000010000000000000000000 .white false false false false none
private theorem n78 : Holds q78 := by
  apply cover (sample := ⟨(3,2),(2,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(3,2),(2,1),none⟩, ⟨(3,2),(3,1),none⟩, ⟨(3,2),(4,1),none⟩, ⟨(3,2),(2,2),none⟩, ⟨(3,2),(4,2),none⟩, ⟨(3,2),(2,3),none⟩, ⟨(3,2),(3,3),none⟩, ⟨(3,2),(4,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q78 ⟨(3,2),(2,1),none⟩ = q7 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n7
  · have eq : play q78 ⟨(3,2),(3,1),none⟩ = q9 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n9
  · have eq : play q78 ⟨(3,2),(4,1),none⟩ = q15 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n15
  · have eq : play q78 ⟨(3,2),(2,2),none⟩ = q25 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n25
  · have eq : play q78 ⟨(3,2),(4,2),none⟩ = q33 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n33
  · have eq : play q78 ⟨(3,2),(2,3),none⟩ = q71 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n71
  · have eq : play q78 ⟨(3,2),(3,3),none⟩ = q73 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n73
  · have eq : play q78 ⟨(3,2),(4,3),none⟩ = q77 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n77
private def q79 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000010000000000000000000 .black false false false false none
private theorem n79 : Holds q79 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n78
private def q80 := ChessDefenseAdvance.packed 0xa000c00070000000000000000000100000000000000000000000000000 .white false false false false none
private theorem n80 : Holds q80 := by
  exact bare (by decide)
private def q81 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000100000000000000000000000000000 .black false false false false none
private theorem n81 : Holds q81 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n80
private def q82 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000100000000000000000000 .white false false false false none
private theorem n82 : Holds q82 := by
  apply cover (sample := ⟨(4,2),(3,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(4,2),(3,1),none⟩, ⟨(4,2),(4,1),none⟩, ⟨(4,2),(5,1),none⟩, ⟨(4,2),(3,2),none⟩, ⟨(4,2),(5,2),none⟩, ⟨(4,2),(3,3),none⟩, ⟨(4,2),(4,3),none⟩, ⟨(4,2),(5,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q82 ⟨(4,2),(3,1),none⟩ = q9 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n9
  · have eq : play q82 ⟨(4,2),(4,1),none⟩ = q15 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n15
  · have eq : play q82 ⟨(4,2),(5,1),none⟩ = q17 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n17
  · have eq : play q82 ⟨(4,2),(3,2),none⟩ = q27 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n27
  · have eq : play q82 ⟨(4,2),(5,2),none⟩ = q37 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n37
  · have eq : play q82 ⟨(4,2),(3,3),none⟩ = q73 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n73
  · have eq : play q82 ⟨(4,2),(4,3),none⟩ = q77 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n77
  · have eq : play q82 ⟨(4,2),(5,3),none⟩ = q81 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n81
private def q83 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000100000000000000000000 .black false false false false none
private theorem n83 : Holds q83 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n82
private def q84 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000000100000000000 .white false false false false none
private theorem n84 : Holds q84 := by
  apply cover (sample := ⟨(3,1),(2,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(3,1),(2,0),none⟩, ⟨(3,1),(3,0),none⟩, ⟨(3,1),(4,0),none⟩, ⟨(3,1),(2,1),none⟩, ⟨(3,1),(4,1),none⟩, ⟨(3,1),(2,2),none⟩, ⟨(3,1),(3,2),none⟩, ⟨(3,1),(4,2),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q84 ⟨(3,1),(2,0),none⟩ = q11 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n11
  · have eq : play q84 ⟨(3,1),(3,0),none⟩ = q43 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n43
  · have eq : play q84 ⟨(3,1),(4,0),none⟩ = q19 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n19
  · have eq : play q84 ⟨(3,1),(2,1),none⟩ = q29 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n29
  · have eq : play q84 ⟨(3,1),(4,1),none⟩ = q39 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n39
  · have eq : play q84 ⟨(3,1),(2,2),none⟩ = q75 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n75
  · have eq : play q84 ⟨(3,1),(3,2),none⟩ = q79 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n79
  · have eq : play q84 ⟨(3,1),(4,2),none⟩ = q83 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n83
private def q85 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000000000000000100000000000 .black false false false false none
private theorem n85 : Holds q85 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n84
private def q86 := ChessDefenseAdvance.packed 0xa000c00070000000000000000001000000000000000000000000000000 .white false false false false none
private theorem n86 : Holds q86 := by
  exact bare (by decide)
private def q87 := ChessDefenseAdvance.packed 0xa000c00760000000000000000001000000000000000000000000000000 .black false false false false none
private theorem n87 : Holds q87 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n86
private def q88 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000001000000000000000000000 .white false false false false none
private theorem n88 : Holds q88 := by
  apply cover (sample := ⟨(5,2),(4,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(5,2),(4,1),none⟩, ⟨(5,2),(5,1),none⟩, ⟨(5,2),(6,1),none⟩, ⟨(5,2),(4,2),none⟩, ⟨(5,2),(6,2),none⟩, ⟨(5,2),(6,3),none⟩, ⟨(5,2),(4,3),none⟩, ⟨(5,2),(5,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q88 ⟨(5,2),(4,1),none⟩ = q15 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n15
  · have eq : play q88 ⟨(5,2),(5,1),none⟩ = q17 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n17
  · have eq : play q88 ⟨(5,2),(6,1),none⟩ = q47 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n47
  · have eq : play q88 ⟨(5,2),(4,2),none⟩ = q33 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n33
  · have eq : play q88 ⟨(5,2),(6,2),none⟩ = q51 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n51
  · have eq : play q88 ⟨(5,2),(6,3),none⟩ = q87 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n87
  · have eq : play q88 ⟨(5,2),(4,3),none⟩ = q77 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n77
  · have eq : play q88 ⟨(5,2),(5,3),none⟩ = q81 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n81
private def q89 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000001000000000000000000000 .black false false false false none
private theorem n89 : Holds q89 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n88
private def q90 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000010000000000000 .white false false false false none
private theorem n90 : Holds q90 := by
  apply cover (sample := ⟨(5,1),(4,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(5,1),(4,0),none⟩, ⟨(5,1),(5,0),none⟩, ⟨(5,1),(6,0),none⟩, ⟨(5,1),(4,1),none⟩, ⟨(5,1),(6,1),none⟩, ⟨(5,1),(4,2),none⟩, ⟨(5,1),(5,2),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q90 ⟨(5,1),(4,0),none⟩ = q19 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n19
  · have eq : play q90 ⟨(5,1),(5,0),none⟩ = q49 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n49
  · have eq : play q90 ⟨(5,1),(6,0),none⟩ = q61 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n61
  · have eq : play q90 ⟨(5,1),(4,1),none⟩ = q39 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n39
  · have eq : play q90 ⟨(5,1),(6,1),none⟩ = q65 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n65
  · have eq : play q90 ⟨(5,1),(4,2),none⟩ = q83 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n83
  · have eq : play q90 ⟨(5,1),(5,2),none⟩ = q89 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n89
private def q91 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000000000000010000000000000 .black false false false false none
private theorem n91 : Holds q91 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n90
private def q92 := ChessDefenseAdvance.packed 0xa000c00070000000000000001000000000000000000000000000000000 .white false false false false none
private theorem n92 : Holds q92 := by
  exact bare (by decide)
private def q93 := ChessDefenseAdvance.packed 0xa000c00760000000000000001000000000000000000000000000000000 .black false false false false none
private theorem n93 : Holds q93 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n92
private def q94 := ChessDefenseAdvance.packed 0xa000c00070000000000000010000000000000000000000000000000000 .white false false false false none
private theorem n94 : Holds q94 := by
  exact bare (by decide)
private def q95 := ChessDefenseAdvance.packed 0xa000c00760000000000000010000000000000000000000000000000000 .black false false false false none
private theorem n95 : Holds q95 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n94
private def q96 := ChessDefenseAdvance.packed 0xa000c00070000000000000100000000000000000000000000000000000 .white false false false false none
private theorem n96 : Holds q96 := by
  exact bare (by decide)
private def q97 := ChessDefenseAdvance.packed 0xa000c00760000000000000100000000000000000000000000000000000 .black false false false false none
private theorem n97 : Holds q97 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n96
private def q98 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000100000000000000000000000000 .white false false false false none
private theorem n98 : Holds q98 := by
  apply cover (sample := ⟨(2,3),(1,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(2,3),(1,2),none⟩, ⟨(2,3),(2,2),none⟩, ⟨(2,3),(3,2),none⟩, ⟨(2,3),(1,3),none⟩, ⟨(2,3),(3,3),none⟩, ⟨(2,3),(1,4),none⟩, ⟨(2,3),(2,4),none⟩, ⟨(2,3),(3,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q98 ⟨(2,3),(1,2),none⟩ = q23 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n23
  · have eq : play q98 ⟨(2,3),(2,2),none⟩ = q25 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n25
  · have eq : play q98 ⟨(2,3),(3,2),none⟩ = q27 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n27
  · have eq : play q98 ⟨(2,3),(1,3),none⟩ = q69 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n69
  · have eq : play q98 ⟨(2,3),(3,3),none⟩ = q73 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n73
  · have eq : play q98 ⟨(2,3),(1,4),none⟩ = q93 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n93
  · have eq : play q98 ⟨(2,3),(2,4),none⟩ = q95 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n95
  · have eq : play q98 ⟨(2,3),(3,4),none⟩ = q97 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n97
private def q99 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000100000000000000000000000000 .black false false false false none
private theorem n99 : Holds q99 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n98
private def q100 := ChessDefenseAdvance.packed 0xa000c00070000000000001000000000000000000000000000000000000 .white false false false false none
private theorem n100 : Holds q100 := by
  exact bare (by decide)
private def q101 := ChessDefenseAdvance.packed 0xa000c00760000000000001000000000000000000000000000000000000 .black false false false false none
private theorem n101 : Holds q101 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n100
private def q102 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000001000000000000000000000000000 .white false false false false none
private theorem n102 : Holds q102 := by
  apply cover (sample := ⟨(3,3),(2,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(3,3),(2,2),none⟩, ⟨(3,3),(3,2),none⟩, ⟨(3,3),(4,2),none⟩, ⟨(3,3),(2,3),none⟩, ⟨(3,3),(4,3),none⟩, ⟨(3,3),(2,4),none⟩, ⟨(3,3),(3,4),none⟩, ⟨(3,3),(4,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q102 ⟨(3,3),(2,2),none⟩ = q25 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n25
  · have eq : play q102 ⟨(3,3),(3,2),none⟩ = q27 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n27
  · have eq : play q102 ⟨(3,3),(4,2),none⟩ = q33 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n33
  · have eq : play q102 ⟨(3,3),(2,3),none⟩ = q71 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n71
  · have eq : play q102 ⟨(3,3),(4,3),none⟩ = q77 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n77
  · have eq : play q102 ⟨(3,3),(2,4),none⟩ = q95 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n95
  · have eq : play q102 ⟨(3,3),(3,4),none⟩ = q97 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n97
  · have eq : play q102 ⟨(3,3),(4,4),none⟩ = q101 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n101
private def q103 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000001000000000000000000000000000 .black false false false false none
private theorem n103 : Holds q103 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n102
private def q104 := ChessDefenseAdvance.packed 0xa000c00070000000000010000000000000000000000000000000000000 .white false false false false none
private theorem n104 : Holds q104 := by
  exact bare (by decide)
private def q105 := ChessDefenseAdvance.packed 0xa000c00760000000000010000000000000000000000000000000000000 .black false false false false none
private theorem n105 : Holds q105 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n104
private def q106 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000010000000000000000000000000000 .white false false false false none
private theorem n106 : Holds q106 := by
  apply cover (sample := ⟨(4,3),(3,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(4,3),(3,2),none⟩, ⟨(4,3),(4,2),none⟩, ⟨(4,3),(5,2),none⟩, ⟨(4,3),(3,3),none⟩, ⟨(4,3),(5,3),none⟩, ⟨(4,3),(5,4),none⟩, ⟨(4,3),(3,4),none⟩, ⟨(4,3),(4,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q106 ⟨(4,3),(3,2),none⟩ = q27 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n27
  · have eq : play q106 ⟨(4,3),(4,2),none⟩ = q33 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n33
  · have eq : play q106 ⟨(4,3),(5,2),none⟩ = q37 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n37
  · have eq : play q106 ⟨(4,3),(3,3),none⟩ = q73 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n73
  · have eq : play q106 ⟨(4,3),(5,3),none⟩ = q81 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n81
  · have eq : play q106 ⟨(4,3),(5,4),none⟩ = q105 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n105
  · have eq : play q106 ⟨(4,3),(3,4),none⟩ = q97 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n97
  · have eq : play q106 ⟨(4,3),(4,4),none⟩ = q101 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n101
private def q107 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000010000000000000000000000000000 .black false false false false none
private theorem n107 : Holds q107 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n106
private def q108 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000010000000000000000000 .white false false false false none
private theorem n108 : Holds q108 := by
  apply cover (sample := ⟨(3,2),(2,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(3,2),(2,1),none⟩, ⟨(3,2),(3,1),none⟩, ⟨(3,2),(4,1),none⟩, ⟨(3,2),(2,2),none⟩, ⟨(3,2),(4,2),none⟩, ⟨(3,2),(2,3),none⟩, ⟨(3,2),(3,3),none⟩, ⟨(3,2),(4,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q108 ⟨(3,2),(2,1),none⟩ = q29 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n29
  · have eq : play q108 ⟨(3,2),(3,1),none⟩ = q35 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n35
  · have eq : play q108 ⟨(3,2),(4,1),none⟩ = q39 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n39
  · have eq : play q108 ⟨(3,2),(2,2),none⟩ = q75 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n75
  · have eq : play q108 ⟨(3,2),(4,2),none⟩ = q83 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n83
  · have eq : play q108 ⟨(3,2),(2,3),none⟩ = q99 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n99
  · have eq : play q108 ⟨(3,2),(3,3),none⟩ = q103 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n103
  · have eq : play q108 ⟨(3,2),(4,3),none⟩ = q107 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n107
private def q109 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000000010000000000000000000 .black false false false false none
private theorem n109 : Holds q109 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n108
private def q110 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000100000000000000000000 .white false false false false none
private theorem n110 : Holds q110 := by
  apply cover (sample := ⟨(4,2),(3,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(4,2),(3,1),none⟩, ⟨(4,2),(4,1),none⟩, ⟨(4,2),(5,1),none⟩, ⟨(4,2),(3,2),none⟩, ⟨(4,2),(5,2),none⟩, ⟨(4,2),(3,3),none⟩, ⟨(4,2),(4,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q110 ⟨(4,2),(3,1),none⟩ = q35 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n35
  · have eq : play q110 ⟨(4,2),(4,1),none⟩ = q39 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n39
  · have eq : play q110 ⟨(4,2),(5,1),none⟩ = q53 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n53
  · have eq : play q110 ⟨(4,2),(3,2),none⟩ = q79 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n79
  · have eq : play q110 ⟨(4,2),(5,2),none⟩ = q89 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n89
  · have eq : play q110 ⟨(4,2),(3,3),none⟩ = q103 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n103
  · have eq : play q110 ⟨(4,2),(4,3),none⟩ = q107 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n107
private def q111 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000000100000000000000000000 .black false false false false none
private theorem n111 : Holds q111 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n110
private def q112 := ChessDefenseAdvance.packed 0xa000c00070000000000000000010000000000000000000000000000000 .white false false false false none
private theorem n112 : Holds q112 := by
  exact bare (by decide)
private def q113 := ChessDefenseAdvance.packed 0xa000c00760000000000000000010000000000000000000000000000000 .black false false false false none
private theorem n113 : Holds q113 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n112
private def q114 := ChessDefenseAdvance.packed 0xa000c00070000000001000000000000000000000000000000000000000 .white false false false false none
private theorem n114 : Holds q114 := by
  exact bare (by decide)
private def q115 := ChessDefenseAdvance.packed 0xa000c00760000000001000000000000000000000000000000000000000 .black false false false false none
private theorem n115 : Holds q115 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n114
private def q116 := ChessDefenseAdvance.packed 0xa000c00070000000000100000000000000000000000000000000000000 .white false false false false none
private theorem n116 : Holds q116 := by
  exact bare (by decide)
private def q117 := ChessDefenseAdvance.packed 0xa000c00760000000000100000000000000000000000000000000000000 .black false false false false none
private theorem n117 : Holds q117 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n116
private def q118 := ChessDefenseAdvance.packed 0xa000c00760000000000000000001000000000000000000000000000000 .white false false false false none
private theorem n118 : Holds q118 := by
  apply cover (sample := ⟨(6,3),(7,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,3),(7,2),none⟩, ⟨(6,3),(7,3),none⟩, ⟨(6,3),(7,4),none⟩, ⟨(6,3),(5,2),none⟩, ⟨(6,3),(6,2),none⟩, ⟨(6,3),(6,4),none⟩, ⟨(6,3),(5,3),none⟩, ⟨(6,3),(5,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q118 ⟨(6,3),(7,2),none⟩ = q63 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n63
  · have eq : play q118 ⟨(6,3),(7,3),none⟩ = q113 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n113
  · have eq : play q118 ⟨(6,3),(7,4),none⟩ = q115 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n115
  · have eq : play q118 ⟨(6,3),(5,2),none⟩ = q37 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n37
  · have eq : play q118 ⟨(6,3),(6,2),none⟩ = q51 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n51
  · have eq : play q118 ⟨(6,3),(6,4),none⟩ = q117 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n117
  · have eq : play q118 ⟨(6,3),(5,3),none⟩ = q81 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n81
  · have eq : play q118 ⟨(6,3),(5,4),none⟩ = q105 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n105
private def q119 := ChessDefenseAdvance.packed 0xa000c07060000000000000000001000000000000000000000000000000 .black false false false false none
private theorem n119 : Holds q119 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n118
private def q120 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000001000000000000000000000 .white false false false false none
private theorem n120 : Holds q120 := by
  apply cover (sample := ⟨(5,2),(4,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(5,2),(4,1),none⟩, ⟨(5,2),(5,1),none⟩, ⟨(5,2),(6,1),none⟩, ⟨(5,2),(4,2),none⟩, ⟨(5,2),(4,3),none⟩, ⟨(5,2),(6,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q120 ⟨(5,2),(4,1),none⟩ = q39 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n39
  · have eq : play q120 ⟨(5,2),(5,1),none⟩ = q53 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n53
  · have eq : play q120 ⟨(5,2),(6,1),none⟩ = q65 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n65
  · have eq : play q120 ⟨(5,2),(4,2),none⟩ = q83 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n83
  · have eq : play q120 ⟨(5,2),(4,3),none⟩ = q107 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n107
  · have eq : play q120 ⟨(5,2),(6,3),none⟩ = q119 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n119
private def q121 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000001000000000000000000000 .black false false false false none
private theorem n121 : Holds q121 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n120
private def q122 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000000000000001000000000000 .white false false false false none
private theorem n122 : Holds q122 := by
  apply cover (sample := ⟨(4,1),(3,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(4,1),(3,0),none⟩, ⟨(4,1),(4,0),none⟩, ⟨(4,1),(5,0),none⟩, ⟨(4,1),(3,1),none⟩, ⟨(4,1),(5,1),none⟩, ⟨(4,1),(3,2),none⟩, ⟨(4,1),(4,2),none⟩, ⟨(4,1),(5,2),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q122 ⟨(4,1),(3,0),none⟩ = q41 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n41
  · have eq : play q122 ⟨(4,1),(4,0),none⟩ = q55 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n55
  · have eq : play q122 ⟨(4,1),(5,0),none⟩ = q67 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n67
  · have eq : play q122 ⟨(4,1),(3,1),none⟩ = q85 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n85
  · have eq : play q122 ⟨(4,1),(5,1),none⟩ = q91 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n91
  · have eq : play q122 ⟨(4,1),(3,2),none⟩ = q109 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n109
  · have eq : play q122 ⟨(4,1),(4,2),none⟩ = q111 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n111
  · have eq : play q122 ⟨(4,1),(5,2),none⟩ = q121 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n121
private def q123 := ChessDefenseAdvance.packed 0xa000c00060007000000000000000000000000000000001000000000000 .black false false false false none
private theorem n123 : Holds q123 := by
  exact pick (m := ⟨(5,5),(4,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n122
private def q124 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000000000000000000010000000 .white false false false false none
private theorem n124 : Holds q124 := by
  apply cover (sample := ⟨(7,0),(6,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,0),(6,0),none⟩, ⟨(7,0),(6,1),none⟩, ⟨(7,0),(7,1),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have eq : play q124 ⟨(7,0),(6,0),none⟩ = q45 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n45
  · have eq : play q124 ⟨(7,0),(6,1),none⟩ = q47 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n47
  · have eq : play q124 ⟨(7,0),(7,1),none⟩ = q59 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n59
private def q125 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000000000010000000 .black false false false false none
private theorem n125 : Holds q125 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n124
private def q126 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000000000001000000 .white false false false false none
private theorem n126 : Holds q126 := by
  apply cover (sample := ⟨(6,0),(5,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,0),(5,0),none⟩, ⟨(6,0),(7,0),none⟩, ⟨(6,0),(5,1),none⟩, ⟨(6,0),(6,1),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q126 ⟨(6,0),(5,0),none⟩ = q49 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n49
  · have eq : play q126 ⟨(6,0),(7,0),none⟩ = q125 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n125
  · have eq : play q126 ⟨(6,0),(5,1),none⟩ = q53 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n53
  · have eq : play q126 ⟨(6,0),(6,1),none⟩ = q65 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n65
private def q127 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000000000000000000001000000 .black false false false false none
private theorem n127 : Holds q127 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n126
private def q128 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000001000000000000 .white false false false false none
private theorem n128 : Holds q128 := by
  apply cover (sample := ⟨(4,1),(3,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(4,1),(3,0),none⟩, ⟨(4,1),(4,0),none⟩, ⟨(4,1),(5,0),none⟩, ⟨(4,1),(3,1),none⟩, ⟨(4,1),(5,1),none⟩, ⟨(4,1),(3,2),none⟩, ⟨(4,1),(4,2),none⟩, ⟨(4,1),(5,2),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q128 ⟨(4,1),(3,0),none⟩ = q43 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n43
  · have eq : play q128 ⟨(4,1),(4,0),none⟩ = q19 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n19
  · have eq : play q128 ⟨(4,1),(5,0),none⟩ = q49 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n49
  · have eq : play q128 ⟨(4,1),(3,1),none⟩ = q35 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n35
  · have eq : play q128 ⟨(4,1),(5,1),none⟩ = q53 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n53
  · have eq : play q128 ⟨(4,1),(3,2),none⟩ = q79 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n79
  · have eq : play q128 ⟨(4,1),(4,2),none⟩ = q83 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n83
  · have eq : play q128 ⟨(4,1),(5,2),none⟩ = q89 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n89
private def q129 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000000000000001000000000000 .black false false false false none
private theorem n129 : Holds q129 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n128
private def q130 := ChessDefenseAdvance.packed 0xa000c00760000000000000000000000000100000000000000000000000 .white false false false false none
private theorem n130 : Holds q130 := by
  apply cover (sample := ⟨(7,2),(6,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,2),(6,1),none⟩, ⟨(7,2),(7,1),none⟩, ⟨(7,2),(7,3),none⟩, ⟨(7,2),(6,2),none⟩, ⟨(7,2),(6,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · have eq : play q130 ⟨(7,2),(6,1),none⟩ = q47 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n47
  · have eq : play q130 ⟨(7,2),(7,1),none⟩ = q59 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n59
  · have eq : play q130 ⟨(7,2),(7,3),none⟩ = q113 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n113
  · have eq : play q130 ⟨(7,2),(6,2),none⟩ = q51 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n51
  · have eq : play q130 ⟨(7,2),(6,3),none⟩ = q87 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n87
private def q131 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000100000000000000000000000 .black false false false false none
private theorem n131 : Holds q131 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n130
private def q132 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000100000000000000 .white false false false false none
private theorem n132 : Holds q132 := by
  apply cover (sample := ⟨(6,1),(5,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,1),(5,0),none⟩, ⟨(6,1),(6,0),none⟩, ⟨(6,1),(7,0),none⟩, ⟨(6,1),(5,1),none⟩, ⟨(6,1),(5,2),none⟩, ⟨(6,1),(7,2),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q132 ⟨(6,1),(5,0),none⟩ = q49 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n49
  · have eq : play q132 ⟨(6,1),(6,0),none⟩ = q61 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n61
  · have eq : play q132 ⟨(6,1),(7,0),none⟩ = q125 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n125
  · have eq : play q132 ⟨(6,1),(5,1),none⟩ = q53 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n53
  · have eq : play q132 ⟨(6,1),(5,2),none⟩ = q89 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n89
  · have eq : play q132 ⟨(6,1),(7,2),none⟩ = q131 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n131
private def q133 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000000000000100000000000000 .black false false false false none
private theorem n133 : Holds q133 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n132
private def q134 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000000000000010000000000000 .white false false false false none
private theorem n134 : Holds q134 := by
  apply cover (sample := ⟨(5,1),(4,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(5,1),(4,0),none⟩, ⟨(5,1),(5,0),none⟩, ⟨(5,1),(6,0),none⟩, ⟨(5,1),(4,1),none⟩, ⟨(5,1),(6,1),none⟩, ⟨(5,1),(4,2),none⟩, ⟨(5,1),(5,2),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q134 ⟨(5,1),(4,0),none⟩ = q55 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n55
  · have eq : play q134 ⟨(5,1),(5,0),none⟩ = q67 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n67
  · have eq : play q134 ⟨(5,1),(6,0),none⟩ = q127 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n127
  · have eq : play q134 ⟨(5,1),(4,1),none⟩ = q129 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n129
  · have eq : play q134 ⟨(5,1),(6,1),none⟩ = q133 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n133
  · have eq : play q134 ⟨(5,1),(4,2),none⟩ = q111 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n111
  · have eq : play q134 ⟨(5,1),(5,2),none⟩ = q121 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n121
private def q135 := ChessDefenseAdvance.packed 0xa000c00060007000000000000000000000000000000010000000000000 .black false false false false none
private theorem n135 : Holds q135 := by
  exact pick (m := ⟨(5,5),(4,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n134
private def q136 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000000000000000000010000000 .white false false false false none
private theorem n136 : Holds q136 := by
  apply cover (sample := ⟨(7,0),(6,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,0),(6,0),none⟩, ⟨(7,0),(6,1),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · have eq : play q136 ⟨(7,0),(6,0),none⟩ = q61 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n61
  · have eq : play q136 ⟨(7,0),(6,1),none⟩ = q65 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n65
private def q137 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000000000000000000010000000 .black false false false false none
private theorem n137 : Holds q137 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n136
private def q138 := ChessDefenseAdvance.packed 0xa000c00760000000000000000010000000000000000000000000000000 .white false false false false none
private theorem n138 : Holds q138 := by
  apply cover (sample := ⟨(7,3),(7,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,3),(7,2),none⟩, ⟨(7,3),(7,4),none⟩, ⟨(7,3),(6,2),none⟩, ⟨(7,3),(6,3),none⟩, ⟨(7,3),(6,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · have eq : play q138 ⟨(7,3),(7,2),none⟩ = q63 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n63
  · have eq : play q138 ⟨(7,3),(7,4),none⟩ = q115 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n115
  · have eq : play q138 ⟨(7,3),(6,2),none⟩ = q51 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n51
  · have eq : play q138 ⟨(7,3),(6,3),none⟩ = q87 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n87
  · have eq : play q138 ⟨(7,3),(6,4),none⟩ = q117 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n117
private def q139 := ChessDefenseAdvance.packed 0xa000c07060000000000000000010000000000000000000000000000000 .black false false false false none
private theorem n139 : Holds q139 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n138
private def q140 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000000000100000000000000000000000 .white false false false false none
private theorem n140 : Holds q140 := by
  apply cover (sample := ⟨(7,2),(6,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,2),(6,1),none⟩, ⟨(7,2),(7,3),none⟩, ⟨(7,2),(6,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have eq : play q140 ⟨(7,2),(6,1),none⟩ = q65 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n65
  · have eq : play q140 ⟨(7,2),(7,3),none⟩ = q139 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n139
  · have eq : play q140 ⟨(7,2),(6,3),none⟩ = q119 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n119
private def q141 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000100000000000000000000000 .black false false false false none
private theorem n141 : Holds q141 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n140
private def q142 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000000000000100000000000000 .white false false false false none
private theorem n142 : Holds q142 := by
  apply cover (sample := ⟨(6,1),(5,0),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,1),(5,0),none⟩, ⟨(6,1),(6,0),none⟩, ⟨(6,1),(7,0),none⟩, ⟨(6,1),(5,1),none⟩, ⟨(6,1),(5,2),none⟩, ⟨(6,1),(7,2),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q142 ⟨(6,1),(5,0),none⟩ = q67 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n67
  · have eq : play q142 ⟨(6,1),(6,0),none⟩ = q127 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n127
  · have eq : play q142 ⟨(6,1),(7,0),none⟩ = q137 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n137
  · have eq : play q142 ⟨(6,1),(5,1),none⟩ = q91 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n91
  · have eq : play q142 ⟨(6,1),(5,2),none⟩ = q121 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n121
  · have eq : play q142 ⟨(6,1),(7,2),none⟩ = q141 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n141
private def q143 := ChessDefenseAdvance.packed 0xa000c00060007000000000000000000000000000000100000000000000 .black false false false false none
private theorem n143 : Holds q143 := by
  exact pick (m := ⟨(5,5),(4,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n142
private def q144 := ChessDefenseAdvance.packed 0xa000c00760000000000000010000000000000000000000000000000000 .white false false false false none
private theorem n144 : Holds q144 := by
  apply cover (sample := ⟨(2,4),(1,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(2,4),(1,3),none⟩, ⟨(2,4),(2,3),none⟩, ⟨(2,4),(3,3),none⟩, ⟨(2,4),(1,4),none⟩, ⟨(2,4),(3,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · have eq : play q144 ⟨(2,4),(1,3),none⟩ = q69 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n69
  · have eq : play q144 ⟨(2,4),(2,3),none⟩ = q71 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n71
  · have eq : play q144 ⟨(2,4),(3,3),none⟩ = q73 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n73
  · have eq : play q144 ⟨(2,4),(1,4),none⟩ = q93 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n93
  · have eq : play q144 ⟨(2,4),(3,4),none⟩ = q97 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n97
private def q145 := ChessDefenseAdvance.packed 0xa000c07060000000000000010000000000000000000000000000000000 .black false false false false none
private theorem n145 : Holds q145 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n144
private def q146 := ChessDefenseAdvance.packed 0xa000c00760000000000000100000000000000000000000000000000000 .white false false false false none
private theorem n146 : Holds q146 := by
  apply cover (sample := ⟨(3,4),(2,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(3,4),(2,3),none⟩, ⟨(3,4),(3,3),none⟩, ⟨(3,4),(4,3),none⟩, ⟨(3,4),(2,4),none⟩, ⟨(3,4),(4,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · have eq : play q146 ⟨(3,4),(2,3),none⟩ = q71 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n71
  · have eq : play q146 ⟨(3,4),(3,3),none⟩ = q73 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n73
  · have eq : play q146 ⟨(3,4),(4,3),none⟩ = q77 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n77
  · have eq : play q146 ⟨(3,4),(2,4),none⟩ = q95 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n95
  · have eq : play q146 ⟨(3,4),(4,4),none⟩ = q101 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n101
private def q147 := ChessDefenseAdvance.packed 0xa000c07060000000000000100000000000000000000000000000000000 .black false false false false none
private theorem n147 : Holds q147 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n146
private def q148 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000001000000000000000000000000000 .white false false false false none
private theorem n148 : Holds q148 := by
  apply cover (sample := ⟨(3,3),(2,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(3,3),(2,2),none⟩, ⟨(3,3),(3,2),none⟩, ⟨(3,3),(4,2),none⟩, ⟨(3,3),(2,3),none⟩, ⟨(3,3),(4,3),none⟩, ⟨(3,3),(2,4),none⟩, ⟨(3,3),(3,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q148 ⟨(3,3),(2,2),none⟩ = q75 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n75
  · have eq : play q148 ⟨(3,3),(3,2),none⟩ = q79 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n79
  · have eq : play q148 ⟨(3,3),(4,2),none⟩ = q83 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n83
  · have eq : play q148 ⟨(3,3),(2,3),none⟩ = q99 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n99
  · have eq : play q148 ⟨(3,3),(4,3),none⟩ = q107 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n107
  · have eq : play q148 ⟨(3,3),(2,4),none⟩ = q145 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n145
  · have eq : play q148 ⟨(3,3),(3,4),none⟩ = q147 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n147
private def q149 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000001000000000000000000000000000 .black false false false false none
private theorem n149 : Holds q149 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n148
private def q150 := ChessDefenseAdvance.packed 0xa000c00070001000000000000000000000000000000000000000000000 .white false false false false none
private theorem n150 : Holds q150 := by
  exact bare (by decide)
private def q151 := ChessDefenseAdvance.packed 0xa000c00760001000000000000000000000000000000000000000000000 .black false false false false none
private theorem n151 : Holds q151 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n150
private def q152 := ChessDefenseAdvance.packed 0xa000c00760000000000010000000000000000000000000000000000000 .white false false false false none
private theorem n152 : Holds q152 := by
  apply cover (sample := ⟨(5,4),(6,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(5,4),(6,3),none⟩, ⟨(5,4),(6,4),none⟩, ⟨(5,4),(4,3),none⟩, ⟨(5,4),(5,3),none⟩, ⟨(5,4),(5,5),none⟩, ⟨(5,4),(4,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q152 ⟨(5,4),(6,3),none⟩ = q87 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n87
  · have eq : play q152 ⟨(5,4),(6,4),none⟩ = q117 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n117
  · have eq : play q152 ⟨(5,4),(4,3),none⟩ = q77 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n77
  · have eq : play q152 ⟨(5,4),(5,3),none⟩ = q81 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n81
  · have eq : play q152 ⟨(5,4),(5,5),none⟩ = q151 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n151
  · have eq : play q152 ⟨(5,4),(4,4),none⟩ = q101 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n101
private def q153 := ChessDefenseAdvance.packed 0xa000c07060000000000010000000000000000000000000000000000000 .black false false false false none
private theorem n153 : Holds q153 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n152
private def q154 := ChessDefenseAdvance.packed 0xa000c07060000000000000000000010000000000000000000000000000 .white false false false false none
private theorem n154 : Holds q154 := by
  apply cover (sample := ⟨(4,3),(3,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(4,3),(3,2),none⟩, ⟨(4,3),(4,2),none⟩, ⟨(4,3),(5,2),none⟩, ⟨(4,3),(3,3),none⟩, ⟨(4,3),(3,4),none⟩, ⟨(4,3),(5,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q154 ⟨(4,3),(3,2),none⟩ = q79 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n79
  · have eq : play q154 ⟨(4,3),(4,2),none⟩ = q83 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n83
  · have eq : play q154 ⟨(4,3),(5,2),none⟩ = q89 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n89
  · have eq : play q154 ⟨(4,3),(3,3),none⟩ = q103 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n103
  · have eq : play q154 ⟨(4,3),(3,4),none⟩ = q147 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n147
  · have eq : play q154 ⟨(4,3),(5,4),none⟩ = q153 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n153
private def q155 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000010000000000000000000000000000 .black false false false false none
private theorem n155 : Holds q155 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n154
private def q156 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000000000000100000000000000000000 .white false false false false none
private theorem n156 : Holds q156 := by
  apply cover (sample := ⟨(4,2),(3,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(4,2),(3,1),none⟩, ⟨(4,2),(4,1),none⟩, ⟨(4,2),(5,1),none⟩, ⟨(4,2),(3,2),none⟩, ⟨(4,2),(5,2),none⟩, ⟨(4,2),(3,3),none⟩, ⟨(4,2),(4,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q156 ⟨(4,2),(3,1),none⟩ = q85 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n85
  · have eq : play q156 ⟨(4,2),(4,1),none⟩ = q129 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n129
  · have eq : play q156 ⟨(4,2),(5,1),none⟩ = q91 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n91
  · have eq : play q156 ⟨(4,2),(3,2),none⟩ = q109 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n109
  · have eq : play q156 ⟨(4,2),(5,2),none⟩ = q121 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n121
  · have eq : play q156 ⟨(4,2),(3,3),none⟩ = q149 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n149
  · have eq : play q156 ⟨(4,2),(4,3),none⟩ = q155 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n155
private def q157 := ChessDefenseAdvance.packed 0xa000c00060007000000000000000000000000100000000000000000000 .black false false false false none
private theorem n157 : Holds q157 := by
  exact pick (m := ⟨(5,5),(4,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n156
private def q158 := ChessDefenseAdvance.packed 0xa000c07060000000000000100000000000000000000000000000000000 .white false false false false none
private theorem n158 : Holds q158 := by
  apply cover (sample := ⟨(3,4),(2,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(3,4),(2,3),none⟩, ⟨(3,4),(3,3),none⟩, ⟨(3,4),(4,3),none⟩, ⟨(3,4),(2,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q158 ⟨(3,4),(2,3),none⟩ = q99 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n99
  · have eq : play q158 ⟨(3,4),(3,3),none⟩ = q103 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n103
  · have eq : play q158 ⟨(3,4),(4,3),none⟩ = q107 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n107
  · have eq : play q158 ⟨(3,4),(2,4),none⟩ = q145 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n145
private def q159 := ChessDefenseAdvance.packed 0xa000c70060000000000000100000000000000000000000000000000000 .black false false false false none
private theorem n159 : Holds q159 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n158
private def q160 := ChessDefenseAdvance.packed 0xa000c00070100000000000000000000000000000000000000000000000 .white false false false false none
private theorem n160 : Holds q160 := by
  exact bare (by decide)
private def q161 := ChessDefenseAdvance.packed 0xa000c00760100000000000000000000000000000000000000000000000 .black false false false false none
private theorem n161 : Holds q161 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n160
private def q162 := ChessDefenseAdvance.packed 0xa000c00760000000000100000000000000000000000000000000000000 .white false false false false none
private theorem n162 : Holds q162 := by
  apply cover (sample := ⟨(6,4),(7,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,4),(7,3),none⟩, ⟨(6,4),(7,4),none⟩, ⟨(6,4),(7,5),none⟩, ⟨(6,4),(6,3),none⟩, ⟨(6,4),(5,3),none⟩, ⟨(6,4),(5,4),none⟩, ⟨(6,4),(5,5),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q162 ⟨(6,4),(7,3),none⟩ = q113 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n113
  · have eq : play q162 ⟨(6,4),(7,4),none⟩ = q115 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n115
  · have eq : play q162 ⟨(6,4),(7,5),none⟩ = q161 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n161
  · have eq : play q162 ⟨(6,4),(6,3),none⟩ = q87 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n87
  · have eq : play q162 ⟨(6,4),(5,3),none⟩ = q81 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n81
  · have eq : play q162 ⟨(6,4),(5,4),none⟩ = q105 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n105
  · have eq : play q162 ⟨(6,4),(5,5),none⟩ = q151 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n151
private def q163 := ChessDefenseAdvance.packed 0xa000c07060000000000100000000000000000000000000000000000000 .black false false false false none
private theorem n163 : Holds q163 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n162
private def q164 := ChessDefenseAdvance.packed 0xa000100070000000000000000000000000000000000000000000000000 .white false false false false none
private theorem n164 : Holds q164 := by
  exact bare (by decide)
private def q165 := ChessDefenseAdvance.packed 0xa000100760000000000000000000000000000000000000000000000000 .black false false false false none
private theorem n165 : Holds q165 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n164
private def q166 := ChessDefenseAdvance.packed 0xa001c00070000000000000000000000000000000000000000000000000 .white false false false false none
private theorem n166 : Holds q166 := by
  exact bare (by decide)
private def q167 := ChessDefenseAdvance.packed 0xa001c00760000000000000000000000000000000000000000000000000 .black false false false false none
private theorem n167 : Holds q167 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n166
private def q168 := ChessDefenseAdvance.packed 0xa000c10070000000000000000000000000000000000000000000000000 .white false false false false none
private theorem n168 : Holds q168 := by
  exact bare (by decide)
private def q169 := ChessDefenseAdvance.packed 0xa000c10760000000000000000000000000000000000000000000000000 .black false false false false none
private theorem n169 : Holds q169 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n168
private def q170 := ChessDefenseAdvance.packed 0xa000c00760001000000000000000000000000000000000000000000000 .white false false false false none
private theorem n170 : Holds q170 := by
  apply cover (sample := ⟨(5,5),(5,6),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(5,5),(5,6),none⟩, ⟨(5,5),(6,4),none⟩, ⟨(5,5),(6,6),none⟩, ⟨(5,5),(5,4),none⟩, ⟨(5,5),(4,4),none⟩, ⟨(5,5),(4,6),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q170 ⟨(5,5),(5,6),none⟩ = q165 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n165
  · have eq : play q170 ⟨(5,5),(6,4),none⟩ = q117 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n117
  · have eq : play q170 ⟨(5,5),(6,6),none⟩ = q167 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n167
  · have eq : play q170 ⟨(5,5),(5,4),none⟩ = q105 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n105
  · have eq : play q170 ⟨(5,5),(4,4),none⟩ = q101 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n101
  · have eq : play q170 ⟨(5,5),(4,6),none⟩ = q169 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n169
private def q171 := ChessDefenseAdvance.packed 0xa000c07060001000000000000000000000000000000000000000000000 .black false false false false none
private theorem n171 : Holds q171 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n170
private def q172 := ChessDefenseAdvance.packed 0xa000c07060000000000010000000000000000000000000000000000000 .white false false false false none
private theorem n172 : Holds q172 := by
  apply cover (sample := ⟨(5,4),(4,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(5,4),(4,3),none⟩, ⟨(5,4),(6,3),none⟩, ⟨(5,4),(6,4),none⟩, ⟨(5,4),(5,5),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q172 ⟨(5,4),(4,3),none⟩ = q107 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n107
  · have eq : play q172 ⟨(5,4),(6,3),none⟩ = q119 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n119
  · have eq : play q172 ⟨(5,4),(6,4),none⟩ = q163 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n163
  · have eq : play q172 ⟨(5,4),(5,5),none⟩ = q171 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n171
private def q173 := ChessDefenseAdvance.packed 0xa000c70060000000000010000000000000000000000000000000000000 .black false false false false none
private theorem n173 : Holds q173 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n172
private def q174 := ChessDefenseAdvance.packed 0xa000c70060000000000000000000010000000000000000000000000000 .white false false false false none
private theorem n174 : Holds q174 := by
  apply cover (sample := ⟨(4,3),(3,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(4,3),(3,2),none⟩, ⟨(4,3),(4,2),none⟩, ⟨(4,3),(5,2),none⟩, ⟨(4,3),(3,3),none⟩, ⟨(4,3),(3,4),none⟩, ⟨(4,3),(5,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q174 ⟨(4,3),(3,2),none⟩ = q109 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n109
  · have eq : play q174 ⟨(4,3),(4,2),none⟩ = q111 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n111
  · have eq : play q174 ⟨(4,3),(5,2),none⟩ = q121 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n121
  · have eq : play q174 ⟨(4,3),(3,3),none⟩ = q149 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n149
  · have eq : play q174 ⟨(4,3),(3,4),none⟩ = q159 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n159
  · have eq : play q174 ⟨(4,3),(5,4),none⟩ = q173 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n173
private def q175 := ChessDefenseAdvance.packed 0xa000c00060007000000000000000010000000000000000000000000000 .black false false false false none
private theorem n175 : Holds q175 := by
  exact pick (m := ⟨(5,5),(4,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n174
private def q176 := ChessDefenseAdvance.packed 0xa000c00760000000001000000000000000000000000000000000000000 .white false false false false none
private theorem n176 : Holds q176 := by
  apply cover (sample := ⟨(7,4),(7,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,4),(7,3),none⟩, ⟨(7,4),(7,5),none⟩, ⟨(7,4),(6,3),none⟩, ⟨(7,4),(6,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q176 ⟨(7,4),(7,3),none⟩ = q113 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n113
  · have eq : play q176 ⟨(7,4),(7,5),none⟩ = q161 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n161
  · have eq : play q176 ⟨(7,4),(6,3),none⟩ = q87 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n87
  · have eq : play q176 ⟨(7,4),(6,4),none⟩ = q117 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n117
private def q177 := ChessDefenseAdvance.packed 0xa000c07060000000001000000000000000000000000000000000000000 .black false false false false none
private theorem n177 : Holds q177 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n176
private def q178 := ChessDefenseAdvance.packed 0xa000c07060000000000000000010000000000000000000000000000000 .white false false false false none
private theorem n178 : Holds q178 := by
  apply cover (sample := ⟨(7,3),(7,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,3),(7,2),none⟩, ⟨(7,3),(7,4),none⟩, ⟨(7,3),(6,3),none⟩, ⟨(7,3),(6,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q178 ⟨(7,3),(7,2),none⟩ = q131 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n131
  · have eq : play q178 ⟨(7,3),(7,4),none⟩ = q177 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n177
  · have eq : play q178 ⟨(7,3),(6,3),none⟩ = q119 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n119
  · have eq : play q178 ⟨(7,3),(6,4),none⟩ = q163 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n163
private def q179 := ChessDefenseAdvance.packed 0xa000c70060000000000000000010000000000000000000000000000000 .black false false false false none
private theorem n179 : Holds q179 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n178
private def q180 := ChessDefenseAdvance.packed 0xa010c00070000000000000000000000000000000000000000000000000 .white false false false false none
private theorem n180 : Holds q180 := by
  exact bare (by decide)
private def q181 := ChessDefenseAdvance.packed 0xa010c00760000000000000000000000000000000000000000000000000 .black false false false false none
private theorem n181 : Holds q181 := by
  exact pick (m := ⟨(2,6),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n180
private def q182 := ChessDefenseAdvance.packed 0xa000c00760100000000000000000000000000000000000000000000000 .white false false false false none
private theorem n182 : Holds q182 := by
  apply cover (sample := ⟨(7,5),(7,4),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,5),(7,4),none⟩, ⟨(7,5),(7,6),none⟩, ⟨(7,5),(6,4),none⟩, ⟨(7,5),(6,6),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q182 ⟨(7,5),(7,4),none⟩ = q115 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n115
  · have eq : play q182 ⟨(7,5),(7,6),none⟩ = q181 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n181
  · have eq : play q182 ⟨(7,5),(6,4),none⟩ = q117 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n117
  · have eq : play q182 ⟨(7,5),(6,6),none⟩ = q167 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n167
private def q183 := ChessDefenseAdvance.packed 0xa000c07060100000000000000000000000000000000000000000000000 .black false false false false none
private theorem n183 : Holds q183 := by
  exact pick (m := ⟨(3,6),(2,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n182
private def q184 := ChessDefenseAdvance.packed 0xa000c07060000000001000000000000000000000000000000000000000 .white false false false false none
private theorem n184 : Holds q184 := by
  apply cover (sample := ⟨(7,4),(7,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,4),(7,3),none⟩, ⟨(7,4),(7,5),none⟩, ⟨(7,4),(6,3),none⟩, ⟨(7,4),(6,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q184 ⟨(7,4),(7,3),none⟩ = q139 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n139
  · have eq : play q184 ⟨(7,4),(7,5),none⟩ = q183 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n183
  · have eq : play q184 ⟨(7,4),(6,3),none⟩ = q119 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n119
  · have eq : play q184 ⟨(7,4),(6,4),none⟩ = q163 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n163
private def q185 := ChessDefenseAdvance.packed 0xa000c70060000000001000000000000000000000000000000000000000 .black false false false false none
private theorem n185 : Holds q185 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n184
private def q186 := ChessDefenseAdvance.packed 0xa000c07060000000000100000000000000000000000000000000000000 .white false false false false none
private theorem n186 : Holds q186 := by
  apply cover (sample := ⟨(6,4),(7,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,4),(7,3),none⟩, ⟨(6,4),(7,4),none⟩, ⟨(6,4),(7,5),none⟩, ⟨(6,4),(6,3),none⟩, ⟨(6,4),(5,4),none⟩, ⟨(6,4),(5,5),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q186 ⟨(6,4),(7,3),none⟩ = q139 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n139
  · have eq : play q186 ⟨(6,4),(7,4),none⟩ = q177 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n177
  · have eq : play q186 ⟨(6,4),(7,5),none⟩ = q183 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n183
  · have eq : play q186 ⟨(6,4),(6,3),none⟩ = q119 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n119
  · have eq : play q186 ⟨(6,4),(5,4),none⟩ = q153 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n153
  · have eq : play q186 ⟨(6,4),(5,5),none⟩ = q171 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n171
private def q187 := ChessDefenseAdvance.packed 0xa000c70060000000000100000000000000000000000000000000000000 .black false false false false none
private theorem n187 : Holds q187 := by
  exact pick (m := ⟨(4,6),(3,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n186
private def q188 := ChessDefenseAdvance.packed 0xa000c70060000000000000000001000000000000000000000000000000 .white false false false false none
private theorem n188 : Holds q188 := by
  apply cover (sample := ⟨(6,3),(5,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,3),(5,2),none⟩, ⟨(6,3),(7,2),none⟩, ⟨(6,3),(7,3),none⟩, ⟨(6,3),(7,4),none⟩, ⟨(6,3),(5,4),none⟩, ⟨(6,3),(6,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q188 ⟨(6,3),(5,2),none⟩ = q121 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n121
  · have eq : play q188 ⟨(6,3),(7,2),none⟩ = q141 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n141
  · have eq : play q188 ⟨(6,3),(7,3),none⟩ = q179 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n179
  · have eq : play q188 ⟨(6,3),(7,4),none⟩ = q185 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n185
  · have eq : play q188 ⟨(6,3),(5,4),none⟩ = q173 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n173
  · have eq : play q188 ⟨(6,3),(6,4),none⟩ = q187 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n187
private def q189 := ChessDefenseAdvance.packed 0xa000c00060007000000000000001000000000000000000000000000000 .black false false false false none
private theorem n189 : Holds q189 := by
  exact pick (m := ⟨(5,5),(4,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n188
private def q190 := ChessDefenseAdvance.packed 0xa000c00060007000000000000000000000001000000000000000000000 .white false false false false none
private theorem n190 : Holds q190 := by
  apply cover (sample := ⟨(5,2),(4,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(5,2),(4,1),none⟩, ⟨(5,2),(5,1),none⟩, ⟨(5,2),(6,1),none⟩, ⟨(5,2),(4,2),none⟩, ⟨(5,2),(4,3),none⟩, ⟨(5,2),(6,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q190 ⟨(5,2),(4,1),none⟩ = q123 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n123
  · have eq : play q190 ⟨(5,2),(5,1),none⟩ = q135 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n135
  · have eq : play q190 ⟨(5,2),(6,1),none⟩ = q143 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n143
  · have eq : play q190 ⟨(5,2),(4,2),none⟩ = q157 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n157
  · have eq : play q190 ⟨(5,2),(4,3),none⟩ = q175 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n175
  · have eq : play q190 ⟨(5,2),(6,3),none⟩ = q189 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n189
private def q191 := ChessDefenseAdvance.packed 0xa007c00060000000000000000000000000001000000000000000000000 .black false false false false none
private theorem n191 : Holds q191 := by
  exact pick (m := ⟨(6,6),(5,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n190
private def q192 := ChessDefenseAdvance.packed 0xa007c00090000000000000000000000000000000000010000000000000 .white false false false false none
private theorem n192 : Holds q192 := by
  exact bare (by decide)
private def q193 := ChessDefenseAdvance.packed 0xa007c00060000000000000000000000090000000000010000000000000 .black false false false false none
private theorem n193 : Holds q193 := by
  exact pick (m := ⟨(1,3),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n192
private def q194 := ChessDefenseAdvance.packed 0xa007c00090000000000000000000000000000000000100000000000000 .white false false false false none
private theorem n194 : Holds q194 := by
  exact bare (by decide)
private def q195 := ChessDefenseAdvance.packed 0xa007c00060000000000000000000000090000000000100000000000000 .black false false false false none
private theorem n195 : Holds q195 := by
  exact pick (m := ⟨(1,3),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n194
private def q196 := ChessDefenseAdvance.packed 0xa007c00090000000000000000000000000001000000000000000000000 .white false false false false none
private theorem n196 : Holds q196 := by
  exact bare (by decide)
private def q197 := ChessDefenseAdvance.packed 0xa007c00060000000000000000000000090001000000000000000000000 .black false false false false none
private theorem n197 : Holds q197 := by
  exact pick (m := ⟨(1,3),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n196
private def q198 := ChessDefenseAdvance.packed 0xa007c00090000000000000000000000000100000000000000000000000 .white false false false false none
private theorem n198 : Holds q198 := by
  exact bare (by decide)
private def q199 := ChessDefenseAdvance.packed 0xa007c00060000000000000000000000090100000000000000000000000 .black false false false false none
private theorem n199 : Holds q199 := by
  exact pick (m := ⟨(1,3),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n198
private def q200 := ChessDefenseAdvance.packed 0xa007c00060000000000000000000000090010000000000000000000000 .white false false false false none
private theorem n200 : Holds q200 := by
  apply cover (sample := ⟨(6,2),(5,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,2),(5,1),none⟩, ⟨(6,2),(6,1),none⟩, ⟨(6,2),(5,2),none⟩, ⟨(6,2),(7,2),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q200 ⟨(6,2),(5,1),none⟩ = q193 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n193
  · have eq : play q200 ⟨(6,2),(6,1),none⟩ = q195 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n195
  · have eq : play q200 ⟨(6,2),(5,2),none⟩ = q197 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n197
  · have eq : play q200 ⟨(6,2),(7,2),none⟩ = q199 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n199
private def q201 := ChessDefenseAdvance.packed 0xa007c00060000000000000000000900000010000000000000000000000 .black false false false false none
private theorem n201 : Holds q201 := by
  exact pick (m := ⟨(5,3),(1,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n200
private def q202 := ChessDefenseAdvance.packed 0xa007c00060000000000000000000000090100000000000000000000000 .white false false false false none
private theorem n202 : Holds q202 := by
  apply cover (sample := ⟨(7,2),(6,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,2),(6,1),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · have eq : play q202 ⟨(7,2),(6,1),none⟩ = q195 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n195
private def q203 := ChessDefenseAdvance.packed 0xa007c00060000000000000000000900000100000000000000000000000 .black false false false false none
private theorem n203 : Holds q203 := by
  exact pick (m := ⟨(5,3),(1,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n202
private def q204 := ChessDefenseAdvance.packed 0xa00700006000c000001000000000000090000000000000000000000000 .white false false false false none
private theorem n204 : Holds q204 := by
  exact terminal (by decide) (.inl (by decide))
private def q205 := ChessDefenseAdvance.packed 0xa00700006000c000001000000000900000000000000000000000000000 .black false false false false none
private theorem n205 : Holds q205 := by
  exact pick (m := ⟨(5,3),(1,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n204
private def q206 := ChessDefenseAdvance.packed 0xa00700006000c000000100000000900000000000000000000000000000 .white false false false false none
private theorem n206 : Holds q206 := by
  apply cover (sample := ⟨(6,4),(7,4),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,4),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · have eq : play q206 ⟨(6,4),(7,4),none⟩ = q205 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n205
private def q207 := ChessDefenseAdvance.packed 0xa007c00060000000000100000000900000000000000000000000000000 .black false false false false none
private theorem n207 : Holds q207 := by
  exact pick (m := ⟨(5,6),(5,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n206
private def q208 := ChessDefenseAdvance.packed 0xa007c00090000000000100000000000000000000000000000000000000 .white false false false false none
private theorem n208 : Holds q208 := by
  exact bare (by decide)
private def q209 := ChessDefenseAdvance.packed 0xa007c00060000000000100000000000090000000000000000000000000 .black false false false false none
private theorem n209 : Holds q209 := by
  exact pick (m := ⟨(1,3),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n208
private def q210 := ChessDefenseAdvance.packed 0xa007c00060000000001000000000000090000000000000000000000000 .white false false false false none
private theorem n210 : Holds q210 := by
  apply cover (sample := ⟨(7,4),(6,4),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,4),(6,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · have eq : play q210 ⟨(7,4),(6,4),none⟩ = q209 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n209
private def q211 := ChessDefenseAdvance.packed 0xa007c00060000000001000000000900000000000000000000000000000 .black false false false false none
private theorem n211 : Holds q211 := by
  exact pick (m := ⟨(5,3),(1,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n210
private def q212 := ChessDefenseAdvance.packed 0xa007c00060000000000000000010900000000000000000000000000000 .white false false false false none
private theorem n212 : Holds q212 := by
  apply cover (sample := ⟨(7,3),(6,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,3),(6,2),none⟩, ⟨(7,3),(7,2),none⟩, ⟨(7,3),(6,4),none⟩, ⟨(7,3),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q212 ⟨(7,3),(6,2),none⟩ = q201 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n201
  · have eq : play q212 ⟨(7,3),(7,2),none⟩ = q203 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n203
  · have eq : play q212 ⟨(7,3),(6,4),none⟩ = q207 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n207
  · have eq : play q212 ⟨(7,3),(7,4),none⟩ = q211 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n211
private def q213 := ChessDefenseAdvance.packed 0xa007c00060000000000000000010000000009000000000000000000000 .black false false false false none
private theorem n213 : Holds q213 := by
  exact pick (m := ⟨(5,2),(5,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n212
private def q214 := ChessDefenseAdvance.packed 0xa00700009000c000000000000010000000000000000000000000000000 .white false false false false none
private theorem n214 : Holds q214 := by
  exact bare (by decide)
private def q215 := ChessDefenseAdvance.packed 0xa00700006000c000000000000010000000000000900000000000000000 .black false false false false none
private theorem n215 : Holds q215 := by
  exact pick (m := ⟨(1,2),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n214
private def q216 := ChessDefenseAdvance.packed 0xa00700009000c000000010000000000000000000000000000000000000 .white false false false false none
private theorem n216 : Holds q216 := by
  exact bare (by decide)
private def q217 := ChessDefenseAdvance.packed 0xa00700006000c000000010000000000000000000900000000000000000 .black false false false false none
private theorem n217 : Holds q217 := by
  exact pick (m := ⟨(1,2),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n216
private def q218 := ChessDefenseAdvance.packed 0xa00700009000c000001000000000000000000000000000000000000000 .white false false false false none
private theorem n218 : Holds q218 := by
  exact bare (by decide)
private def q219 := ChessDefenseAdvance.packed 0xa00700006000c000001000000000000000000000900000000000000000 .black false false false false none
private theorem n219 : Holds q219 := by
  exact pick (m := ⟨(1,2),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n218
private def q220 := ChessDefenseAdvance.packed 0xa00700006000c000000000000001000000000000900000000000000000 .white false false false false none
private theorem n220 : Holds q220 := by
  apply cover (sample := ⟨(6,3),(7,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,3),(7,3),none⟩, ⟨(6,3),(5,4),none⟩, ⟨(6,3),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have eq : play q220 ⟨(6,3),(7,3),none⟩ = q215 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n215
  · have eq : play q220 ⟨(6,3),(5,4),none⟩ = q217 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n217
  · have eq : play q220 ⟨(6,3),(7,4),none⟩ = q219 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n219
private def q221 := ChessDefenseAdvance.packed 0xa00700006000c000000000000001000000009000000000000000000000 .black false false false false none
private theorem n221 : Holds q221 := by
  exact pick (m := ⟨(5,2),(1,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n220
private def q222 := ChessDefenseAdvance.packed 0xa00700009000c000000000000001000000000000000000000000000000 .white false false false false none
private theorem n222 : Holds q222 := by
  exact bare (by decide)
private def q223 := ChessDefenseAdvance.packed 0xa00700006000c000000000000001000000000000900000000000000000 .black false false false false none
private theorem n223 : Holds q223 := by
  exact pick (m := ⟨(1,2),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n222
private def q224 := ChessDefenseAdvance.packed 0xa00700006000c000000000000010000000000000900000000000000000 .white false false false false none
private theorem n224 : Holds q224 := by
  apply cover (sample := ⟨(7,3),(6,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,3),(6,3),none⟩, ⟨(7,3),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · have eq : play q224 ⟨(7,3),(6,3),none⟩ = q223 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n223
  · have eq : play q224 ⟨(7,3),(7,4),none⟩ = q219 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n219
private def q225 := ChessDefenseAdvance.packed 0xa00700006000c000000000000010000000009000000000000000000000 .black false false false false none
private theorem n225 : Holds q225 := by
  exact pick (m := ⟨(5,2),(1,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n224
private def q226 := ChessDefenseAdvance.packed 0xa00700009000c000000000000000000000000000000010000000000000 .white false false false false none
private theorem n226 : Holds q226 := by
  exact bare (by decide)
private def q227 := ChessDefenseAdvance.packed 0xa00700006000c000000000000000000090000000000010000000000000 .black false false false false none
private theorem n227 : Holds q227 := by
  exact pick (m := ⟨(1,3),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n226
private def q228 := ChessDefenseAdvance.packed 0xa00700009000c000000000000000000000000000000100000000000000 .white false false false false none
private theorem n228 : Holds q228 := by
  exact bare (by decide)
private def q229 := ChessDefenseAdvance.packed 0xa00700006000c000000000000000000090000000000100000000000000 .black false false false false none
private theorem n229 : Holds q229 := by
  exact pick (m := ⟨(1,3),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n228
private def q230 := ChessDefenseAdvance.packed 0xa00700009000c000000000000000000000001000000000000000000000 .white false false false false none
private theorem n230 : Holds q230 := by
  exact bare (by decide)
private def q231 := ChessDefenseAdvance.packed 0xa00700006000c000000000000000000090001000000000000000000000 .black false false false false none
private theorem n231 : Holds q231 := by
  exact pick (m := ⟨(1,3),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n230
private def q232 := ChessDefenseAdvance.packed 0xa00700009000c000000000000000000000100000000000000000000000 .white false false false false none
private theorem n232 : Holds q232 := by
  exact bare (by decide)
private def q233 := ChessDefenseAdvance.packed 0xa00700006000c000000000000000000090100000000000000000000000 .black false false false false none
private theorem n233 : Holds q233 := by
  exact pick (m := ⟨(1,3),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n232
private def q234 := ChessDefenseAdvance.packed 0xa00700006000c000000000000000000090010000000000000000000000 .white false false false false none
private theorem n234 : Holds q234 := by
  apply cover (sample := ⟨(6,2),(5,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,2),(5,1),none⟩, ⟨(6,2),(6,1),none⟩, ⟨(6,2),(5,2),none⟩, ⟨(6,2),(7,2),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q234 ⟨(6,2),(5,1),none⟩ = q227 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n227
  · have eq : play q234 ⟨(6,2),(6,1),none⟩ = q229 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n229
  · have eq : play q234 ⟨(6,2),(5,2),none⟩ = q231 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n231
  · have eq : play q234 ⟨(6,2),(7,2),none⟩ = q233 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n233
private def q235 := ChessDefenseAdvance.packed 0xa00700006000c000000000000000900000010000000000000000000000 .black false false false false none
private theorem n235 : Holds q235 := by
  exact pick (m := ⟨(5,3),(1,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n234
private def q236 := ChessDefenseAdvance.packed 0xa00700006000c000000000000000000090100000000000000000000000 .white false false false false none
private theorem n236 : Holds q236 := by
  apply cover (sample := ⟨(7,2),(6,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,2),(6,1),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · have eq : play q236 ⟨(7,2),(6,1),none⟩ = q229 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n229
private def q237 := ChessDefenseAdvance.packed 0xa00700006000c000000000000000900000100000000000000000000000 .black false false false false none
private theorem n237 : Holds q237 := by
  exact pick (m := ⟨(5,3),(1,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n236
private def q238 := ChessDefenseAdvance.packed 0xa00700006000c000000000000001900000000000000000000000000000 .white false false false false none
private theorem n238 : Holds q238 := by
  apply cover (sample := ⟨(6,3),(6,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,3),(6,2),none⟩, ⟨(6,3),(7,2),none⟩, ⟨(6,3),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have eq : play q238 ⟨(6,3),(6,2),none⟩ = q235 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n235
  · have eq : play q238 ⟨(6,3),(7,2),none⟩ = q237 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n237
  · have eq : play q238 ⟨(6,3),(7,4),none⟩ = q205 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n205
private def q239 := ChessDefenseAdvance.packed 0xa00700006000c000000090000001000000000000000000000000000000 .black false false false false none
private theorem n239 : Holds q239 := by
  exact pick (m := ⟨(5,4),(5,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n238
private def q240 := ChessDefenseAdvance.packed 0xa00700006000c000000000000010900000000000000000000000000000 .white false false false false none
private theorem n240 : Holds q240 := by
  apply cover (sample := ⟨(7,3),(6,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,3),(6,2),none⟩, ⟨(7,3),(7,2),none⟩, ⟨(7,3),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have eq : play q240 ⟨(7,3),(6,2),none⟩ = q235 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n235
  · have eq : play q240 ⟨(7,3),(7,2),none⟩ = q237 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n237
  · have eq : play q240 ⟨(7,3),(7,4),none⟩ = q205 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n205
private def q241 := ChessDefenseAdvance.packed 0xa00700006000c000000090000010000000000000000000000000000000 .black false false false false none
private theorem n241 : Holds q241 := by
  exact pick (m := ⟨(5,4),(5,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n240
private def q242 := ChessDefenseAdvance.packed 0xa00700006000c000001090000000000000000000000000000000000000 .white false false false false none
private theorem n242 : Holds q242 := by
  apply cover (sample := ⟨(7,4),(6,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,4),(6,3),none⟩, ⟨(7,4),(7,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · have eq : play q242 ⟨(7,4),(6,3),none⟩ = q239 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n239
  · have eq : play q242 ⟨(7,4),(7,3),none⟩ = q241 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n241
private def q243 := ChessDefenseAdvance.packed 0xa00700006000c000001000000000000000009000000000000000000000 .black false false false false none
private theorem n243 : Holds q243 := by
  exact pick (m := ⟨(5,2),(5,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n242
private def q244 := ChessDefenseAdvance.packed 0xa00700006000c000000100000000000000009000000000000000000000 .white false false false false none
private theorem n244 : Holds q244 := by
  apply cover (sample := ⟨(6,4),(6,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,4),(6,3),none⟩, ⟨(6,4),(7,3),none⟩, ⟨(6,4),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have eq : play q244 ⟨(6,4),(6,3),none⟩ = q221 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n221
  · have eq : play q244 ⟨(6,4),(7,3),none⟩ = q225 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n225
  · have eq : play q244 ⟨(6,4),(7,4),none⟩ = q243 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n243
private def q245 := ChessDefenseAdvance.packed 0xa007c00060000000000100000000000000009000000000000000000000 .black false false false false none
private theorem n245 : Holds q245 := by
  exact pick (m := ⟨(5,6),(5,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n244
private def q246 := ChessDefenseAdvance.packed 0xa007c00060000000000000000001900000000000000000000000000000 .white false false false false none
private theorem n246 : Holds q246 := by
  apply cover (sample := ⟨(6,3),(6,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,3),(6,2),none⟩, ⟨(6,3),(7,2),none⟩, ⟨(6,3),(6,4),none⟩, ⟨(6,3),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q246 ⟨(6,3),(6,2),none⟩ = q201 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n201
  · have eq : play q246 ⟨(6,3),(7,2),none⟩ = q203 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n203
  · have eq : play q246 ⟨(6,3),(6,4),none⟩ = q207 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n207
  · have eq : play q246 ⟨(6,3),(7,4),none⟩ = q211 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n211
private def q247 := ChessDefenseAdvance.packed 0xa007c00060000000000090000001000000000000000000000000000000 .black false false false false none
private theorem n247 : Holds q247 := by
  exact pick (m := ⟨(5,4),(5,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n246
private def q248 := ChessDefenseAdvance.packed 0xa007c00060000000000090000010000000000000000000000000000000 .black false false false false none
private theorem n248 : Holds q248 := by
  exact pick (m := ⟨(5,4),(5,3),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n212
private def q249 := ChessDefenseAdvance.packed 0xa007c00060000000001090000000000000000000000000000000000000 .white false false false false none
private theorem n249 : Holds q249 := by
  apply cover (sample := ⟨(7,4),(6,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,4),(6,3),none⟩, ⟨(7,4),(7,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · have eq : play q249 ⟨(7,4),(6,3),none⟩ = q247 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n247
  · have eq : play q249 ⟨(7,4),(7,3),none⟩ = q248 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n248
private def q250 := ChessDefenseAdvance.packed 0xa007c00060000000001000000000000000009000000000000000000000 .black false false false false none
private theorem n250 : Holds q250 := by
  exact pick (m := ⟨(5,2),(5,4),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n249
private def q251 := ChessDefenseAdvance.packed 0xa007c00060000000000000000001000000009000000000000000000000 .white false false false false none
private theorem n251 : Holds q251 := by
  apply cover (sample := ⟨(6,3),(5,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,3),(5,2),none⟩, ⟨(6,3),(7,3),none⟩, ⟨(6,3),(6,4),none⟩, ⟨(6,3),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q251 ⟨(6,3),(5,2),none⟩ = q191 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n191
  · have eq : play q251 ⟨(6,3),(7,3),none⟩ = q213 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n213
  · have eq : play q251 ⟨(6,3),(6,4),none⟩ = q245 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n245
  · have eq : play q251 ⟨(6,3),(7,4),none⟩ = q250 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n250
private def q252 := ChessDefenseAdvance.packed 0xa007c00060009000000000000001000000002000000000000000000000 .black false false false false none
private theorem n252 : Holds q252 := by
  exact pick (m := ⟨(5,5),(5,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n251
theorem block : Holds (play ChessMasterWei.g216.pos ⟨(3,2),(5,2),none⟩) := by
  have eq : play ChessMasterWei.g216.pos ⟨(3,2),(5,2),none⟩ = q252 := ChessSafetyGraph.posEq_sound (by decide)
  exact eq ▸ n252
#print axioms block
end ChessMasterWeiF3
