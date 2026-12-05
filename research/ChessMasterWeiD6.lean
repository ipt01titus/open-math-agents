import ChessMasterMaterial
import ChessMasterWeiBoards

namespace ChessMasterWeiD6
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessMasterMaterial ChessBareKing
private def q0 := ChessDefenseAdvance.packed 0xa007c00090000000000000000000000000000000000001000000000000 .white false false false false none
private theorem n0 : Holds q0 := by
  exact bare (by decide)
private def q1 := ChessDefenseAdvance.packed 0xa007c00060000000900000000000000000000000000001000000000000 .black false false false false none
private theorem n1 : Holds q1 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n0
private def q2 := ChessDefenseAdvance.packed 0xa007c00090000000000000000000000000000000000010000000000000 .white false false false false none
private theorem n2 : Holds q2 := by
  exact bare (by decide)
private def q3 := ChessDefenseAdvance.packed 0xa007c00060000000900000000000000000000000000010000000000000 .black false false false false none
private theorem n3 : Holds q3 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n2
private def q4 := ChessDefenseAdvance.packed 0xa007c00090000000000000000000000000000000000100000000000000 .white false false false false none
private theorem n4 : Holds q4 := by
  exact bare (by decide)
private def q5 := ChessDefenseAdvance.packed 0xa007c00060000000900000000000000000000000000100000000000000 .black false false false false none
private theorem n5 : Holds q5 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n4
private def q6 := ChessDefenseAdvance.packed 0xa007c00090000000000000000000000000000100000000000000000000 .white false false false false none
private theorem n6 : Holds q6 := by
  exact bare (by decide)
private def q7 := ChessDefenseAdvance.packed 0xa007c00060000000900000000000000000000100000000000000000000 .black false false false false none
private theorem n7 : Holds q7 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n6
private def q8 := ChessDefenseAdvance.packed 0xa007c00090000000000000000000010000000000000000000000000000 .white false false false false none
private theorem n8 : Holds q8 := by
  exact bare (by decide)
private def q9 := ChessDefenseAdvance.packed 0xa007c00060000000900000000000010000000000000000000000000000 .black false false false false none
private theorem n9 : Holds q9 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n8
private def q10 := ChessDefenseAdvance.packed 0xa007c00090000000000000000001000000000000000000000000000000 .white false false false false none
private theorem n10 : Holds q10 := by
  exact bare (by decide)
private def q11 := ChessDefenseAdvance.packed 0xa007c00060000000900000000001000000000000000000000000000000 .black false false false false none
private theorem n11 : Holds q11 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n10
private def q12 := ChessDefenseAdvance.packed 0xa007c00060000000900000000000000000001000000000000000000000 .white false false false false none
private theorem n12 : Holds q12 := by
  apply cover (sample := ⟨(5,2),(4,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(5,2),(4,1),none⟩, ⟨(5,2),(5,1),none⟩, ⟨(5,2),(6,1),none⟩, ⟨(5,2),(4,2),none⟩, ⟨(5,2),(4,3),none⟩, ⟨(5,2),(6,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q12 ⟨(5,2),(4,1),none⟩ = q1 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n1
  · have eq : play q12 ⟨(5,2),(5,1),none⟩ = q3 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n3
  · have eq : play q12 ⟨(5,2),(6,1),none⟩ = q5 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n5
  · have eq : play q12 ⟨(5,2),(4,2),none⟩ = q7 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n7
  · have eq : play q12 ⟨(5,2),(4,3),none⟩ = q9 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n9
  · have eq : play q12 ⟨(5,2),(6,3),none⟩ = q11 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n11
private def q13 := ChessDefenseAdvance.packed 0xa007c00060000090000000000000000000001000000000000000000000 .black false false false false none
private theorem n13 : Holds q13 := by
  exact pick (m := ⟨(3,5),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n12
private def q14 := ChessDefenseAdvance.packed 0xa007c00090000000000000000000000000001000000000000000000000 .white false false false false none
private theorem n14 : Holds q14 := by
  exact bare (by decide)
private def q15 := ChessDefenseAdvance.packed 0xa007c00060000000900000000000000000001000000000000000000000 .black false false false false none
private theorem n15 : Holds q15 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n14
private def q16 := ChessDefenseAdvance.packed 0xa007c00090000000000000000000000000100000000000000000000000 .white false false false false none
private theorem n16 : Holds q16 := by
  exact bare (by decide)
private def q17 := ChessDefenseAdvance.packed 0xa007c00060000000900000000000000000100000000000000000000000 .black false false false false none
private theorem n17 : Holds q17 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n16
private def q18 := ChessDefenseAdvance.packed 0xa007c00090000000000000000010000000000000000000000000000000 .white false false false false none
private theorem n18 : Holds q18 := by
  exact bare (by decide)
private def q19 := ChessDefenseAdvance.packed 0xa007c00060000000900000000010000000000000000000000000000000 .black false false false false none
private theorem n19 : Holds q19 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n18
private def q20 := ChessDefenseAdvance.packed 0xa007c00060000000900000000000000000010000000000000000000000 .white false false false false none
private theorem n20 : Holds q20 := by
  apply cover (sample := ⟨(6,2),(5,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,2),(5,1),none⟩, ⟨(6,2),(6,1),none⟩, ⟨(6,2),(5,2),none⟩, ⟨(6,2),(7,2),none⟩, ⟨(6,2),(6,3),none⟩, ⟨(6,2),(7,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q20 ⟨(6,2),(5,1),none⟩ = q3 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n3
  · have eq : play q20 ⟨(6,2),(6,1),none⟩ = q5 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n5
  · have eq : play q20 ⟨(6,2),(5,2),none⟩ = q15 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n15
  · have eq : play q20 ⟨(6,2),(7,2),none⟩ = q17 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n17
  · have eq : play q20 ⟨(6,2),(6,3),none⟩ = q11 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n11
  · have eq : play q20 ⟨(6,2),(7,3),none⟩ = q19 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n19
private def q21 := ChessDefenseAdvance.packed 0xa007c00060000090000000000000000000010000000000000000000000 .black false false false false none
private theorem n21 : Holds q21 := by
  exact pick (m := ⟨(3,5),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n20
private def q22 := ChessDefenseAdvance.packed 0xa007c00060000000900000000000000000100000000000000000000000 .white false false false false none
private theorem n22 : Holds q22 := by
  apply cover (sample := ⟨(7,2),(6,1),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,2),(6,1),none⟩, ⟨(7,2),(6,3),none⟩, ⟨(7,2),(7,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have eq : play q22 ⟨(7,2),(6,1),none⟩ = q5 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n5
  · have eq : play q22 ⟨(7,2),(6,3),none⟩ = q11 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n11
  · have eq : play q22 ⟨(7,2),(7,3),none⟩ = q19 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n19
private def q23 := ChessDefenseAdvance.packed 0xa007c00060000090000000000000000000100000000000000000000000 .black false false false false none
private theorem n23 : Holds q23 := by
  exact pick (m := ⟨(3,5),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n22
private def q24 := ChessDefenseAdvance.packed 0xa007c00090000000000010000000000000000000000000000000000000 .white false false false false none
private theorem n24 : Holds q24 := by
  exact bare (by decide)
private def q25 := ChessDefenseAdvance.packed 0xa007c00060000000900010000000000000000000000000000000000000 .black false false false false none
private theorem n25 : Holds q25 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n24
private def q26 := ChessDefenseAdvance.packed 0xa007c00090000000000100000000000000000000000000000000000000 .white false false false false none
private theorem n26 : Holds q26 := by
  exact bare (by decide)
private def q27 := ChessDefenseAdvance.packed 0xa007c00060000000900100000000000000000000000000000000000000 .black false false false false none
private theorem n27 : Holds q27 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n26
private def q28 := ChessDefenseAdvance.packed 0xa007c00060000000900000000000100000000000000000000000000000 .white false false false false none
private theorem n28 : Holds q28 := by
  apply cover (sample := ⟨(5,3),(4,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(5,3),(4,2),none⟩, ⟨(5,3),(5,2),none⟩, ⟨(5,3),(4,3),none⟩, ⟨(5,3),(6,3),none⟩, ⟨(5,3),(5,4),none⟩, ⟨(5,3),(6,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q28 ⟨(5,3),(4,2),none⟩ = q7 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n7
  · have eq : play q28 ⟨(5,3),(5,2),none⟩ = q15 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n15
  · have eq : play q28 ⟨(5,3),(4,3),none⟩ = q9 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n9
  · have eq : play q28 ⟨(5,3),(6,3),none⟩ = q11 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n11
  · have eq : play q28 ⟨(5,3),(5,4),none⟩ = q25 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n25
  · have eq : play q28 ⟨(5,3),(6,4),none⟩ = q27 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n27
private def q29 := ChessDefenseAdvance.packed 0xa007c00060000090000000000000100000000000000000000000000000 .black false false false false none
private theorem n29 : Holds q29 := by
  exact pick (m := ⟨(3,5),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n28
private def q30 := ChessDefenseAdvance.packed 0xa007c00090000000001000000000000000000000000000000000000000 .white false false false false none
private theorem n30 : Holds q30 := by
  exact bare (by decide)
private def q31 := ChessDefenseAdvance.packed 0xa007c00060000000901000000000000000000000000000000000000000 .black false false false false none
private theorem n31 : Holds q31 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n30
private def q32 := ChessDefenseAdvance.packed 0xa007c00060000000900000000010000000000000000000000000000000 .white false false false false none
private theorem n32 : Holds q32 := by
  apply cover (sample := ⟨(7,3),(7,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,3),(7,2),none⟩, ⟨(7,3),(6,3),none⟩, ⟨(7,3),(6,4),none⟩, ⟨(7,3),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q32 ⟨(7,3),(7,2),none⟩ = q17 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n17
  · have eq : play q32 ⟨(7,3),(6,3),none⟩ = q11 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n11
  · have eq : play q32 ⟨(7,3),(6,4),none⟩ = q27 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n27
  · have eq : play q32 ⟨(7,3),(7,4),none⟩ = q31 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n31
private def q33 := ChessDefenseAdvance.packed 0xa007c00060000090000000000010000000000000000000000000000000 .black false false false false none
private theorem n33 : Holds q33 := by
  exact pick (m := ⟨(3,5),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n32
private def q34 := ChessDefenseAdvance.packed 0xa007c00060000000900010000000000000000000000000000000000000 .white false false false false none
private theorem n34 : Holds q34 := by
  apply cover (sample := ⟨(5,4),(4,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(5,4),(4,3),none⟩, ⟨(5,4),(6,3),none⟩, ⟨(5,4),(6,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have eq : play q34 ⟨(5,4),(4,3),none⟩ = q9 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n9
  · have eq : play q34 ⟨(5,4),(6,3),none⟩ = q11 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n11
  · have eq : play q34 ⟨(5,4),(6,4),none⟩ = q27 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n27
private def q35 := ChessDefenseAdvance.packed 0xa007c00060000090000010000000000000000000000000000000000000 .black false false false false none
private theorem n35 : Holds q35 := by
  exact pick (m := ⟨(3,5),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n34
private def q36 := ChessDefenseAdvance.packed 0xa007c00060000000900100000000000000000000000000000000000000 .white false false false false none
private theorem n36 : Holds q36 := by
  apply cover (sample := ⟨(6,4),(6,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,4),(6,3),none⟩, ⟨(6,4),(7,3),none⟩, ⟨(6,4),(5,4),none⟩, ⟨(6,4),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have eq : play q36 ⟨(6,4),(6,3),none⟩ = q11 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n11
  · have eq : play q36 ⟨(6,4),(7,3),none⟩ = q19 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n19
  · have eq : play q36 ⟨(6,4),(5,4),none⟩ = q25 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n25
  · have eq : play q36 ⟨(6,4),(7,4),none⟩ = q31 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n31
private def q37 := ChessDefenseAdvance.packed 0xa007c00060000090000100000000000000000000000000000000000000 .black false false false false none
private theorem n37 : Holds q37 := by
  exact pick (m := ⟨(3,5),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n36
private def q38 := ChessDefenseAdvance.packed 0xa007c00060000000901000000000000000000000000000000000000000 .white false false false false none
private theorem n38 : Holds q38 := by
  apply cover (sample := ⟨(7,4),(6,3),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(7,4),(6,3),none⟩, ⟨(7,4),(7,3),none⟩, ⟨(7,4),(6,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have eq : play q38 ⟨(7,4),(6,3),none⟩ = q11 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n11
  · have eq : play q38 ⟨(7,4),(7,3),none⟩ = q19 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n19
  · have eq : play q38 ⟨(7,4),(6,4),none⟩ = q27 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n27
private def q39 := ChessDefenseAdvance.packed 0xa007c00060000090001000000000000000000000000000000000000000 .black false false false false none
private theorem n39 : Holds q39 := by
  exact pick (m := ⟨(3,5),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n38
private def q40 := ChessDefenseAdvance.packed 0xa007c00060000090000000000001000000000000000000000000000000 .white false false false false none
private theorem n40 : Holds q40 := by
  apply cover (sample := ⟨(6,3),(5,2),none⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,3),(5,2),none⟩, ⟨(6,3),(6,2),none⟩, ⟨(6,3),(7,2),none⟩, ⟨(6,3),(5,3),none⟩, ⟨(6,3),(7,3),none⟩, ⟨(6,3),(5,4),none⟩, ⟨(6,3),(6,4),none⟩, ⟨(6,3),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q40 ⟨(6,3),(5,2),none⟩ = q13 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n13
  · have eq : play q40 ⟨(6,3),(6,2),none⟩ = q21 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n21
  · have eq : play q40 ⟨(6,3),(7,2),none⟩ = q23 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n23
  · have eq : play q40 ⟨(6,3),(5,3),none⟩ = q29 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n29
  · have eq : play q40 ⟨(6,3),(7,3),none⟩ = q33 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n33
  · have eq : play q40 ⟨(6,3),(5,4),none⟩ = q35 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n35
  · have eq : play q40 ⟨(6,3),(6,4),none⟩ = q37 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n37
  · have eq : play q40 ⟨(6,3),(7,4),none⟩ = q39 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n39
private def q41 := ChessDefenseAdvance.packed 0xa007c00060009020000000000001000000000000000000000000000000 .black false false false false none
private theorem n41 : Holds q41 := by
  exact pick (m := ⟨(5,5),(3,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n40
theorem block : Holds (play ChessMasterWei.g216.pos ⟨(3,2),(3,5),none⟩) := by
  have eq : play ChessMasterWei.g216.pos ⟨(3,2),(3,5),none⟩ = q41 := ChessSafetyGraph.posEq_sound (by decide)
  exact eq ▸ n41
#print axioms block
end ChessMasterWeiD6
