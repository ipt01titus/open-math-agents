import ChessMasterMaterial
import ChessMasterWeiBoards

namespace ChessMasterWeiG3
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessMasterMaterial ChessBareKing
private def q0 := ChessDefenseAdvance.packed 0xa007c00000009000000000000001000000000000000000000000000000 .white false false false false none
private theorem n0 : Holds q0 := by
  exact bare (by decide)
private def q1 := ChessDefenseAdvance.packed 0x2007c000000090000000000000010000000a0000000000000000000000 .black false false false false none
private theorem n1 : Holds q1 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n0
private def q2 := ChessDefenseAdvance.packed 0x3007c000000090000000000000010000000a0000000000000000000000 .black false false false false none
private theorem n2 : Holds q2 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n0
private def q3 := ChessDefenseAdvance.packed 0x4007c000000090000000000000010000000a0000000000000000000000 .black false false false false none
private theorem n3 : Holds q3 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n0
private def q4 := ChessDefenseAdvance.packed 0x5007c000000090000000000000010000000a0000000000000000000000 .black false false false false none
private theorem n4 : Holds q4 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n0
private def q5 := ChessDefenseAdvance.packed 0x9007c00000000000000000000000000000010000000000000000000000 .white false false false false none
private theorem n5 : Holds q5 := by
  exact bare (by decide)
private def q6 := ChessDefenseAdvance.packed 0x2007c00000000000900000000000000000010000000000000000000000 .black false false false false none
private theorem n6 : Holds q6 := by
  exact pick (m := ⟨(1,5),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n5
private def q7 := ChessDefenseAdvance.packed 0x3007c00000000000900000000000000000010000000000000000000000 .black false false false false none
private theorem n7 : Holds q7 := by
  exact pick (m := ⟨(1,5),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n5
private def q8 := ChessDefenseAdvance.packed 0x4007c00000000000900000000000000000010000000000000000000000 .black false false false false none
private theorem n8 : Holds q8 := by
  exact pick (m := ⟨(1,5),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n5
private def q9 := ChessDefenseAdvance.packed 0x5007c00000000000900000000000000000010000000000000000000000 .black false false false false none
private theorem n9 : Holds q9 := by
  exact pick (m := ⟨(1,5),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n5
private def q10 := ChessDefenseAdvance.packed 0x7c00090000000000000000000000000000000000010000000000000 .white false false false false none
private theorem n10 : Holds q10 := by
  exact bare (by decide)
private def q11 := ChessDefenseAdvance.packed 0x7c00060000000900000000000000000000000000010000000000000 .black false false false false none
private theorem n11 : Holds q11 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n10
private def q12 := ChessDefenseAdvance.packed 0x7c00090000000000000000000000000000000000100000000000000 .white false false false false none
private theorem n12 : Holds q12 := by
  exact bare (by decide)
private def q13 := ChessDefenseAdvance.packed 0x7c00060000000900000000000000000000000000100000000000000 .black false false false false none
private theorem n13 : Holds q13 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n12
private def q14 := ChessDefenseAdvance.packed 0x7c00090000000000000000000000000000000001000000000000000 .white false false false false none
private theorem n14 : Holds q14 := by
  exact bare (by decide)
private def q15 := ChessDefenseAdvance.packed 0x7c00060000000900000000000000000000000001000000000000000 .black false false false false none
private theorem n15 : Holds q15 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n14
private def q16 := ChessDefenseAdvance.packed 0x7c00090000000000000000000000000001000000000000000000000 .white false false false false none
private theorem n16 : Holds q16 := by
  exact bare (by decide)
private def q17 := ChessDefenseAdvance.packed 0x7c00060000000900000000000000000001000000000000000000000 .black false false false false none
private theorem n17 : Holds q17 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n16
private def q18 := ChessDefenseAdvance.packed 0x7c00090000000000000000000000000100000000000000000000000 .white false false false false none
private theorem n18 : Holds q18 := by
  exact bare (by decide)
private def q19 := ChessDefenseAdvance.packed 0x7c00060000000900000000000000000100000000000000000000000 .black false false false false none
private theorem n19 : Holds q19 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n18
private def q20 := ChessDefenseAdvance.packed 0x7c00090000000000000000000100000000000000000000000000000 .white false false false false none
private theorem n20 : Holds q20 := by
  exact bare (by decide)
private def q21 := ChessDefenseAdvance.packed 0x7c00060000000900000000000100000000000000000000000000000 .black false false false false none
private theorem n21 : Holds q21 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n20
private def q22 := ChessDefenseAdvance.packed 0x7c00090000000000000000001000000000000000000000000000000 .white false false false false none
private theorem n22 : Holds q22 := by
  exact bare (by decide)
private def q23 := ChessDefenseAdvance.packed 0x7c00060000000900000000001000000000000000000000000000000 .black false false false false none
private theorem n23 : Holds q23 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n22
private def q24 := ChessDefenseAdvance.packed 0x7c00090000000000000000010000000000000000000000000000000 .white false false false false none
private theorem n24 : Holds q24 := by
  exact bare (by decide)
private def q25 := ChessDefenseAdvance.packed 0x7c00060000000900000000010000000000000000000000000000000 .black false false false false none
private theorem n25 : Holds q25 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n24
private def q26 := ChessDefenseAdvance.packed 0x7c00060000000900000000000000000010000000000000000000000 .white false false false false none
private theorem n26 : Holds q26 := by
  apply cover (sample := ⟨(1,6),(1,7),some .queen⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(1,6),(1,7),some .queen⟩, ⟨(1,6),(1,7),some .rook⟩, ⟨(1,6),(1,7),some .bishop⟩, ⟨(1,6),(1,7),some .knight⟩, ⟨(6,2),(5,1),none⟩, ⟨(6,2),(6,1),none⟩, ⟨(6,2),(7,1),none⟩, ⟨(6,2),(5,2),none⟩, ⟨(6,2),(7,2),none⟩, ⟨(6,2),(5,3),none⟩, ⟨(6,2),(6,3),none⟩, ⟨(6,2),(7,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q26 ⟨(1,6),(1,7),some .queen⟩ = q6 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n6
  · have eq : play q26 ⟨(1,6),(1,7),some .rook⟩ = q7 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n7
  · have eq : play q26 ⟨(1,6),(1,7),some .bishop⟩ = q8 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n8
  · have eq : play q26 ⟨(1,6),(1,7),some .knight⟩ = q9 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n9
  · have eq : play q26 ⟨(6,2),(5,1),none⟩ = q11 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n11
  · have eq : play q26 ⟨(6,2),(6,1),none⟩ = q13 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n13
  · have eq : play q26 ⟨(6,2),(7,1),none⟩ = q15 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n15
  · have eq : play q26 ⟨(6,2),(5,2),none⟩ = q17 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n17
  · have eq : play q26 ⟨(6,2),(7,2),none⟩ = q19 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n19
  · have eq : play q26 ⟨(6,2),(5,3),none⟩ = q21 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n21
  · have eq : play q26 ⟨(6,2),(6,3),none⟩ = q23 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n23
  · have eq : play q26 ⟨(6,2),(7,3),none⟩ = q25 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n25
private def q27 := ChessDefenseAdvance.packed 0x7c00060009000000000000000000000010000000000000000000000 .black false false false false none
private theorem n27 : Holds q27 := by
  exact pick (m := ⟨(5,5),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n26
private def q28 := ChessDefenseAdvance.packed 0xa007c00000000000900000000000000000100000000000000000000000 .white false false false false none
private theorem n28 : Holds q28 := by
  exact bare (by decide)
private def q29 := ChessDefenseAdvance.packed 0x2007c000000000009000000000000000001a0000000000000000000000 .black false false false false none
private theorem n29 : Holds q29 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n28
private def q30 := ChessDefenseAdvance.packed 0x3007c000000000009000000000000000001a0000000000000000000000 .black false false false false none
private theorem n30 : Holds q30 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n28
private def q31 := ChessDefenseAdvance.packed 0x4007c000000000009000000000000000001a0000000000000000000000 .black false false false false none
private theorem n31 : Holds q31 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n28
private def q32 := ChessDefenseAdvance.packed 0x5007c000000000009000000000000000001a0000000000000000000000 .black false false false false none
private theorem n32 : Holds q32 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n28
private def q33 := ChessDefenseAdvance.packed 0x7c00090000000000000000000000000010000000000000000000000 .white false false false false none
private theorem n33 : Holds q33 := by
  exact bare (by decide)
private def q34 := ChessDefenseAdvance.packed 0x7c00060000000900000000000000000010000000000000000000000 .black false false false false none
private theorem n34 : Holds q34 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n33
private def q35 := ChessDefenseAdvance.packed 0x7c000900000000000000000000000000a0000000100000000000000 .white false false false false none
private theorem n35 : Holds q35 := by
  exact bare (by decide)
private def q36 := ChessDefenseAdvance.packed 0x7c000600000009000000000000000000a0000000100000000000000 .black false false false false none
private theorem n36 : Holds q36 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n35
private def q37 := ChessDefenseAdvance.packed 0x7c000900000000000000000010000000a0000000000000000000000 .white false false false false none
private theorem n37 : Holds q37 := by
  exact bare (by decide)
private def q38 := ChessDefenseAdvance.packed 0x7c000600000009000000000010000000a0000000000000000000000 .black false false false false none
private theorem n38 : Holds q38 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n37
private def q39 := ChessDefenseAdvance.packed 0x7c000600000009000000000000000001a0000000000000000000000 .white false false false false none
private theorem n39 : Holds q39 := by
  apply cover (sample := ⟨(1,6),(1,7),some .queen⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(1,6),(1,7),some .queen⟩, ⟨(1,6),(1,7),some .rook⟩, ⟨(1,6),(1,7),some .bishop⟩, ⟨(1,6),(1,7),some .knight⟩, ⟨(7,2),(6,2),none⟩, ⟨(7,2),(6,1),none⟩, ⟨(7,2),(6,3),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q39 ⟨(1,6),(1,7),some .queen⟩ = q29 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n29
  · have eq : play q39 ⟨(1,6),(1,7),some .rook⟩ = q30 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n30
  · have eq : play q39 ⟨(1,6),(1,7),some .bishop⟩ = q31 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n31
  · have eq : play q39 ⟨(1,6),(1,7),some .knight⟩ = q32 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n32
  · have eq : play q39 ⟨(7,2),(6,2),none⟩ = q34 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n34
  · have eq : play q39 ⟨(7,2),(6,1),none⟩ = q36 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n36
  · have eq : play q39 ⟨(7,2),(6,3),none⟩ = q38 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n38
private def q40 := ChessDefenseAdvance.packed 0x7c000600090000000000000000000001a0000000000000000000000 .black false false false false none
private theorem n40 : Holds q40 := by
  exact pick (m := ⟨(5,5),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n39
private def q41 := ChessDefenseAdvance.packed 0xa007c00000000000900100000000000000000000000000000000000000 .white false false false false none
private theorem n41 : Holds q41 := by
  exact bare (by decide)
private def q42 := ChessDefenseAdvance.packed 0x2007c000000000009001000000000000000a0000000000000000000000 .black false false false false none
private theorem n42 : Holds q42 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n41
private def q43 := ChessDefenseAdvance.packed 0x3007c000000000009001000000000000000a0000000000000000000000 .black false false false false none
private theorem n43 : Holds q43 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n41
private def q44 := ChessDefenseAdvance.packed 0x4007c000000000009001000000000000000a0000000000000000000000 .black false false false false none
private theorem n44 : Holds q44 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n41
private def q45 := ChessDefenseAdvance.packed 0x5007c000000000009001000000000000000a0000000000000000000000 .black false false false false none
private theorem n45 : Holds q45 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n41
private def q46 := ChessDefenseAdvance.packed 0x7c000900000000000100000000000000a0000000000000000000000 .white false false false false none
private theorem n46 : Holds q46 := by
  exact bare (by decide)
private def q47 := ChessDefenseAdvance.packed 0x7c000600000009000100000000000000a0000000000000000000000 .black false false false false none
private theorem n47 : Holds q47 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n46
private def q48 := ChessDefenseAdvance.packed 0x7c000900000000010000000000000000a0000000000000000000000 .white false false false false none
private theorem n48 : Holds q48 := by
  exact bare (by decide)
private def q49 := ChessDefenseAdvance.packed 0x7c000600000009010000000000000000a0000000000000000000000 .black false false false false none
private theorem n49 : Holds q49 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n48
private def q50 := ChessDefenseAdvance.packed 0x7c000600000009001000000000000000a0000000000000000000000 .white false false false false none
private theorem n50 : Holds q50 := by
  apply cover (sample := ⟨(1,6),(1,7),some .queen⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(1,6),(1,7),some .queen⟩, ⟨(1,6),(1,7),some .rook⟩, ⟨(1,6),(1,7),some .bishop⟩, ⟨(1,6),(1,7),some .knight⟩, ⟨(6,4),(6,3),none⟩, ⟨(6,4),(5,4),none⟩, ⟨(6,4),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q50 ⟨(1,6),(1,7),some .queen⟩ = q42 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n42
  · have eq : play q50 ⟨(1,6),(1,7),some .rook⟩ = q43 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n43
  · have eq : play q50 ⟨(1,6),(1,7),some .bishop⟩ = q44 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n44
  · have eq : play q50 ⟨(1,6),(1,7),some .knight⟩ = q45 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n45
  · have eq : play q50 ⟨(6,4),(6,3),none⟩ = q38 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n38
  · have eq : play q50 ⟨(6,4),(5,4),none⟩ = q47 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n47
  · have eq : play q50 ⟨(6,4),(7,4),none⟩ = q49 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n49
private def q51 := ChessDefenseAdvance.packed 0x7c000600090000001000000000000000a0000000000000000000000 .black false false false false none
private theorem n51 : Holds q51 := by
  exact pick (m := ⟨(5,5),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n50
private def q52 := ChessDefenseAdvance.packed 0xa007c00000000000901000000000000000000000000000000000000000 .white false false false false none
private theorem n52 : Holds q52 := by
  exact bare (by decide)
private def q53 := ChessDefenseAdvance.packed 0x2007c000000000009010000000000000000a0000000000000000000000 .black false false false false none
private theorem n53 : Holds q53 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n52
private def q54 := ChessDefenseAdvance.packed 0x3007c000000000009010000000000000000a0000000000000000000000 .black false false false false none
private theorem n54 : Holds q54 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n52
private def q55 := ChessDefenseAdvance.packed 0x4007c000000000009010000000000000000a0000000000000000000000 .black false false false false none
private theorem n55 : Holds q55 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n52
private def q56 := ChessDefenseAdvance.packed 0x5007c000000000009010000000000000000a0000000000000000000000 .black false false false false none
private theorem n56 : Holds q56 := by
  exact pick (m := ⟨(6,2),(1,7),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n52
private def q57 := ChessDefenseAdvance.packed 0x7c000900000000001000000000000000a0000000000000000000000 .white false false false false none
private theorem n57 : Holds q57 := by
  exact bare (by decide)
private def q58 := ChessDefenseAdvance.packed 0x7c000600000009001000000000000000a0000000000000000000000 .black false false false false none
private theorem n58 : Holds q58 := by
  exact pick (m := ⟨(1,5),(1,6),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n57
private def q59 := ChessDefenseAdvance.packed 0x7c000600000009010000000000000000a0000000000000000000000 .white false false false false none
private theorem n59 : Holds q59 := by
  apply cover (sample := ⟨(1,6),(1,7),some .queen⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(1,6),(1,7),some .queen⟩, ⟨(1,6),(1,7),some .rook⟩, ⟨(1,6),(1,7),some .bishop⟩, ⟨(1,6),(1,7),some .knight⟩, ⟨(7,4),(6,3),none⟩, ⟨(7,4),(6,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q59 ⟨(1,6),(1,7),some .queen⟩ = q53 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n53
  · have eq : play q59 ⟨(1,6),(1,7),some .rook⟩ = q54 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n54
  · have eq : play q59 ⟨(1,6),(1,7),some .bishop⟩ = q55 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n55
  · have eq : play q59 ⟨(1,6),(1,7),some .knight⟩ = q56 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n56
  · have eq : play q59 ⟨(7,4),(6,3),none⟩ = q38 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n38
  · have eq : play q59 ⟨(7,4),(6,4),none⟩ = q58 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n58
private def q60 := ChessDefenseAdvance.packed 0x7c000600090000010000000000000000a0000000000000000000000 .black false false false false none
private theorem n60 : Holds q60 := by
  exact pick (m := ⟨(5,5),(1,5),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n59
private def q61 := ChessDefenseAdvance.packed 0x7c000600090000000000000010000000a0000000000000000000000 .white false false false false none
private theorem n61 : Holds q61 := by
  apply cover (sample := ⟨(1,6),(1,7),some .queen⟩) (by decide) (by decide)
  intro m legal
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(1,6),(1,7),some .queen⟩, ⟨(1,6),(1,7),some .rook⟩, ⟨(1,6),(1,7),some .bishop⟩, ⟨(1,6),(1,7),some .knight⟩, ⟨(6,3),(6,2),none⟩, ⟨(6,3),(7,2),none⟩, ⟨(6,3),(6,4),none⟩, ⟨(6,3),(7,4),none⟩]) (by decide) legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : play q61 ⟨(1,6),(1,7),some .queen⟩ = q1 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n1
  · have eq : play q61 ⟨(1,6),(1,7),some .rook⟩ = q2 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n2
  · have eq : play q61 ⟨(1,6),(1,7),some .bishop⟩ = q3 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n3
  · have eq : play q61 ⟨(1,6),(1,7),some .knight⟩ = q4 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n4
  · have eq : play q61 ⟨(6,3),(6,2),none⟩ = q27 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n27
  · have eq : play q61 ⟨(6,3),(7,2),none⟩ = q40 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n40
  · have eq : play q61 ⟨(6,3),(6,4),none⟩ = q51 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n51
  · have eq : play q61 ⟨(6,3),(7,4),none⟩ = q60 := ChessSafetyGraph.posEq_sound (by decide)
    exact eq ▸ n60
private def q62 := ChessDefenseAdvance.packed 0xa007c00060009000000000000001000000020000000000000000000000 .black false false false false none
private theorem n62 : Holds q62 := by
  exact pick (m := ⟨(1,7),(6,2),none⟩) (by decide) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) n61
theorem block : Holds (play ChessMasterWei.g216.pos ⟨(3,2),(6,2),none⟩) := by
  have eq : play ChessMasterWei.g216.pos ⟨(3,2),(6,2),none⟩ = q62 := ChessSafetyGraph.posEq_sound (by decide)
  exact eq ▸ n62
#print axioms block
end ChessMasterWeiG3
