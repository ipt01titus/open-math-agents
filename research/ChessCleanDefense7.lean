import ChessCleanDefense

namespace ChessCleanCases
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessCleanCapture ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem deny_a2a3 : ∃ r, refutes (play nd ⟨(0,1),(0,2),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000000000066060566035410403 .black true false true false none
  have board : play nd ⟨(0,1),(0,2),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_h2h4 : ∃ r, refutes (play nd ⟨(7,1),(7,3),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002060000000000000000060566635410403 .black true false true false (some (7,2))
  have board : play nd ⟨(7,1),(7,3),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_f2f4 : ∃ r, refutes (play nd ⟨(5,1),(5,3),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000600000000000006000566635410403 .black true false true false (some (5,2))
  have board : play nd ⟨(5,1),(5,3),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_c2c4 : ∃ r, refutes (play nd ⟨(2,1),(2,3),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000600000000006060506635410403 .black true false true false (some (2,2))
  have board : play nd ⟨(2,1),(2,3),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_b2b4 : ∃ r, refutes (play nd ⟨(1,1),(1,3),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000060000000006060560635410403 .black true false true false (some (1,2))
  have board : play nd ⟨(1,1),(1,3),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_a2a4 : ∃ r, refutes (play nd ⟨(0,1),(0,3),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000006000000006060566035410403 .black true false true false (some (0,2))
  have board : play nd ⟨(0,1),(0,3),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
end ChessCleanCases
