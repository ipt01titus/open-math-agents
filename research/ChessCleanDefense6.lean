import ChessCleanDefense

namespace ChessCleanCases
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessCleanCapture ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem deny_e1d1 : ∃ r, refutes (play nd ⟨(4,0),(3,0),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000000000006060566635401403 .black false false false false none
  have board : play nd ⟨(4,0),(3,0),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_a1b1 : ∃ r, refutes (play nd ⟨(0,0),(1,0),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000000000006060566635410430 .black true false false false none
  have board : play nd ⟨(0,0),(1,0),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_h2h3 : ∃ r, refutes (play nd ⟨(7,1),(7,2),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000600000000060566635410403 .black true false true false none
  have board : play nd ⟨(7,1),(7,2),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_f2f3 : ∃ r, refutes (play nd ⟨(5,1),(5,2),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000006000006000566635410403 .black true false true false none
  have board : play nd ⟨(5,1),(5,2),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_c2c3 : ∃ r, refutes (play nd ⟨(2,1),(2,2),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000000006006060506635410403 .black true false true false none
  have board : play nd ⟨(2,1),(2,2),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_b2b3 : ∃ r, refutes (play nd ⟨(1,1),(1,2),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000000000606060560635410403 .black true false true false none
  have board : play nd ⟨(1,1),(1,2),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
end ChessCleanCases
