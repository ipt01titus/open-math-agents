import ChessCleanDefense

namespace ChessCleanCases
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessCleanCapture ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem deny_d2f3 : ∃ r, refutes (play nd ⟨(3,1),(5,2),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000005000006060066635410403 .black true false true false none
  have board : play nd ⟨(3,1),(5,2),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_d2b3 : ∃ r, refutes (play nd ⟨(3,1),(1,2),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000000000506060066635410403 .black true false true false none
  have board : play nd ⟨(3,1),(1,2),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_d2b1 : ∃ r, refutes (play nd ⟨(3,1),(1,0),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000000000006060066635410453 .black true false true false none
  have board : play nd ⟨(3,1),(1,0),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_g1h3 : ∃ r, refutes (play nd ⟨(6,0),(7,2),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000500000006060566630410403 .black true false true false none
  have board : play nd ⟨(6,0),(7,2),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_g1f3 : ∃ r, refutes (play nd ⟨(6,0),(5,2),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000005000006060566630410403 .black true false true false none
  have board : play nd ⟨(6,0),(5,2),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_g1e2 : ∃ r, refutes (play nd ⟨(6,0),(4,1),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000000000006065566630410403 .black true false true false none
  have board : play nd ⟨(6,0),(4,1),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
end ChessCleanCases
