import ChessCleanDefense

namespace ChessCleanCases
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessCleanCapture ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem deny_b5a4 : ∃ r, refutes (play nd ⟨(1,4),(0,3),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c000000000002000000006060566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(0,3),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_b5d3 : ∃ r, refutes (play nd ⟨(1,4),(3,2),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c000000000000000020006060566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(3,2),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_b5b3 : ∃ r, refutes (play nd ⟨(1,4),(1,2),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c000000000000000000206060566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(1,2),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_b5e2 : ∃ r, refutes (play nd ⟨(1,4),(4,1),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c000000000000000000006062566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(4,1),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_d2e4 : ∃ r, refutes (play nd ⟨(3,1),(4,3),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000050000000000006060066635410403 .black true false true false none
  have board : play nd ⟨(3,1),(4,3),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_d2c4 : ∃ r, refutes (play nd ⟨(3,1),(2,3),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000500000000006060066635410403 .black true false true false none
  have board : play nd ⟨(3,1),(2,3),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
end ChessCleanCases
