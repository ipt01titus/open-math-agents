import ChessCleanDefense

namespace ChessCleanCases
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessCleanCapture ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem deny_b5b8 : ∃ r, refutes (play nd ⟨(1,4),(1,7),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07029ccc0bc0c00000000000c000000000000000000006060566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(1,7),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(0,7),(1,7),none⟩,by rw [board]; decide +kernel⟩
theorem deny_b5d7 : ∃ r, refutes (play nd ⟨(1,4),(3,6),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc02c0c00000000000c000000000000000000006060566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(3,6),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(3,7),(3,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_b5b7 : ∃ r, refutes (play nd ⟨(1,4),(1,6),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc2c00000000000c000000000000000000006060566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(1,6),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(0,7),(2,7),none⟩,by rw [board]; decide +kernel⟩
theorem deny_b5c6 : ∃ r, refutes (play nd ⟨(1,4),(2,5),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000200000c000000000000000000006060566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(2,5),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(0,7),(2,7),none⟩,by rw [board]; decide +kernel⟩
theorem deny_b5b6 : ∃ r, refutes (play nd ⟨(1,4),(1,5),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000020000c000000000000000000006060566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(1,5),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(3,6),(1,5),none⟩,by rw [board]; decide +kernel⟩
theorem deny_b5a6 : ∃ r, refutes (play nd ⟨(1,4),(0,5),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000002000c000000000000000000006060566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(0,5),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
end ChessCleanCases
