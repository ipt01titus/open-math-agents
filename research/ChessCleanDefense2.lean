import ChessCleanDefense

namespace ChessCleanCases
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessCleanCapture ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem deny_b5e5 : ∃ r, refutes (play nd ⟨(1,4),(4,4),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c000000000002000000000000000000006060566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(4,4),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(3,6),(4,4),none⟩,by rw [board]; decide +kernel⟩
theorem deny_b5d5 : ∃ r, refutes (play nd ⟨(1,4),(3,4),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c200000000000000000006060566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(3,4),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(0,7),(2,7),none⟩,by rw [board]; decide +kernel⟩
theorem deny_b5c5 : ∃ r, refutes (play nd ⟨(1,4),(2,4),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c020000000000000000006060566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(2,4),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(5,7),(2,4),none⟩,by rw [board]; decide +kernel⟩
theorem deny_b5a5 : ∃ r, refutes (play nd ⟨(1,4),(0,4),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c000200000000000000006060566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(0,4),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_b5c4 : ∃ r, refutes (play nd ⟨(1,4),(2,3),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c000000000200000000006060566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(2,3),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_b5b4 : ∃ r, refutes (play nd ⟨(1,4),(1,3),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c000000000020000000006060566635410403 .black true false true false none
  have board : play nd ⟨(1,4),(1,3),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(5,7),(1,3),none⟩,by rw [board]; decide +kernel⟩
end ChessCleanCases
