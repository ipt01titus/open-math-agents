import ChessCleanDefense

namespace ChessCleanCases
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessCleanCapture ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem deny_f1c4 : ∃ r, refutes (play nd ⟨(5,0),(2,3),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000400000000006060566635010403 .black true false true false none
  have board : play nd ⟨(5,0),(2,3),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_f1h3 : ∃ r, refutes (play nd ⟨(5,0),(7,2),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000400000006060566635010403 .black true false true false none
  have board : play nd ⟨(5,0),(7,2),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(5,5),none⟩,by rw [board]; decide +kernel⟩
theorem deny_f1d3 : ∃ r, refutes (play nd ⟨(5,0),(3,2),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000000040006060566635010403 .black true false true false none
  have board : play nd ⟨(5,0),(3,2),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_f1g2 : ∃ r, refutes (play nd ⟨(5,0),(6,1),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000000000006460566635010403 .black true false true false none
  have board : play nd ⟨(5,0),(6,1),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(0,7),(2,7),none⟩,by rw [board]; decide +kernel⟩
theorem deny_f1e2 : ∃ r, refutes (play nd ⟨(5,0),(4,1),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000000000006064566635010403 .black true false true false none
  have board : play nd ⟨(5,0),(4,1),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
theorem deny_e1e2 : ∃ r, refutes (play nd ⟨(4,0),(4,1),none⟩) r = true := by
  let q := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000000000006061566635400403 .black false false false false none
  have board : play nd ⟨(4,0),(4,1),none⟩ = q := ChessSafetyGraph.posEq_sound (by decide)
  exact ⟨⟨(6,7),(4,6),none⟩,by rw [board]; decide +kernel⟩
end ChessCleanCases
