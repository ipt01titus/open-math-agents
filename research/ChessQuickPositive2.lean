import ChessCaptureWitness

namespace ChessCleanCases
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessCleanCapture ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessCaptureWitness
private def q_f8d6 := ChessDefenseAdvance.packed 0x9b0070b9ccc00c0c0000a000000c002000000000000000006060566635410403 .white true false true false none
private def t_f8d6 := ChessDefenseAdvance.packed 0x9b0070b9ccc00c0c0000a000000c200000000000000000006060566635410403 .black true false true false none
private def rows_f8d6 : List Row := [
  ⟨⟨(6,7),(4,6),none⟩, ChessDefenseAdvance.packed 0x900070b9cccb0c0c0000a000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x900070b2cccb0c0c0000a000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(6,7),(7,5),none⟩, ChessDefenseAdvance.packed 0x900070b9ccc00c0cb000a000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x900070b2ccc00c0cb000a000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(6,7),(5,5),none⟩, ChessDefenseAdvance.packed 0x900070b9ccc00c0c00b0a000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x900070b2ccc00c0c00b0a000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(4,7),none⟩, ChessDefenseAdvance.packed 0x9b0700b9ccc00c0c0000a000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0700b2ccc00c0c0000a000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(2,7),none⟩, ChessDefenseAdvance.packed 0x9b0007b9ccc00c0c0000a000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0007b2ccc00c0c0000a000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(4,6),none⟩, ChessDefenseAdvance.packed 0x9b0000b9ccc70c0c0000a000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0000b2ccc70c0c0000a000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(3,6),none⟩, ChessDefenseAdvance.packed 0x9b0000b9ccc07c0c0000a000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0000b2ccc07c0c0000a000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(3,6),none⟩, ChessDefenseAdvance.packed 0x9b007009ccc0bc0c0000a000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b007002ccc0bc0c0000a000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(2,5),none⟩, ChessDefenseAdvance.packed 0x9b007009ccc00c0c0000ab00000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(2,5),none⟩, ChessDefenseAdvance.packed 0x9b007009ccc00c0c0000a200000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(0,5),none⟩, ChessDefenseAdvance.packed 0x9b007009ccc00c0c0000a00b000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b007002ccc00c0c0000a00b000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(7,6),(7,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b90cc00c0cc000a000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b20cc00c0cc000a000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(6,6),(6,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b9c0c00c0c0c00a000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2c0c00c0c0c00a000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,6),(5,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b9cc000c0c00c0a000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2cc000c0c00c0a000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(2,6),(2,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccc0000c0000ac00000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(3,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccc0000c00002c00000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(0,6),(0,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccc00c000000a00c000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2ccc00c000000a00c000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(4,4),(4,3),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccc00c0c0000a00000002000000c0000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2ccc00c0c0000a00000000000000c0000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(7,6),(7,4),none⟩, ChessDefenseAdvance.packed 0x9b0070b90cc00c0c0000a000c00c200000000000000000006060566635410403 .white true false true false (some (7,5)), ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b20cc00c0c0000a000c00c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(6,6),(6,4),none⟩, ChessDefenseAdvance.packed 0x9b0070b9c0c00c0c0000a0000c0c200000000000000000006060566635410403 .white true false true false (some (6,5)), ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2c0c00c0c0000a0000c0c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,6),(5,4),none⟩, ChessDefenseAdvance.packed 0x9b0070b9cc000c0c0000a00000cc200000000000000000006060566635410403 .white true false true false (some (5,5)), ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2cc000c0c0000a00000cc000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(2,6),(2,4),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccc0000c0000a000000c2c0000000000000000006060566635410403 .white true false true false (some (2,5)), ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2ccc0000c0000a000000c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(0,6),(0,4),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccc00c000000a000000c200c00000000000000006060566635410403 .white true false true false (some (0,5)), ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2ccc00c000000a000000c000c00000000000000006060566635410403 .black true false true false none⟩]
theorem clean_f8d6 : InTwo (play p15 ⟨(5,7),(3,5),none⟩) := by
  have pos : play p15 ⟨(5,7),(3,5),none⟩ = q_f8d6 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  apply witnessed (a := ⟨(1,4),(3,4),none⟩) (q := t_f8d6) (sample := ⟨(6,7),(4,6),none⟩)
    rows_f8d6 (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (by decide)
  decide
private def q_f8c5 := ChessDefenseAdvance.packed 0x9b0070b9ccc00c0c00000000000c0a2000000000000000006060566635410403 .white true false true false none
theorem clean_f8c5 : InTwo (play p15 ⟨(5,7),(2,4),none⟩) := by
  have pos : play p15 ⟨(5,7),(2,4),none⟩ = q_f8c5 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  exact Or.inl ⟨⟨(1,4),(2,4),none⟩,(clean_iff ..).mp (by decide)⟩
private def q_f8b4 := ChessDefenseAdvance.packed 0x9b0070b9ccc00c0c00000000000c0020000000a0000000006060566635410403 .white true false true false none
theorem clean_f8b4 : InTwo (play p15 ⟨(5,7),(1,3),none⟩) := by
  have pos : play p15 ⟨(5,7),(1,3),none⟩ = q_f8b4 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  exact Or.inl ⟨⟨(1,4),(1,3),none⟩,(clean_iff ..).mp (by decide)⟩
private def q_f8a3 := ChessDefenseAdvance.packed 0x9b0070b9ccc00c0c00000000000c0020000000000000000a6060566635410403 .white true false true false none
theorem clean_f8a3 : InTwo (play p15 ⟨(5,7),(0,2),none⟩) := by
  have pos : play p15 ⟨(5,7),(0,2),none⟩ = q_f8a3 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  exact Or.inl ⟨⟨(1,1),(0,2),none⟩,(clean_iff ..).mp (by decide)⟩
end ChessCleanCases
