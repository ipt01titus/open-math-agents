import ChessCaptureWitness

namespace ChessCleanCases
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessCleanCapture ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessCaptureWitness
private def q_d8c8 := ChessDefenseAdvance.packed 0x9ba007b9ccc00c0c00000000000c002000000000000000006060566635410403 .white true false true false none
private def t_d8c8 := ChessDefenseAdvance.packed 0x9ba207b9ccc00c0c00000000000c000000000000000000006060566635410403 .black true false true false none
private def rows_d8c8 : List Row := [
  ⟨⟨(2,7),(1,6),none⟩, ChessDefenseAdvance.packed 0x9ba200b9ccc00c7c00000000000c000000000000000000006060566635410403 .white true false true false none, ⟨(4,7),(5,7),none⟩, ChessDefenseAdvance.packed 0x9b2000b9ccc00c7c00000000000c000000000000000000006060566635410403 .black true false true false none⟩]
theorem clean_d8c8 : InTwo (play p15 ⟨(3,7),(2,7),none⟩) := by
  have pos : play p15 ⟨(3,7),(2,7),none⟩ = q_d8c8 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  apply witnessed (a := ⟨(1,4),(4,7),none⟩) (q := t_d8c8) (sample := ⟨(2,7),(1,6),none⟩)
    rows_d8c8 (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (by decide)
  decide
private def q_d8e7 := ChessDefenseAdvance.packed 0x9ba000b9ccc70c0c00000000000c002000000000000000006060566635410403 .white true false true false none
private def t_d8e7 := ChessDefenseAdvance.packed 0x9ba000b9ccc70c2c00000000000c000000000000000000006060566635410403 .black true false true false none
private def rows_d8e7 : List Row := [
  ⟨⟨(6,7),(7,5),none⟩, ChessDefenseAdvance.packed 0x90a000b9ccc70c2cb0000000000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x90a000b2ccc70c0cb0000000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(6,7),(5,5),none⟩, ChessDefenseAdvance.packed 0x90a000b9ccc70c2c00b00000000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x90a000b2ccc70c0c00b00000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(3,6),none⟩, ChessDefenseAdvance.packed 0x9ba00009ccc7bc2c00000000000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba00002ccc7bc0c00000000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(2,5),none⟩, ChessDefenseAdvance.packed 0x9ba00009ccc70c2c00000b00000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba00002ccc70c0c00000b00000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(0,5),none⟩, ChessDefenseAdvance.packed 0x9ba00009ccc70c2c0000000b000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba00002ccc70c0c0000000b000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(4,6),(4,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b9ccc00c2c00000000000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b2ccc00c0c00000000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(4,6),(3,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b9ccc00c2c00000000000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2ccc00c0c00000000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(4,6),(3,6),none⟩, ChessDefenseAdvance.packed 0x9ba000b9ccc07c2c00000000000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2ccc07c0c00000000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(4,6),(5,5),none⟩, ChessDefenseAdvance.packed 0x9ba000b9ccc00c2c00700000000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2ccc00c0c00700000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(4,6),(4,5),none⟩, ChessDefenseAdvance.packed 0x9ba000b9ccc00c2c00070000000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2ccc00c0c00070000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(4,6),(3,5),none⟩, ChessDefenseAdvance.packed 0x9ba000b9ccc00c2c00007000000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2ccc00c0c00007000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(7,6),(7,5),none⟩, ChessDefenseAdvance.packed 0x9ba000b90cc70c2cc0000000000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b20cc70c0cc0000000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(6,6),(6,5),none⟩, ChessDefenseAdvance.packed 0x9ba000b9c0c70c2c0c000000000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2c0c70c0c0c000000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,6),(5,5),none⟩, ChessDefenseAdvance.packed 0x9ba000b9cc070c2c00c00000000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2cc070c0c00c00000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(0,6),(0,5),none⟩, ChessDefenseAdvance.packed 0x9ba000b9ccc70c200000000c000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2ccc70c000000000c000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(4,4),(4,3),none⟩, ChessDefenseAdvance.packed 0x9ba000b9ccc70c2c0000000000000000000c0000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2ccc70c0c0000000000000000000c0000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(7,6),(7,4),none⟩, ChessDefenseAdvance.packed 0x9ba000b90cc70c2c00000000c00c000000000000000000006060566635410403 .white true false true false (some (7,5)), ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b20cc70c0c00000000c00c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(6,6),(6,4),none⟩, ChessDefenseAdvance.packed 0x9ba000b9c0c70c2c000000000c0c000000000000000000006060566635410403 .white true false true false (some (6,5)), ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2c0c70c0c000000000c0c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,6),(5,4),none⟩, ChessDefenseAdvance.packed 0x9ba000b9cc070c2c0000000000cc000000000000000000006060566635410403 .white true false true false (some (5,5)), ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2cc070c0c0000000000cc000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(0,6),(0,4),none⟩, ChessDefenseAdvance.packed 0x9ba000b9ccc70c2000000000000c000c00000000000000006060566635410403 .white true false true false (some (0,5)), ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2ccc70c0000000000000c000c00000000000000006060566635410403 .black true false true false none⟩]
theorem clean_d8e7 : InTwo (play p15 ⟨(3,7),(4,6),none⟩) := by
  have pos : play p15 ⟨(3,7),(4,6),none⟩ = q_d8e7 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  apply witnessed (a := ⟨(1,4),(1,6),none⟩) (q := t_d8e7) (sample := ⟨(6,7),(7,5),none⟩)
    rows_d8e7 (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (by decide)
  decide
private def q_b8c6 := ChessDefenseAdvance.packed 0x9ba07009ccc00c0c00000b00000c002000000000000000006060566635410403 .white true false true false none
theorem clean_b8c6 : InTwo (play p15 ⟨(1,7),(2,5),none⟩) := by
  have pos : play p15 ⟨(1,7),(2,5),none⟩ = q_b8c6 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  exact Or.inl ⟨⟨(1,4),(2,5),none⟩,(clean_iff ..).mp (by decide)⟩
private def q_b8a6 := ChessDefenseAdvance.packed 0x9ba07009ccc00c0c0000000b000c002000000000000000006060566635410403 .white true false true false none
theorem clean_b8a6 : InTwo (play p15 ⟨(1,7),(0,5),none⟩) := by
  have pos : play p15 ⟨(1,7),(0,5),none⟩ = q_b8a6 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  exact Or.inl ⟨⟨(1,4),(0,5),none⟩,(clean_iff ..).mp (by decide)⟩
end ChessCleanCases
