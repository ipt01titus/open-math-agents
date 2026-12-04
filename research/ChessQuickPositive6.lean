import ChessCaptureWitness

namespace ChessCleanCases
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessCleanCapture ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessCaptureWitness
private def q_f7f5 := ChessDefenseAdvance.packed 0x9ba070b9cc000c0c0000000000cc002000000000000000006060566635410403 .white true false true false (some (5,5))
private def t_f7f5 := ChessDefenseAdvance.packed 0x9ba070b9cc000c0c0000000000cc200000000000000000006060566635410403 .black true false true false none
private def rows_f7f5 : List Row := [
  ⟨⟨(3,7),(4,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b9cc000c0c0000000000cc200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b2cc000c0c0000000000cc000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(2,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b9cc000c0c0000000000cc200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b2cc000c0c0000000000cc000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(4,6),none⟩, ChessDefenseAdvance.packed 0x9ba000b9cc070c0c0000000000cc200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2cc070c0c0000000000cc000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(3,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b9cc000c0c0000a00000cc200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2cc000c0c0000a00000cc000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(3,6),none⟩, ChessDefenseAdvance.packed 0x9ba07009cc00bc0c0000000000cc200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba07002cc00bc0c0000000000cc000000000000000000006060566635410403 .black true false true false none⟩]
theorem clean_f7f5 : InTwo (play p15 ⟨(5,6),(5,4),none⟩) := by
  have pos : play p15 ⟨(5,6),(5,4),none⟩ = q_f7f5 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  apply witnessed (a := ⟨(1,4),(3,4),none⟩) (q := t_f7f5) (sample := ⟨(3,7),(4,7),none⟩)
    rows_f7f5 (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (by decide)
  decide
private def q_c7c5 := ChessDefenseAdvance.packed 0x9ba070b9ccc0000c00000000000c0c2000000000000000006060566635410403 .white true false true false (some (2,5))
private def t_c7c5 := ChessDefenseAdvance.packed 0x9ba070b9ccc0002c00000000000c0c0000000000000000006060566635410403 .black true false true false none
private def rows_c7c5 : List Row := [
  ⟨⟨(6,7),(4,6),none⟩, ChessDefenseAdvance.packed 0x90a070b9cccb002c00000000000c0c0000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x90a070b2cccb000c00000000000c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(6,7),(7,5),none⟩, ChessDefenseAdvance.packed 0x90a070b9ccc0002cb0000000000c0c0000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x90a070b2ccc0000cb0000000000c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(6,7),(5,5),none⟩, ChessDefenseAdvance.packed 0x90a070b9ccc0002c00b00000000c0c0000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x90a070b2ccc0000c00b00000000c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(4,6),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccca002c00000000000c0c0000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2ccca000c00000000000c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(3,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccc0002c0000a000000c0c0000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2ccc0000c0000a000000c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(4,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b9ccc0002c00000000000c0c0000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b2ccc0000c00000000000c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(3,6),none⟩, ChessDefenseAdvance.packed 0x9ba07009ccc0b02c00000000000c0c0000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba07002ccc0b00c00000000000c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(2,5),none⟩, ChessDefenseAdvance.packed 0x9ba07009ccc0002c00000b00000c0c0000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba07002ccc0000c00000b00000c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(0,5),none⟩, ChessDefenseAdvance.packed 0x9ba07009ccc0002c0000000b000c0c0000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba07002ccc0000c0000000b000c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(7,6),(7,5),none⟩, ChessDefenseAdvance.packed 0x9ba070b90cc0002cc0000000000c0c0000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b20cc0000cc0000000000c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(6,6),(6,5),none⟩, ChessDefenseAdvance.packed 0x9ba070b9c0c0002c0c000000000c0c0000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2c0c0000c0c000000000c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,6),(5,5),none⟩, ChessDefenseAdvance.packed 0x9ba070b9cc00002c00c00000000c0c0000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2cc00000c00c00000000c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(0,6),(0,5),none⟩, ChessDefenseAdvance.packed 0x9ba070b9ccc000200000000c000c0c0000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2ccc000000000000c000c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(4,4),(4,3),none⟩, ChessDefenseAdvance.packed 0x9ba070b9ccc0002c0000000000000c00000c0000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2ccc0000c0000000000000c00000c0000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(2,4),(2,3),none⟩, ChessDefenseAdvance.packed 0x9ba070b9ccc0002c00000000000c000000000c00000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2ccc0000c00000000000c000000000c00000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(7,6),(7,4),none⟩, ChessDefenseAdvance.packed 0x9ba070b90cc0002c00000000c00c0c0000000000000000006060566635410403 .white true false true false (some (7,5)), ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b20cc0000c00000000c00c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(6,6),(6,4),none⟩, ChessDefenseAdvance.packed 0x9ba070b9c0c0002c000000000c0c0c0000000000000000006060566635410403 .white true false true false (some (6,5)), ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2c0c0000c000000000c0c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,6),(5,4),none⟩, ChessDefenseAdvance.packed 0x9ba070b9cc00002c0000000000cc0c0000000000000000006060566635410403 .white true false true false (some (5,5)), ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2cc00000c0000000000cc0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(0,6),(0,4),none⟩, ChessDefenseAdvance.packed 0x9ba070b9ccc0002000000000000c0c0c00000000000000006060566635410403 .white true false true false (some (0,5)), ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2ccc0000000000000000c0c0c00000000000000006060566635410403 .black true false true false none⟩]
theorem clean_c7c5 : InTwo (play p15 ⟨(2,6),(2,4),none⟩) := by
  have pos : play p15 ⟨(2,6),(2,4),none⟩ = q_c7c5 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  apply witnessed (a := ⟨(1,4),(1,6),none⟩) (q := t_c7c5) (sample := ⟨(6,7),(4,6),none⟩)
    rows_c7c5 (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (by decide)
  decide
private def q_a7a5 := ChessDefenseAdvance.packed 0x9ba070b9ccc00c0000000000000c002c00000000000000006060566635410403 .white true false true false (some (0,5))
private def t_a7a5 := ChessDefenseAdvance.packed 0x9ba070b9ccc00c0000000000000c200c00000000000000006060566635410403 .black true false true false none
private def rows_a7a5 : List Row := [
  ⟨⟨(3,7),(4,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b9ccc00c0000000000000c200c00000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b2ccc00c0000000000000c000c00000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(2,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b9ccc00c0000000000000c200c00000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b2ccc00c0000000000000c000c00000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(4,6),none⟩, ChessDefenseAdvance.packed 0x9ba000b9ccc70c0000000000000c200c00000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2ccc70c0000000000000c000c00000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(3,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccc00c000000a000000c200c00000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2ccc00c000000a000000c000c00000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(3,6),none⟩, ChessDefenseAdvance.packed 0x9ba07009ccc0bc0000000000000c200c00000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba07002ccc0bc0000000000000c000c00000000000000006060566635410403 .black true false true false none⟩]
theorem clean_a7a5 : InTwo (play p15 ⟨(0,6),(0,4),none⟩) := by
  have pos : play p15 ⟨(0,6),(0,4),none⟩ = q_a7a5 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  apply witnessed (a := ⟨(1,4),(3,4),none⟩) (q := t_a7a5) (sample := ⟨(3,7),(4,7),none⟩)
    rows_a7a5 (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (by decide)
  decide
end ChessCleanCases
