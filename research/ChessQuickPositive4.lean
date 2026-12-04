import ChessCaptureWitness

namespace ChessCleanCases
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessCleanCapture ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessCaptureWitness
private def q_h7h6 := ChessDefenseAdvance.packed 0x9ba070b90cc00c0cc0000000000c002000000000000000006060566635410403 .white true false true false none
private def t_h7h6 := ChessDefenseAdvance.packed 0x9ba070b90cc00c0cc0000000000c200000000000000000006060566635410403 .black true false true false none
private def rows_h7h6 : List Row := [
  ⟨⟨(3,7),(4,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b90cc00c0cc0000000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b20cc00c0cc0000000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(2,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b90cc00c0cc0000000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b20cc00c0cc0000000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(4,6),none⟩, ChessDefenseAdvance.packed 0x9ba000b90cc70c0cc0000000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b20cc70c0cc0000000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(3,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b90cc00c0cc000a000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b20cc00c0cc000a000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(3,6),none⟩, ChessDefenseAdvance.packed 0x9ba070090cc0bc0cc0000000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070020cc0bc0cc0000000000c000000000000000000006060566635410403 .black true false true false none⟩]
theorem clean_h7h6 : InTwo (play p15 ⟨(7,6),(7,5),none⟩) := by
  have pos : play p15 ⟨(7,6),(7,5),none⟩ = q_h7h6 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  apply witnessed (a := ⟨(1,4),(3,4),none⟩) (q := t_h7h6) (sample := ⟨(3,7),(4,7),none⟩)
    rows_h7h6 (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (by decide)
  decide
private def q_g7g6 := ChessDefenseAdvance.packed 0x9ba070b9c0c00c0c0c000000000c002000000000000000006060566635410403 .white true false true false none
private def t_g7g6 := ChessDefenseAdvance.packed 0x9ba070b9c0c00c0c0c000000000c200000000000000000006060566635410403 .black true false true false none
private def rows_g7g6 : List Row := [
  ⟨⟨(3,7),(4,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b9c0c00c0c0c000000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b2c0c00c0c0c000000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(2,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b9c0c00c0c0c000000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b2c0c00c0c0c000000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(4,6),none⟩, ChessDefenseAdvance.packed 0x9ba000b9c0c70c0c0c000000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2c0c70c0c0c000000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(3,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b9c0c00c0c0c00a000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2c0c00c0c0c00a000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(3,6),none⟩, ChessDefenseAdvance.packed 0x9ba07009c0c0bc0c0c000000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba07002c0c0bc0c0c000000000c000000000000000000006060566635410403 .black true false true false none⟩]
theorem clean_g7g6 : InTwo (play p15 ⟨(6,6),(6,5),none⟩) := by
  have pos : play p15 ⟨(6,6),(6,5),none⟩ = q_g7g6 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  apply witnessed (a := ⟨(1,4),(3,4),none⟩) (q := t_g7g6) (sample := ⟨(3,7),(4,7),none⟩)
    rows_g7g6 (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (by decide)
  decide
private def q_f7f6 := ChessDefenseAdvance.packed 0x9ba070b9cc000c0c00c00000000c002000000000000000006060566635410403 .white true false true false none
private def t_f7f6 := ChessDefenseAdvance.packed 0x9ba070b9cc000c0c00c00000000c200000000000000000006060566635410403 .black true false true false none
private def rows_f7f6 : List Row := [
  ⟨⟨(3,7),(4,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b9cc000c0c00c00000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b2cc000c0c00c00000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(2,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b9cc000c0c00c00000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b2cc000c0c00c00000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(4,6),none⟩, ChessDefenseAdvance.packed 0x9ba000b9cc070c0c00c00000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2cc070c0c00c00000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(3,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b9cc000c0c00c0a000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2cc000c0c00c0a000000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(3,6),none⟩, ChessDefenseAdvance.packed 0x9ba07009cc00bc0c00c00000000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba07002cc00bc0c00c00000000c000000000000000000006060566635410403 .black true false true false none⟩]
theorem clean_f7f6 : InTwo (play p15 ⟨(5,6),(5,5),none⟩) := by
  have pos : play p15 ⟨(5,6),(5,5),none⟩ = q_f7f6 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  apply witnessed (a := ⟨(1,4),(3,4),none⟩) (q := t_f7f6) (sample := ⟨(3,7),(4,7),none⟩)
    rows_f7f6 (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (by decide)
  decide
private def q_c7c6 := ChessDefenseAdvance.packed 0x9ba070b9ccc0000c00000c00000c002000000000000000006060566635410403 .white true false true false none
private def t_c7c6 := ChessDefenseAdvance.packed 0x9ba070b9ccc0002c00000c00000c000000000000000000006060566635410403 .black true false true false none
private def rows_c7c6 : List Row := [
  ⟨⟨(6,7),(4,6),none⟩, ChessDefenseAdvance.packed 0x90a070b9cccb002c00000c00000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x90a070b2cccb000c00000c00000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(6,7),(7,5),none⟩, ChessDefenseAdvance.packed 0x90a070b9ccc0002cb0000c00000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x90a070b2ccc0000cb0000c00000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(6,7),(5,5),none⟩, ChessDefenseAdvance.packed 0x90a070b9ccc0002c00b00c00000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x90a070b2ccc0000c00b00c00000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(4,6),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccca002c00000c00000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2ccca000c00000c00000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(3,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccc0002c0000ac00000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2ccc0000c0000ac00000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(2,4),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccc0002c00000c00000c0a0000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2ccc0000c00000c00000c0a0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(1,3),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccc0002c00000c00000c0000000000a0000000006060566635410403 .white true false true false none, ⟨(1,6),(1,3),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccc0000c00000c00000c000000000020000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(0,2),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccc0002c00000c00000c0000000000000000000a6060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2ccc0000c00000c00000c0000000000000000000a6060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(4,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b9ccc0002c00000c00000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b2ccc0000c00000c00000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(3,6),none⟩, ChessDefenseAdvance.packed 0x9ba07009ccc0b02c00000c00000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba07002ccc0b00c00000c00000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(0,5),none⟩, ChessDefenseAdvance.packed 0x9ba07009ccc0002c00000c0b000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba07002ccc0000c00000c0b000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(7,6),(7,5),none⟩, ChessDefenseAdvance.packed 0x9ba070b90cc0002cc0000c00000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b20cc0000cc0000c00000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(6,6),(6,5),none⟩, ChessDefenseAdvance.packed 0x9ba070b9c0c0002c0c000c00000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2c0c0000c0c000c00000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,6),(5,5),none⟩, ChessDefenseAdvance.packed 0x9ba070b9cc00002c00c00c00000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2cc00000c00c00c00000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(0,6),(0,5),none⟩, ChessDefenseAdvance.packed 0x9ba070b9ccc0002000000c0c000c000000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2ccc0000000000c0c000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(2,5),(2,4),none⟩, ChessDefenseAdvance.packed 0x9ba070b9ccc0002c00000000000c0c0000000000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2ccc0000c00000000000c0c0000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(4,4),(4,3),none⟩, ChessDefenseAdvance.packed 0x9ba070b9ccc0002c00000c0000000000000c0000000000006060566635410403 .white true false true false none, ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2ccc0000c00000c0000000000000c0000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(7,6),(7,4),none⟩, ChessDefenseAdvance.packed 0x9ba070b90cc0002c00000c00c00c000000000000000000006060566635410403 .white true false true false (some (7,5)), ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b20cc0000c00000c00c00c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(6,6),(6,4),none⟩, ChessDefenseAdvance.packed 0x9ba070b9c0c0002c00000c000c0c000000000000000000006060566635410403 .white true false true false (some (6,5)), ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2c0c0000c00000c000c0c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,6),(5,4),none⟩, ChessDefenseAdvance.packed 0x9ba070b9cc00002c00000c0000cc000000000000000000006060566635410403 .white true false true false (some (5,5)), ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2cc00000c00000c0000cc000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(0,6),(0,4),none⟩, ChessDefenseAdvance.packed 0x9ba070b9ccc0002000000c00000c000c00000000000000006060566635410403 .white true false true false (some (0,5)), ⟨(1,6),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070b2ccc0000000000c00000c000c00000000000000006060566635410403 .black true false true false none⟩]
theorem clean_c7c6 : InTwo (play p15 ⟨(2,6),(2,5),none⟩) := by
  have pos : play p15 ⟨(2,6),(2,5),none⟩ = q_c7c6 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  apply witnessed (a := ⟨(1,4),(1,6),none⟩) (q := t_c7c6) (sample := ⟨(6,7),(4,6),none⟩)
    rows_c7c6 (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (by decide)
  decide
end ChessCleanCases
