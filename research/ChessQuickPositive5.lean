import ChessCaptureWitness

namespace ChessCleanCases
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessCleanCapture ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessCaptureWitness
private def q_a7a6 := ChessDefenseAdvance.packed 0x9ba070b9ccc00c000000000c000c002000000000000000006060566635410403 .white true false true false none
private def t_a7a6 := ChessDefenseAdvance.packed 0x9ba070b9ccc00c000000000c000c200000000000000000006060566635410403 .black true false true false none
private def rows_a7a6 : List Row := [
  ⟨⟨(3,7),(4,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b9ccc00c000000000c000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b2ccc00c000000000c000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(2,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b9ccc00c000000000c000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b2ccc00c000000000c000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(4,6),none⟩, ChessDefenseAdvance.packed 0x9ba000b9ccc70c000000000c000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2ccc70c000000000c000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(3,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccc00c000000a00c000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2ccc00c000000a00c000c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(3,6),none⟩, ChessDefenseAdvance.packed 0x9ba07009ccc0bc000000000c000c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba07002ccc0bc000000000c000c000000000000000000006060566635410403 .black true false true false none⟩]
theorem clean_a7a6 : InTwo (play p15 ⟨(0,6),(0,5),none⟩) := by
  have pos : play p15 ⟨(0,6),(0,5),none⟩ = q_a7a6 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  apply witnessed (a := ⟨(1,4),(3,4),none⟩) (q := t_a7a6) (sample := ⟨(3,7),(4,7),none⟩)
    rows_a7a6 (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (by decide)
  decide
private def q_e5e4 := ChessDefenseAdvance.packed 0x9ba070b9ccc00c0c0000000000000020000c0000000000006060566635410403 .white true false true false none
private def t_e5e4 := ChessDefenseAdvance.packed 0x9ba070b9ccc00c0c0000000000002000000c0000000000006060566635410403 .black true false true false none
private def rows_e5e4 : List Row := [
  ⟨⟨(3,7),(4,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b9ccc00c0c0000000000002000000c0000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b2ccc00c0c0000000000000000000c0000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(2,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b9ccc00c0c0000000000002000000c0000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b2ccc00c0c0000000000000000000c0000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(4,6),none⟩, ChessDefenseAdvance.packed 0x9ba000b9ccc70c0c0000000000002000000c0000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2ccc70c0c0000000000000000000c0000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(3,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b9ccc00c0c0000a00000002000000c0000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2ccc00c0c0000a00000000000000c0000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(3,6),none⟩, ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c0000000000002000000c0000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba07002ccc0bc0c0000000000000000000c0000000000006060566635410403 .black true false true false none⟩]
theorem clean_e5e4 : InTwo (play p15 ⟨(4,4),(4,3),none⟩) := by
  have pos : play p15 ⟨(4,4),(4,3),none⟩ = q_e5e4 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  apply witnessed (a := ⟨(1,4),(3,4),none⟩) (q := t_e5e4) (sample := ⟨(3,7),(4,7),none⟩)
    rows_e5e4 (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (by decide)
  decide
private def q_h7h5 := ChessDefenseAdvance.packed 0x9ba070b90cc00c0c00000000c00c002000000000000000006060566635410403 .white true false true false (some (7,5))
private def t_h7h5 := ChessDefenseAdvance.packed 0x9ba070b90cc00c0c00000000c00c200000000000000000006060566635410403 .black true false true false none
private def rows_h7h5 : List Row := [
  ⟨⟨(3,7),(4,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b90cc00c0c00000000c00c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b20cc00c0c00000000c00c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(2,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b90cc00c0c00000000c00c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b20cc00c0c00000000c00c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(4,6),none⟩, ChessDefenseAdvance.packed 0x9ba000b90cc70c0c00000000c00c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b20cc70c0c00000000c00c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(3,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b90cc00c0c0000a000c00c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b20cc00c0c0000a000c00c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(3,6),none⟩, ChessDefenseAdvance.packed 0x9ba070090cc0bc0c00000000c00c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba070020cc0bc0c00000000c00c000000000000000000006060566635410403 .black true false true false none⟩]
theorem clean_h7h5 : InTwo (play p15 ⟨(7,6),(7,4),none⟩) := by
  have pos : play p15 ⟨(7,6),(7,4),none⟩ = q_h7h5 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  apply witnessed (a := ⟨(1,4),(3,4),none⟩) (q := t_h7h5) (sample := ⟨(3,7),(4,7),none⟩)
    rows_h7h5 (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (by decide)
  decide
private def q_g7g5 := ChessDefenseAdvance.packed 0x9ba070b9c0c00c0c000000000c0c002000000000000000006060566635410403 .white true false true false (some (6,5))
private def t_g7g5 := ChessDefenseAdvance.packed 0x9ba070b9c0c00c0c000000000c0c200000000000000000006060566635410403 .black true false true false none
private def rows_g7g5 : List Row := [
  ⟨⟨(3,7),(4,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b9c0c00c0c000000000c0c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba700b2c0c00c0c000000000c0c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(2,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b9c0c00c0c000000000c0c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba007b2c0c00c0c000000000c0c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(3,7),(4,6),none⟩, ChessDefenseAdvance.packed 0x9ba000b9c0c70c0c000000000c0c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba000b2c0c70c0c000000000c0c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(5,7),(3,5),none⟩, ChessDefenseAdvance.packed 0x9b0070b9c0c00c0c0000a0000c0c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9b0070b2c0c00c0c0000a0000c0c000000000000000000006060566635410403 .black true false true false none⟩,
  ⟨⟨(1,7),(3,6),none⟩, ChessDefenseAdvance.packed 0x9ba07009c0c0bc0c000000000c0c200000000000000000006060566635410403 .white true false true false none, ⟨(3,4),(0,7),none⟩, ChessDefenseAdvance.packed 0x9ba07002c0c0bc0c000000000c0c000000000000000000006060566635410403 .black true false true false none⟩]
theorem clean_g7g5 : InTwo (play p15 ⟨(6,6),(6,4),none⟩) := by
  have pos : play p15 ⟨(6,6),(6,4),none⟩ = q_g7g5 := ChessSafetyGraph.posEq_sound (by decide)
  rw [pos]
  apply witnessed (a := ⟨(1,4),(3,4),none⟩) (q := t_g7g5) (sample := ⟨(3,7),(4,7),none⟩)
    rows_g7g5 (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (by decide)
  decide
end ChessCleanCases
