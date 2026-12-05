import ChessTalRemaining
import ChessTalTacticHistory
namespace ChessTalFrontier
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessTalKristiansen ChessSparseCandidates ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
abbrev Triple := Move × Move × Move
def known : List Triple := [(⟨(2,1),(2,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(6,0),(5,0),none⟩),
  (⟨(2,1),(2,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(6,2),(4,3),none⟩),
  (⟨(2,1),(2,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(6,2),(7,0),none⟩),
  (⟨(2,1),(2,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(6,2),(7,4),none⟩),
  (⟨(5,4),(2,7),none⟩,⟨(0,7),(2,7),none⟩,⟨(6,0),(5,0),none⟩),
  (⟨(5,4),(2,7),none⟩,⟨(0,7),(2,7),none⟩,⟨(6,0),(7,0),none⟩),
  (⟨(5,4),(2,7),none⟩,⟨(0,7),(2,7),none⟩,⟨(6,2),(7,4),none⟩),
  (⟨(5,4),(2,7),none⟩,⟨(0,7),(2,7),none⟩,⟨(6,5),(5,7),none⟩),
  (⟨(5,4),(2,7),none⟩,⟨(0,7),(2,7),none⟩,⟨(6,5),(7,7),none⟩),
  (⟨(5,4),(3,2),none⟩,⟨(3,3),(3,2),none⟩,⟨(6,2),(7,4),none⟩),
  (⟨(5,4),(3,4),none⟩,⟨(1,6),(3,4),none⟩,⟨(6,0),(5,0),none⟩),
  (⟨(5,4),(3,4),none⟩,⟨(1,6),(3,4),none⟩,⟨(6,0),(7,0),none⟩),
  (⟨(5,4),(3,4),none⟩,⟨(1,6),(3,4),none⟩,⟨(6,2),(7,4),none⟩),
  (⟨(5,4),(3,4),none⟩,⟨(1,6),(3,4),none⟩,⟨(6,5),(5,7),none⟩),
  (⟨(5,4),(4,4),none⟩,⟨(6,6),(4,4),none⟩,⟨(6,0),(5,0),none⟩),
  (⟨(5,4),(4,4),none⟩,⟨(6,6),(4,4),none⟩,⟨(6,0),(7,0),none⟩),
  (⟨(5,4),(4,4),none⟩,⟨(6,6),(4,4),none⟩,⟨(6,2),(7,4),none⟩),
  (⟨(5,4),(4,4),none⟩,⟨(6,6),(4,4),none⟩,⟨(6,5),(5,7),none⟩),
  (⟨(5,4),(4,4),none⟩,⟨(6,6),(4,4),none⟩,⟨(7,1),(7,2),none⟩),
  (⟨(5,4),(4,4),none⟩,⟨(6,6),(4,4),none⟩,⟨(7,1),(7,3),none⟩),
  (⟨(5,4),(5,5),none⟩,⟨(6,6),(5,5),none⟩,⟨(6,0),(5,0),none⟩),
  (⟨(5,4),(5,5),none⟩,⟨(6,6),(5,5),none⟩,⟨(6,0),(7,0),none⟩),
  (⟨(5,4),(5,5),none⟩,⟨(6,6),(5,5),none⟩,⟨(6,2),(7,4),none⟩),
  (⟨(5,4),(5,6),none⟩,⟨(6,7),(7,6),none⟩,⟨(6,0),(5,0),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(0,1),(0,2),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(0,1),(0,3),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(2,1),(2,2),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(2,1),(2,3),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,0),(5,0),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,0),(7,0),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,2),(4,1),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,2),(4,3),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,2),(5,0),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,2),(5,4),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,2),(7,0),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,2),(7,4),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,5),(4,4),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,5),(4,6),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,5),(5,3),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,5),(7,3),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,5),(7,7),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(7,1),(7,2),none⟩),
  (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(7,1),(7,3),none⟩),
  (⟨(5,4),(6,3),none⟩,⟨(3,3),(6,3),none⟩,⟨(6,0),(5,0),none⟩),
  (⟨(5,4),(6,3),none⟩,⟨(3,3),(6,3),none⟩,⟨(6,2),(7,4),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(0,1),(0,2),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(0,1),(0,3),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(2,1),(2,3),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(4,3),(2,4),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(4,3),(3,5),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(4,3),(6,4),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(5,4),(0,4),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(5,4),(2,4),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(5,4),(4,4),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(5,4),(6,4),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(5,4),(7,2),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(6,0),(5,0),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(6,0),(7,0),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(6,1),(6,2),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(6,1),(6,3),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(6,5),(5,7),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(6,5),(7,3),none⟩),
  (⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(6,5),(7,7),none⟩),
  (⟨(6,5),(4,6),none⟩,⟨(3,4),(4,6),none⟩,⟨(5,4),(5,7),none⟩),
  (⟨(6,5),(4,6),none⟩,⟨(3,4),(4,6),none⟩,⟨(6,0),(5,0),none⟩)]
structure Row where
  first : Move
  response : Move
  position : Position
  won : List Move
  rest : List Move
private def row0 : Row := ⟨⟨(0,1),(0,2),none⟩,⟨(3,3),(0,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0050000066630060001000008 .white false false false false none,[],[⟨(5,1),(5,0),none⟩,⟨(6,2),(5,0),none⟩]⟩
private def row1 : Row := ⟨⟨(0,1),(0,3),none⟩,⟨(3,3),(0,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c6050000006630060001000008 .white false false false false none,[],[⟨(5,1),(5,0),none⟩,⟨(6,2),(5,0),none⟩]⟩
private def row2 : Row := ⟨⟨(2,1),(2,2),none⟩,⟨(3,3),(5,5),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac058000000c20b000000000c0050006006630000601000000 .white false false false false none,[],[⟨(0,1),(0,2),none⟩,⟨(0,1),(0,3),none⟩,⟨(2,2),(1,3),none⟩,⟨(2,2),(2,3),none⟩,⟨(5,1),(1,1),none⟩,⟨(5,1),(2,1),none⟩,⟨(5,1),(3,1),none⟩,⟨(5,1),(4,1),none⟩,⟨(5,1),(5,0),none⟩,⟨(5,1),(5,2),none⟩,⟨(5,1),(5,3),none⟩,⟨(5,4),(1,0),none⟩,⟨(5,4),(2,1),none⟩,⟨(5,4),(2,7),none⟩,⟨(5,4),(3,2),none⟩,⟨(5,4),(3,4),none⟩,⟨(5,4),(3,6),none⟩,⟨(5,4),(4,3),none⟩,⟨(5,4),(4,4),none⟩,⟨(5,4),(4,5),none⟩,⟨(5,4),(5,2),none⟩,⟨(5,4),(5,3),none⟩,⟨(5,4),(5,5),none⟩,⟨(5,4),(6,3),none⟩,⟨(5,4),(6,4),none⟩,⟨(5,4),(7,2),none⟩,⟨(6,0),(5,0),none⟩,⟨(6,0),(7,0),none⟩,⟨(6,2),(4,1),none⟩,⟨(6,2),(4,3),none⟩,⟨(6,2),(5,0),none⟩,⟨(6,2),(7,0),none⟩,⟨(6,2),(7,4),none⟩,⟨(6,5),(4,4),none⟩,⟨(6,5),(4,6),none⟩,⟨(6,5),(5,3),none⟩,⟨(6,5),(5,7),none⟩,⟨(6,5),(7,3),none⟩,⟨(6,5),(7,7),none⟩,⟨(7,1),(7,2),none⟩,⟨(7,1),(7,3),none⟩]⟩
private def row3 : Row := ⟨⟨(2,1),(2,3),none⟩,⟨(3,4),(5,3),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b086c0050000006630000601000000 .white false false false false none,[⟨(6,0),(5,0),none⟩,⟨(6,2),(4,3),none⟩,⟨(6,2),(7,0),none⟩,⟨(6,2),(7,4),none⟩],[⟨(0,1),(0,2),none⟩,⟨(0,1),(0,3),none⟩,⟨(2,3),(2,4),none⟩,⟨(5,4),(0,4),none⟩,⟨(5,4),(1,0),none⟩,⟨(5,4),(1,4),none⟩,⟨(5,4),(2,1),none⟩,⟨(5,4),(2,4),none⟩,⟨(5,4),(2,7),none⟩,⟨(5,4),(3,2),none⟩,⟨(5,4),(3,4),none⟩,⟨(5,4),(3,6),none⟩,⟨(5,4),(4,3),none⟩,⟨(5,4),(4,4),none⟩,⟨(5,4),(4,5),none⟩,⟨(5,4),(5,3),none⟩,⟨(5,4),(5,5),none⟩,⟨(5,4),(5,6),none⟩,⟨(5,4),(5,7),none⟩,⟨(5,4),(6,3),none⟩,⟨(5,4),(6,4),none⟩,⟨(5,4),(7,2),none⟩,⟨(6,0),(7,0),none⟩,⟨(6,2),(4,1),none⟩,⟨(6,2),(5,0),none⟩,⟨(6,5),(4,4),none⟩,⟨(6,5),(4,6),none⟩,⟨(6,5),(5,3),none⟩,⟨(6,5),(5,7),none⟩,⟨(6,5),(7,3),none⟩,⟨(6,5),(7,7),none⟩,⟨(7,1),(7,2),none⟩,⟨(7,1),(7,3),none⟩]⟩
private def row4 : Row := ⟨⟨(5,4),(2,7),none⟩,⟨(0,7),(2,7),none⟩,ChessDefenseAdvance.packed 0x70009000a0c00ac050000000c00b000000080c0050000006630060601000000 .white false false false false none,[⟨(6,0),(5,0),none⟩,⟨(6,0),(7,0),none⟩,⟨(6,2),(7,4),none⟩,⟨(6,5),(5,7),none⟩,⟨(6,5),(7,7),none⟩],[⟨(0,1),(0,2),none⟩,⟨(0,1),(0,3),none⟩,⟨(2,1),(2,2),none⟩,⟨(2,1),(2,3),none⟩,⟨(6,2),(4,1),none⟩,⟨(6,2),(4,3),none⟩,⟨(6,2),(5,0),none⟩,⟨(6,2),(5,4),none⟩,⟨(6,2),(7,0),none⟩,⟨(6,5),(4,4),none⟩,⟨(6,5),(4,6),none⟩,⟨(6,5),(5,3),none⟩,⟨(6,5),(7,3),none⟩,⟨(7,1),(7,2),none⟩,⟨(7,1),(7,3),none⟩]⟩
private def row5 : Row := ⟨⟨(5,4),(3,2),none⟩,⟨(3,3),(3,2),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000000c0050080006630060601000000 .white false false false false none,[⟨(6,2),(7,4),none⟩],[⟨(0,1),(0,2),none⟩,⟨(0,1),(0,3),none⟩,⟨(2,1),(2,2),none⟩,⟨(2,1),(2,3),none⟩,⟨(2,1),(3,2),none⟩,⟨(5,1),(3,1),none⟩,⟨(5,1),(4,1),none⟩,⟨(5,1),(5,0),none⟩,⟨(5,1),(5,2),none⟩,⟨(5,1),(5,3),none⟩,⟨(5,1),(5,4),none⟩,⟨(5,1),(5,5),none⟩,⟨(5,1),(5,6),none⟩,⟨(5,1),(5,7),none⟩,⟨(6,0),(7,0),none⟩,⟨(6,2),(4,1),none⟩,⟨(6,2),(4,3),none⟩,⟨(6,2),(5,0),none⟩,⟨(6,2),(5,4),none⟩,⟨(6,2),(7,0),none⟩,⟨(6,5),(4,4),none⟩,⟨(6,5),(4,6),none⟩,⟨(6,5),(5,3),none⟩,⟨(6,5),(5,7),none⟩,⟨(6,5),(7,3),none⟩,⟨(6,5),(7,7),none⟩,⟨(7,1),(7,2),none⟩,⟨(7,1),(7,3),none⟩]⟩
private def row6 : Row := ⟨⟨(5,4),(3,4),none⟩,⟨(1,6),(3,4),none⟩,ChessDefenseAdvance.packed 0x70000090a0c000c050000000c00a000000080c0050000006630060601000000 .white false false false false none,[⟨(6,0),(5,0),none⟩,⟨(6,0),(7,0),none⟩,⟨(6,2),(7,4),none⟩,⟨(6,5),(5,7),none⟩],[⟨(0,1),(0,2),none⟩,⟨(0,1),(0,3),none⟩,⟨(2,1),(2,2),none⟩,⟨(2,1),(2,3),none⟩,⟨(6,2),(4,1),none⟩,⟨(6,2),(4,3),none⟩,⟨(6,2),(5,0),none⟩,⟨(6,2),(5,4),none⟩,⟨(6,2),(7,0),none⟩,⟨(6,5),(4,4),none⟩,⟨(6,5),(4,6),none⟩,⟨(6,5),(5,3),none⟩,⟨(6,5),(7,3),none⟩,⟨(6,5),(7,7),none⟩,⟨(7,1),(7,2),none⟩,⟨(7,1),(7,3),none⟩]⟩
private def row7 : Row := ⟨⟨(5,4),(3,6),none⟩,⟨(3,3),(0,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c20ac050000000c00b000000000c0050000006630060601000008 .white false false false false none,[],[⟨(5,1),(5,0),none⟩,⟨(6,2),(5,0),none⟩]⟩
private def row8 : Row := ⟨⟨(5,4),(4,3),none⟩,⟨(3,3),(0,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000200c0050000006630060601000008 .white false false false false none,[],[⟨(4,3),(4,0),none⟩,⟨(5,1),(5,0),none⟩,⟨(6,2),(5,0),none⟩]⟩
private def row9 : Row := ⟨⟨(5,4),(4,4),none⟩,⟨(6,6),(4,4),none⟩,ChessDefenseAdvance.packed 0x7000009000c00ac050000000c0ab000000080c0050000006630060601000000 .white false false false false none,[⟨(6,0),(5,0),none⟩,⟨(6,0),(7,0),none⟩,⟨(6,2),(7,4),none⟩,⟨(6,5),(5,7),none⟩,⟨(7,1),(7,2),none⟩,⟨(7,1),(7,3),none⟩],[⟨(0,1),(0,2),none⟩,⟨(0,1),(0,3),none⟩,⟨(2,1),(2,2),none⟩,⟨(2,1),(2,3),none⟩,⟨(6,2),(4,1),none⟩,⟨(6,2),(4,3),none⟩,⟨(6,2),(5,0),none⟩,⟨(6,2),(5,4),none⟩,⟨(6,2),(7,0),none⟩,⟨(6,5),(4,4),none⟩,⟨(6,5),(4,6),none⟩,⟨(6,5),(5,3),none⟩,⟨(6,5),(7,3),none⟩,⟨(6,5),(7,7),none⟩]⟩
private def row10 : Row := ⟨⟨(5,4),(5,2),none⟩,⟨(3,3),(0,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000000c0052000006630060601000008 .white false false false false none,[],[⟨(5,1),(5,0),none⟩,⟨(5,2),(3,0),none⟩,⟨(6,2),(5,0),none⟩]⟩
private def row11 : Row := ⟨⟨(5,4),(5,3),none⟩,⟨(3,3),(3,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000002000c0050000006630060601008000 .white false false false false none,[],[⟨(5,1),(5,0),none⟩,⟨(6,2),(5,0),none⟩]⟩
private def row12 : Row := ⟨⟨(5,4),(5,5),none⟩,⟨(6,6),(5,5),none⟩,ChessDefenseAdvance.packed 0x7000009000c00ac05a000000c00b000000080c0050000006630060601000000 .white false false false false none,[⟨(6,0),(5,0),none⟩,⟨(6,0),(7,0),none⟩,⟨(6,2),(7,4),none⟩],[⟨(0,1),(0,2),none⟩,⟨(0,1),(0,3),none⟩,⟨(2,1),(2,2),none⟩,⟨(2,1),(2,3),none⟩,⟨(6,2),(4,1),none⟩,⟨(6,2),(4,3),none⟩,⟨(6,2),(5,0),none⟩,⟨(6,2),(5,4),none⟩,⟨(6,2),(7,0),none⟩,⟨(6,5),(4,4),none⟩,⟨(6,5),(4,6),none⟩,⟨(6,5),(5,3),none⟩,⟨(6,5),(5,7),none⟩,⟨(6,5),(7,3),none⟩,⟨(6,5),(7,7),none⟩,⟨(7,1),(7,2),none⟩,⟨(7,1),(7,3),none⟩]⟩
private def row13 : Row := ⟨⟨(5,4),(5,6),none⟩,⟨(6,7),(7,6),none⟩,ChessDefenseAdvance.packed 0x97a2c00ac050000000c00b000000080c0050000006630060601000000 .white false false false false none,[⟨(6,0),(5,0),none⟩],[⟨(0,1),(0,2),none⟩,⟨(0,1),(0,3),none⟩,⟨(2,1),(2,2),none⟩,⟨(2,1),(2,3),none⟩,⟨(5,6),(3,4),none⟩,⟨(5,6),(4,5),none⟩,⟨(5,6),(4,6),none⟩,⟨(5,6),(4,7),none⟩,⟨(5,6),(5,2),none⟩,⟨(5,6),(5,3),none⟩,⟨(5,6),(5,4),none⟩,⟨(5,6),(5,5),none⟩,⟨(5,6),(5,7),none⟩,⟨(5,6),(6,6),none⟩,⟨(5,6),(6,7),none⟩,⟨(6,0),(7,0),none⟩,⟨(6,2),(4,1),none⟩,⟨(6,2),(4,3),none⟩,⟨(6,2),(5,0),none⟩,⟨(6,2),(5,4),none⟩,⟨(6,2),(7,0),none⟩,⟨(6,2),(7,4),none⟩,⟨(6,5),(4,4),none⟩,⟨(6,5),(4,6),none⟩,⟨(6,5),(5,3),none⟩,⟨(6,5),(5,7),none⟩,⟨(6,5),(7,3),none⟩,⟨(6,5),(7,7),none⟩,⟨(7,1),(7,2),none⟩,⟨(7,1),(7,3),none⟩]⟩
private def row14 : Row := ⟨⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000080c0050000006630060601000000 .white false false false false none,[⟨(0,1),(0,2),none⟩,⟨(0,1),(0,3),none⟩,⟨(2,1),(2,2),none⟩,⟨(2,1),(2,3),none⟩,⟨(6,0),(5,0),none⟩,⟨(6,0),(7,0),none⟩,⟨(6,2),(4,1),none⟩,⟨(6,2),(4,3),none⟩,⟨(6,2),(5,0),none⟩,⟨(6,2),(5,4),none⟩,⟨(6,2),(7,0),none⟩,⟨(6,2),(7,4),none⟩,⟨(6,5),(4,4),none⟩,⟨(6,5),(4,6),none⟩,⟨(6,5),(5,3),none⟩,⟨(6,5),(7,3),none⟩,⟨(6,5),(7,7),none⟩,⟨(7,1),(7,2),none⟩,⟨(7,1),(7,3),none⟩],[⟨(6,5),(5,7),none⟩]⟩
private def row15 : Row := ⟨⟨(5,4),(6,3),none⟩,⟨(3,3),(6,3),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000080000c0050000006630060601000000 .white false false false false none,[⟨(6,0),(5,0),none⟩,⟨(6,2),(7,4),none⟩],[⟨(0,1),(0,2),none⟩,⟨(0,1),(0,3),none⟩,⟨(2,1),(2,2),none⟩,⟨(2,1),(2,3),none⟩,⟨(5,1),(3,1),none⟩,⟨(5,1),(4,1),none⟩,⟨(5,1),(5,0),none⟩,⟨(5,1),(5,2),none⟩,⟨(5,1),(5,3),none⟩,⟨(5,1),(5,4),none⟩,⟨(5,1),(5,5),none⟩,⟨(5,1),(5,6),none⟩,⟨(5,1),(5,7),none⟩,⟨(6,0),(7,0),none⟩,⟨(6,2),(4,1),none⟩,⟨(6,2),(4,3),none⟩,⟨(6,2),(5,0),none⟩,⟨(6,2),(5,4),none⟩,⟨(6,2),(7,0),none⟩,⟨(6,5),(4,4),none⟩,⟨(6,5),(4,6),none⟩,⟨(6,5),(5,3),none⟩,⟨(6,5),(5,7),none⟩,⟨(6,5),(7,3),none⟩,⟨(6,5),(7,7),none⟩,⟨(7,1),(7,2),none⟩,⟨(7,1),(7,3),none⟩]⟩
private def row16 : Row := ⟨⟨(5,4),(6,4),none⟩,⟨(3,3),(3,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000200b000000000c0050000006630060601008000 .white false false false false none,[],[⟨(5,1),(5,0),none⟩,⟨(6,2),(5,0),none⟩]⟩
private def row17 : Row := ⟨⟨(5,4),(7,2),none⟩,⟨(3,3),(0,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000000c0250000006630060601000008 .white false false false false none,[],[⟨(5,1),(5,0),none⟩,⟨(6,2),(5,0),none⟩]⟩
private def row18 : Row := ⟨⟨(6,0),(7,0),none⟩,⟨(3,3),(5,5),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac058000000c20b000000000c0050000006630060610000000 .white false false false false none,[],[⟨(0,1),(0,2),none⟩,⟨(0,1),(0,3),none⟩,⟨(2,1),(2,2),none⟩,⟨(2,1),(2,3),none⟩,⟨(5,1),(3,1),none⟩,⟨(5,1),(4,1),none⟩,⟨(5,1),(5,0),none⟩,⟨(5,1),(5,2),none⟩,⟨(5,1),(5,3),none⟩,⟨(5,4),(2,7),none⟩,⟨(5,4),(3,2),none⟩,⟨(5,4),(3,4),none⟩,⟨(5,4),(3,6),none⟩,⟨(5,4),(4,3),none⟩,⟨(5,4),(4,4),none⟩,⟨(5,4),(4,5),none⟩,⟨(5,4),(5,2),none⟩,⟨(5,4),(5,3),none⟩,⟨(5,4),(5,5),none⟩,⟨(5,4),(6,3),none⟩,⟨(5,4),(6,4),none⟩,⟨(5,4),(7,2),none⟩,⟨(6,2),(4,1),none⟩,⟨(6,2),(4,3),none⟩,⟨(6,2),(5,0),none⟩,⟨(6,2),(7,4),none⟩,⟨(6,5),(4,4),none⟩,⟨(6,5),(4,6),none⟩,⟨(6,5),(5,3),none⟩,⟨(6,5),(5,7),none⟩,⟨(6,5),(7,3),none⟩,⟨(6,5),(7,7),none⟩,⟨(7,0),(6,0),none⟩,⟨(7,1),(7,2),none⟩,⟨(7,1),(7,3),none⟩]⟩
private def row19 : Row := ⟨⟨(6,2),(4,1),none⟩,⟨(3,3),(3,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0000000006635060601008000 .white false false false false none,[],[⟨(5,1),(5,0),none⟩]⟩
private def row20 : Row := ⟨⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b580c0000000006630060601000000 .white false false false false none,[⟨(0,1),(0,2),none⟩,⟨(0,1),(0,3),none⟩,⟨(2,1),(2,3),none⟩,⟨(4,3),(2,4),none⟩,⟨(4,3),(3,5),none⟩,⟨(4,3),(6,4),none⟩,⟨(5,4),(0,4),none⟩,⟨(5,4),(2,4),none⟩,⟨(5,4),(4,4),none⟩,⟨(5,4),(6,4),none⟩,⟨(5,4),(7,2),none⟩,⟨(6,0),(5,0),none⟩,⟨(6,0),(7,0),none⟩,⟨(6,1),(6,2),none⟩,⟨(6,1),(6,3),none⟩,⟨(6,5),(5,7),none⟩,⟨(6,5),(7,3),none⟩,⟨(6,5),(7,7),none⟩],[⟨(2,1),(2,2),none⟩,⟨(4,3),(2,2),none⟩,⟨(4,3),(3,1),none⟩,⟨(4,3),(5,5),none⟩,⟨(4,3),(6,2),none⟩,⟨(5,4),(1,4),none⟩,⟨(5,4),(2,7),none⟩,⟨(5,4),(3,4),none⟩,⟨(5,4),(3,6),none⟩,⟨(5,4),(4,5),none⟩,⟨(5,4),(5,3),none⟩,⟨(5,4),(5,5),none⟩,⟨(5,4),(5,6),none⟩,⟨(5,4),(5,7),none⟩,⟨(5,4),(6,3),none⟩,⟨(6,5),(4,4),none⟩,⟨(6,5),(4,6),none⟩,⟨(6,5),(5,3),none⟩,⟨(7,1),(7,2),none⟩,⟨(7,1),(7,3),none⟩]⟩
private def row21 : Row := ⟨⟨(6,2),(5,0),none⟩,⟨(3,3),(5,5),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac058000000c20b000000000c0000000006630060601500000 .white false false false false none,[],[⟨(0,1),(0,2),none⟩,⟨(0,1),(0,3),none⟩,⟨(2,1),(2,2),none⟩,⟨(2,1),(2,3),none⟩,⟨(5,0),(3,1),none⟩,⟨(5,0),(4,2),none⟩,⟨(5,0),(6,2),none⟩,⟨(5,1),(3,1),none⟩,⟨(5,1),(4,1),none⟩,⟨(5,1),(5,2),none⟩,⟨(5,1),(5,3),none⟩,⟨(5,4),(2,7),none⟩,⟨(5,4),(3,2),none⟩,⟨(5,4),(3,4),none⟩,⟨(5,4),(3,6),none⟩,⟨(5,4),(4,3),none⟩,⟨(5,4),(4,4),none⟩,⟨(5,4),(4,5),none⟩,⟨(5,4),(5,2),none⟩,⟨(5,4),(5,3),none⟩,⟨(5,4),(5,5),none⟩,⟨(5,4),(6,3),none⟩,⟨(5,4),(6,4),none⟩,⟨(5,4),(7,2),none⟩,⟨(6,0),(7,0),none⟩,⟨(6,1),(6,2),none⟩,⟨(6,1),(6,3),none⟩,⟨(6,5),(4,4),none⟩,⟨(6,5),(4,6),none⟩,⟨(6,5),(5,3),none⟩,⟨(6,5),(5,7),none⟩,⟨(6,5),(7,3),none⟩,⟨(6,5),(7,7),none⟩,⟨(7,1),(7,2),none⟩,⟨(7,1),(7,3),none⟩]⟩
private def row22 : Row := ⟨⟨(6,2),(7,0),none⟩,⟨(3,3),(3,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0000000006630060651008000 .white false false false false none,[],[⟨(5,1),(5,0),none⟩]⟩
private def row23 : Row := ⟨⟨(6,2),(7,4),none⟩,⟨(3,3),(0,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000005c20b000000000c0000000006630060601000008 .white false false false false none,[],[⟨(5,1),(5,0),none⟩]⟩
private def row24 : Row := ⟨⟨(6,5),(4,4),none⟩,⟨(3,3),(0,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac000000000c25b000000000c0050000006630060601000008 .white false false false false none,[],[⟨(5,1),(5,0),none⟩,⟨(6,2),(5,0),none⟩]⟩
private def row25 : Row := ⟨⟨(6,5),(4,6),none⟩,⟨(3,4),(4,6),none⟩,ChessDefenseAdvance.packed 0x70000090a0b00ac000000000c200000000080c0050000006630060601000000 .white false false false false none,[⟨(5,4),(5,7),none⟩,⟨(6,0),(5,0),none⟩],[⟨(0,1),(0,2),none⟩,⟨(0,1),(0,3),none⟩,⟨(2,1),(2,2),none⟩,⟨(2,1),(2,3),none⟩,⟨(5,4),(0,4),none⟩,⟨(5,4),(1,4),none⟩,⟨(5,4),(2,4),none⟩,⟨(5,4),(2,7),none⟩,⟨(5,4),(3,2),none⟩,⟨(5,4),(3,4),none⟩,⟨(5,4),(3,6),none⟩,⟨(5,4),(4,3),none⟩,⟨(5,4),(4,4),none⟩,⟨(5,4),(4,5),none⟩,⟨(5,4),(5,2),none⟩,⟨(5,4),(5,3),none⟩,⟨(5,4),(5,5),none⟩,⟨(5,4),(5,6),none⟩,⟨(5,4),(6,3),none⟩,⟨(5,4),(6,4),none⟩,⟨(5,4),(6,5),none⟩,⟨(5,4),(7,2),none⟩,⟨(5,4),(7,6),none⟩,⟨(6,0),(7,0),none⟩,⟨(6,2),(4,1),none⟩,⟨(6,2),(4,3),none⟩,⟨(6,2),(5,0),none⟩,⟨(6,2),(7,0),none⟩,⟨(6,2),(7,4),none⟩,⟨(7,1),(7,2),none⟩,⟨(7,1),(7,3),none⟩]⟩
private def row26 : Row := ⟨⟨(6,5),(5,3),none⟩,⟨(3,3),(3,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac000000000c20b000005000c0050000006630060601008000 .white false false false false none,[],[⟨(5,1),(5,0),none⟩,⟨(6,2),(5,0),none⟩]⟩
private def row27 : Row := ⟨⟨(6,5),(5,7),none⟩,⟨(3,3),(3,0),none⟩,ChessDefenseAdvance.packed 0x75000090a0c00ac000000000c20b000000000c0050000006630060601008000 .white false false false false none,[],[⟨(5,1),(5,0),none⟩,⟨(6,2),(5,0),none⟩]⟩
private def row28 : Row := ⟨⟨(6,5),(7,3),none⟩,⟨(3,3),(3,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac000000000c20b000500000c0050000006630060601008000 .white false false false false none,[],[⟨(5,1),(5,0),none⟩,⟨(6,2),(5,0),none⟩]⟩
private def row29 : Row := ⟨⟨(6,5),(7,7),none⟩,⟨(3,3),(0,0),none⟩,ChessDefenseAdvance.packed 0x570000090a0c00ac000000000c20b000000000c0050000006630060601000008 .white false false false false none,[],[⟨(5,1),(5,0),none⟩,⟨(6,2),(5,0),none⟩]⟩
private def row30 : Row := ⟨⟨(7,1),(7,2),none⟩,⟨(3,3),(0,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0650000000630060601000008 .white false false false false none,[],[⟨(5,1),(5,0),none⟩,⟨(6,0),(7,1),none⟩,⟨(6,2),(5,0),none⟩]⟩
private def row31 : Row := ⟨⟨(7,1),(7,3),none⟩,⟨(3,3),(0,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000600000c0050000000630060601000008 .white false false false false none,[],[⟨(5,1),(5,0),none⟩,⟨(6,0),(7,1),none⟩,⟨(6,2),(5,0),none⟩]⟩
def rows : List Row := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31]

def turnGame (r : Row) := (g58.next r.first).next r.response
def test (r : Row) := decide (Legal g58.pos r.first) && decide (Legal (g58.next r.first).pos r.response) &&
  posEq (turnGame r).pos r.position && decide (r.position.turn = .white) &&
  let answers := r.won ++ r.rest
  decide answers.Nodup && answers.all (fun m => decide (Legal r.position m)) &&
    allLegal r.position answers.contains && r.won.all (fun m => known.contains (r.first,r.response,m))

theorem counts : rows.length = 32 ∧ (rows.map Row.first).Nodup ∧ known.Nodup ∧ known.length = 65 ∧
    (rows.map (fun r => r.won.length)).sum = 65 ∧ (rows.map (fun r => r.rest.length)).sum = 380 := by decide +kernel
theorem covers : (rows.map Row.first) = ChessTalRemaining.remaining := by decide +kernel

private theorem pass0 : test row0 = true := by decide +kernel
private theorem pass1 : test row1 = true := by decide +kernel
private theorem pass2 : test row2 = true := by decide +kernel
private theorem pass3 : test row3 = true := by decide +kernel
private theorem pass4 : test row4 = true := by decide +kernel
private theorem pass5 : test row5 = true := by decide +kernel
private theorem pass6 : test row6 = true := by decide +kernel
private theorem pass7 : test row7 = true := by decide +kernel
private theorem pass8 : test row8 = true := by decide +kernel
private theorem pass9 : test row9 = true := by decide +kernel
private theorem pass10 : test row10 = true := by decide +kernel
private theorem pass11 : test row11 = true := by decide +kernel
private theorem pass12 : test row12 = true := by decide +kernel
private theorem pass13 : test row13 = true := by decide +kernel
private theorem pass14 : test row14 = true := by decide +kernel
private theorem pass15 : test row15 = true := by decide +kernel
private theorem pass16 : test row16 = true := by decide +kernel
private theorem pass17 : test row17 = true := by decide +kernel
private theorem pass18 : test row18 = true := by decide +kernel
private theorem pass19 : test row19 = true := by decide +kernel
private theorem pass20 : test row20 = true := by decide +kernel
private theorem pass21 : test row21 = true := by decide +kernel
private theorem pass22 : test row22 = true := by decide +kernel
private theorem pass23 : test row23 = true := by decide +kernel
private theorem pass24 : test row24 = true := by decide +kernel
private theorem pass25 : test row25 = true := by decide +kernel
private theorem pass26 : test row26 = true := by decide +kernel
private theorem pass27 : test row27 = true := by decide +kernel
private theorem pass28 : test row28 = true := by decide +kernel
private theorem pass29 : test row29 = true := by decide +kernel
private theorem pass30 : test row30 = true := by decide +kernel
private theorem pass31 : test row31 = true := by decide +kernel
theorem valid (r : Row) (mem : r ∈ rows) : test r = true := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18
  · exact pass19
  · exact pass20
  · exact pass21
  · exact pass22
  · exact pass23
  · exact pass24
  · exact pass25
  · exact pass26
  · exact pass27
  · exact pass28
  · exact pass29
  · exact pass30
  · exact pass31
end ChessTalFrontier
