import ChessGenevaRule
namespace ChessGenevaCover
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
open ChessRestart ChessPawnChain ChessGenevaKnights ChessGenevaPawns
set_option maxRecDepth 28000
set_option maxHeartbeats 150000000

private def gRow2Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000000000056660666635412403 .white true true true true (some (6,5))
theorem gRow2 : rowAt ChessGenevaKnights.board g5 ⟨(1,0),(0,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(1,0),(0,2),none⟩) g5 = gRow2Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow5Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060060000000006660660635412453 .white true true true true (some (6,5))
theorem gRow5 : rowAt ChessGenevaKnights.board g5 ⟨(1,1),(1,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(1,1),(1,3),none⟩) g5 = gRow5Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow8Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000000000006662666635410453 .white true true true true (some (6,5))
theorem gRow8 : rowAt ChessGenevaKnights.board g5 ⟨(3,0),(4,1),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(3,0),(4,1),none⟩) g5 = gRow8Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow11Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000002c0c000000060000000000006660666635410453 .white true true true true (some (6,5))
theorem gRow11 : rowAt ChessGenevaKnights.board g5 ⟨(3,0),(7,4),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(3,0),(7,4),none⟩) g5 = gRow11Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow14Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000000000006661666635402453 .white false true false true (some (6,5))
theorem gRow14 : rowAt ChessGenevaKnights.board g5 ⟨(4,0),(4,1),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(4,0),(4,1),none⟩) g5 = gRow14Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow17Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060400000000006660666635012453 .white true true true true (some (6,5))
theorem gRow17 : rowAt ChessGenevaKnights.board g5 ⟨(5,0),(2,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(5,0),(2,3),none⟩) g5 = gRow17Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow20Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000006000006600666635412453 .white true true true true (some (6,5))
theorem gRow20 : rowAt ChessGenevaKnights.board g5 ⟨(5,1),(5,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(5,1),(5,2),none⟩) g5 = gRow20Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow23Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000005000006660666630412453 .white true true true true (some (6,5))
theorem gRow23 : rowAt ChessGenevaKnights.board g5 ⟨(6,0),(5,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(6,0),(5,2),none⟩) g5 = gRow23Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow26Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000006060000000000006060666635412453 .white true true true true (some (6,5))
theorem gRow26 : rowAt ChessGenevaKnights.board g5 ⟨(6,1),(6,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(6,1),(6,3),none⟩) g5 = gRow26Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
end ChessGenevaCover
