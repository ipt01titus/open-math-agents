import ChessGenevaRule
namespace ChessGenevaCover
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
open ChessRestart ChessPawnChain ChessGenevaKnights ChessGenevaPawns
set_option maxRecDepth 28000
set_option maxHeartbeats 150000000

private def gRow1Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060006000000006660666035412453 .white true true true true (some (6,5))
theorem gRow1 : rowAt ChessGenevaKnights.board g5 ⟨(0,1),(0,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(0,1),(0,3),none⟩) g5 = gRow1Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow4Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000000000606660660635412453 .white true true true true (some (6,5))
theorem gRow4 : rowAt ChessGenevaKnights.board g5 ⟨(1,1),(1,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(1,1),(1,2),none⟩) g5 = gRow4Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow7Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060600000000006660606635412453 .white true true true true (some (6,5))
theorem gRow7 : rowAt ChessGenevaKnights.board g5 ⟨(2,1),(2,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(2,1),(2,3),none⟩) g5 = gRow7Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow10Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000002060000000000006660666635410453 .white true true true true (some (6,5))
theorem gRow10 : rowAt ChessGenevaKnights.board g5 ⟨(3,0),(6,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(3,0),(6,3),none⟩) g5 = gRow10Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow13Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000066000000000006660066635412453 .white true true true true (some (6,5))
theorem gRow13 : rowAt ChessGenevaKnights.board g5 ⟨(3,1),(3,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(3,1),(3,3),none⟩) g5 = gRow13Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow16Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c004000060000000000006660666635012453 .white true true true true (some (6,5))
theorem gRow16 : rowAt ChessGenevaKnights.board g5 ⟨(5,0),(1,4),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(5,0),(1,4),none⟩) g5 = gRow16Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow19Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000000000006664666635012453 .white true true true true (some (6,5))
theorem gRow19 : rowAt ChessGenevaKnights.board g5 ⟨(5,0),(4,1),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(5,0),(4,1),none⟩) g5 = gRow19Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow22Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000000000006665666630412453 .white true true true true (some (6,5))
theorem gRow22 : rowAt ChessGenevaKnights.board g5 ⟨(6,0),(4,1),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(6,0),(4,1),none⟩) g5 = gRow22Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow25Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000060000006060666635412453 .white true true true true (some (6,5))
theorem gRow25 : rowAt ChessGenevaKnights.board g5 ⟨(6,1),(6,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(6,1),(6,2),none⟩) g5 = gRow25Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow28Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000060060000000000000660666635412453 .white true true true true (some (6,5))
theorem gRow28 : rowAt ChessGenevaKnights.board g5 ⟨(7,1),(7,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(7,1),(7,3),none⟩) g5 = gRow28Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
end ChessGenevaCover
