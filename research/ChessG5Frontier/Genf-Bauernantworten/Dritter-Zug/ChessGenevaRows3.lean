import ChessGenevaRule
namespace ChessGenevaCover
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
open ChessRestart ChessPawnChain ChessGenevaKnights ChessGenevaPawns
set_option maxRecDepth 28000
set_option maxHeartbeats 150000000

private def gRow0Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000000000066660666035412453 .white true true true true (some (6,5))
theorem gRow0 : rowAt ChessGenevaKnights.board g5 ⟨(0,1),(0,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(0,1),(0,2),none⟩) g5 = gRow0Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow3Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000000005006660666635412403 .white true true true true (some (6,5))
theorem gRow3 : rowAt ChessGenevaKnights.board g5 ⟨(1,0),(2,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(1,0),(2,2),none⟩) g5 = gRow3Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow6Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000000006006660606635412453 .white true true true true (some (6,5))
theorem gRow6 : rowAt ChessGenevaKnights.board g5 ⟨(2,1),(2,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(2,1),(2,2),none⟩) g5 = gRow6Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow9Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000002000006660666635410453 .white true true true true (some (6,5))
theorem gRow9 : rowAt ChessGenevaKnights.board g5 ⟨(3,0),(5,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(3,0),(5,2),none⟩) g5 = gRow9Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow12Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000000060006660066635412453 .white true true true true (some (6,5))
theorem gRow12 : rowAt ChessGenevaKnights.board g5 ⟨(3,1),(3,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(3,1),(3,2),none⟩) g5 = gRow12Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow15Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000040c0c000000060000000000006660666635012453 .white true true true true (some (6,5))
theorem gRow15 : rowAt ChessGenevaKnights.board g5 ⟨(5,0),(0,5),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(5,0),(0,5),none⟩) g5 = gRow15Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow18Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000000040006660666635012453 .white true true true true (some (6,5))
theorem gRow18 : rowAt ChessGenevaKnights.board g5 ⟨(5,0),(3,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(5,0),(3,2),none⟩) g5 = gRow18Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow21Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000660000000000006600666635412453 .white true true true true (some (6,5))
theorem gRow21 : rowAt ChessGenevaKnights.board g5 ⟨(5,1),(5,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(5,1),(5,3),none⟩) g5 = gRow21Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow24Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000500000006660666630412453 .white true true true true (some (6,5))
theorem gRow24 : rowAt ChessGenevaKnights.board g5 ⟨(6,0),(7,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(6,0),(7,2),none⟩) g5 = gRow24Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def gRow27Board := ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000000c0c000000060000600000000660666635412453 .white true true true true (some (6,5))
theorem gRow27 : rowAt ChessGenevaKnights.board g5 ⟨(7,1),(7,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(7,1),(7,2),none⟩) g5 = gRow27Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
end ChessGenevaCover
