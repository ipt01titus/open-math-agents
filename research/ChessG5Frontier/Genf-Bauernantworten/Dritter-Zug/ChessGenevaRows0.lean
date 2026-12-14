import ChessGenevaRule
namespace ChessGenevaCover
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
open ChessRestart ChessPawnChain ChessGenevaKnights ChessGenevaPawns
set_option maxRecDepth 28000
set_option maxHeartbeats 150000000

private def cRow0Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000000000066660666035412453 .white true true true true (some (2,5))
theorem cRow0 : rowAt ChessGenevaKnights.board c5 ⟨(0,1),(0,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(0,1),(0,2),none⟩) c5 = cRow0Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow3Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000000005006660666635412403 .white true true true true (some (2,5))
theorem cRow3 : rowAt ChessGenevaKnights.board c5 ⟨(1,0),(2,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(1,0),(2,2),none⟩) c5 = cRow3Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow6Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000000006006660606635412453 .white true true true true (some (2,5))
theorem cRow6 : rowAt ChessGenevaKnights.board c5 ⟨(2,1),(2,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(2,1),(2,2),none⟩) c5 = cRow6Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow9Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000002000006660666635410453 .white true true true true (some (2,5))
theorem cRow9 : rowAt ChessGenevaKnights.board c5 ⟨(3,0),(5,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(3,0),(5,2),none⟩) c5 = cRow9Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow12Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000000060006660066635412453 .white true true true true (some (2,5))
theorem cRow12 : rowAt ChessGenevaKnights.board c5 ⟨(3,1),(3,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(3,1),(3,2),none⟩) c5 = cRow12Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow15Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000004000c0c0000060000000000006660666635012453 .white true true true true (some (2,5))
theorem cRow15 : rowAt ChessGenevaKnights.board c5 ⟨(5,0),(0,5),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(5,0),(0,5),none⟩) c5 = cRow15Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow18Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000000040006660666635012453 .white true true true true (some (2,5))
theorem cRow18 : rowAt ChessGenevaKnights.board c5 ⟨(5,0),(3,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(5,0),(3,2),none⟩) c5 = cRow18Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow21Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000660000000000006600666635412453 .white true true true true (some (2,5))
theorem cRow21 : rowAt ChessGenevaKnights.board c5 ⟨(5,1),(5,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(5,1),(5,3),none⟩) c5 = cRow21Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow24Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000500000006660666630412453 .white true true true true (some (2,5))
theorem cRow24 : rowAt ChessGenevaKnights.board c5 ⟨(6,0),(7,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(6,0),(7,2),none⟩) c5 = cRow24Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow27Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000600000000660666635412453 .white true true true true (some (2,5))
theorem cRow27 : rowAt ChessGenevaKnights.board c5 ⟨(7,1),(7,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(7,1),(7,2),none⟩) c5 = cRow27Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
end ChessGenevaCover
