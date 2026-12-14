import ChessGenevaRule
namespace ChessGenevaCover
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
open ChessRestart ChessPawnChain ChessGenevaKnights ChessGenevaPawns
set_option maxRecDepth 28000
set_option maxHeartbeats 150000000

private def cRow2Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000000000056660666635412403 .white true true true true (some (2,5))
theorem cRow2 : rowAt ChessGenevaKnights.board c5 ⟨(1,0),(0,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(1,0),(0,2),none⟩) c5 = cRow2Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow5Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060060000000006660660635412453 .white true true true true (some (2,5))
theorem cRow5 : rowAt ChessGenevaKnights.board c5 ⟨(1,1),(1,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(1,1),(1,3),none⟩) c5 = cRow5Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow8Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000000000006662666635410453 .white true true true true (some (2,5))
theorem cRow8 : rowAt ChessGenevaKnights.board c5 ⟨(3,0),(4,1),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(3,0),(4,1),none⟩) c5 = cRow8Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow11Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000200c0c0000060000000000006660666635410453 .white true true true true (some (2,5))
theorem cRow11 : rowAt ChessGenevaKnights.board c5 ⟨(3,0),(7,4),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(3,0),(7,4),none⟩) c5 = cRow11Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow14Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000000000006661666635402453 .white false true false true (some (2,5))
theorem cRow14 : rowAt ChessGenevaKnights.board c5 ⟨(4,0),(4,1),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(4,0),(4,1),none⟩) c5 = cRow14Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow17Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060400000000006660666635012453 .white true true true true (some (2,5))
theorem cRow17 : rowAt ChessGenevaKnights.board c5 ⟨(5,0),(2,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(5,0),(2,3),none⟩) c5 = cRow17Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow20Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000006000006600666635412453 .white true true true true (some (2,5))
theorem cRow20 : rowAt ChessGenevaKnights.board c5 ⟨(5,1),(5,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(5,1),(5,2),none⟩) c5 = cRow20Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow23Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000005000006660666630412453 .white true true true true (some (2,5))
theorem cRow23 : rowAt ChessGenevaKnights.board c5 ⟨(6,0),(5,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(6,0),(5,2),none⟩) c5 = cRow23Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow26Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0006060000000000006060666635412453 .white true true true true (some (2,5))
theorem cRow26 : rowAt ChessGenevaKnights.board c5 ⟨(6,1),(6,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(6,1),(6,3),none⟩) c5 = cRow26Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
end ChessGenevaCover
