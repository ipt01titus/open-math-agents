import ChessGenevaRule
namespace ChessGenevaCover
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
open ChessRestart ChessPawnChain ChessGenevaKnights ChessGenevaPawns
set_option maxRecDepth 28000
set_option maxHeartbeats 150000000

private def cRow1Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060006000000006660666035412453 .white true true true true (some (2,5))
theorem cRow1 : rowAt ChessGenevaKnights.board c5 ⟨(0,1),(0,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(0,1),(0,3),none⟩) c5 = cRow1Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow4Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000000000606660660635412453 .white true true true true (some (2,5))
theorem cRow4 : rowAt ChessGenevaKnights.board c5 ⟨(1,1),(1,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(1,1),(1,2),none⟩) c5 = cRow4Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow7Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060600000000006660606635412453 .white true true true true (some (2,5))
theorem cRow7 : rowAt ChessGenevaKnights.board c5 ⟨(2,1),(2,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(2,1),(2,3),none⟩) c5 = cRow7Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow10Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0002060000000000006660666635410453 .white true true true true (some (2,5))
theorem cRow10 : rowAt ChessGenevaKnights.board c5 ⟨(3,0),(6,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(3,0),(6,3),none⟩) c5 = cRow10Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow13Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000066000000000006660066635412453 .white true true true true (some (2,5))
theorem cRow13 : rowAt ChessGenevaKnights.board c5 ⟨(3,1),(3,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(3,1),(3,3),none⟩) c5 = cRow13Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow16Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c4000060000000000006660666635012453 .white true true true true (some (2,5))
theorem cRow16 : rowAt ChessGenevaKnights.board c5 ⟨(5,0),(1,4),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(5,0),(1,4),none⟩) c5 = cRow16Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow19Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000000000006664666635012453 .white true true true true (some (2,5))
theorem cRow19 : rowAt ChessGenevaKnights.board c5 ⟨(5,0),(4,1),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(5,0),(4,1),none⟩) c5 = cRow19Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow22Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000000000006665666630412453 .white true true true true (some (2,5))
theorem cRow22 : rowAt ChessGenevaKnights.board c5 ⟨(6,0),(4,1),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(6,0),(4,1),none⟩) c5 = cRow22Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow25Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0000060000060000006060666635412453 .white true true true true (some (2,5))
theorem cRow25 : rowAt ChessGenevaKnights.board c5 ⟨(6,1),(6,2),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(6,1),(6,2),none⟩) c5 = cRow25Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
private def cRow28Board := ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc00000000000c0c0060060000000000000660666635412453 .white true true true true (some (2,5))
theorem cRow28 : rowAt ChessGenevaKnights.board c5 ⟨(7,1),(7,3),none⟩ = true := by
  have e : play (play ChessGenevaKnights.board ⟨(7,1),(7,3),none⟩) c5 = cRow28Board :=
    ChessSafetyGraph.posEq_sound (by decide +kernel)
  unfold rowAt
  rw [e]
  decide +kernel
end ChessGenevaCover
