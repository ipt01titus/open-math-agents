import ChessGuardedEvaluator
import ChessMasterFriesGame
import ChessMasterFriesMate
import ChessHistoryDominanceOrder

namespace ChessFriesRepetition
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessHistorySignature ChessMasterFriesMate ChessRestart
private theorem attack : ChessClockAttack.Attack .black b8 9 := ChessClockSearch.sound (m8 9 (by decide))
private theorem canEnd : CanMate b8 := Classical.byContradiction attack.canMate
private def shortMoves : List Ply := [⟨⟨(3,2),(6,5),none⟩,b8,1,(0,0),(2,2)⟩,
  ⟨⟨(5,6),(5,7),none⟩,ChessDefenseAdvance.packed 0x7009000b0000c0625c008c0000c00000606000000009060000060003000100 .white false false false false none,2,(0,0),(2,2)⟩,
  ⟨⟨(6,5),(7,6),none⟩,ChessDefenseAdvance.packed 0x7009002b0000c0605c008c0000c00000606000000009060000060003000100 .black false false false false none,3,(0,0),(2,2)⟩,
  ⟨⟨(5,7),(5,6),none⟩,ChessDefenseAdvance.packed 0x9002b7000c0605c008c0000c00000606000000009060000060003000100 .white false false false false none,4,(0,0),(2,2)⟩,
  ⟨⟨(7,6),(6,5),none⟩,b8,5,(0,0),(3,2)⟩,
  ⟨⟨(5,6),(5,7),none⟩,ChessDefenseAdvance.packed 0x7009000b0000c0625c008c0000c00000606000000009060000060003000100 .white false false false false none,6,(0,0),(3,2)⟩,
  ⟨⟨(6,5),(7,6),none⟩,ChessDefenseAdvance.packed 0x7009002b0000c0605c008c0000c00000606000000009060000060003000100 .black false false false false none,7,(0,0),(3,2)⟩,
  ⟨⟨(5,7),(5,6),none⟩,ChessDefenseAdvance.packed 0x9002b7000c0605c008c0000c00000606000000009060000060003000100 .white false false false false none,8,(0,0),(3,2)⟩,
  ⟨⟨(7,6),(6,5),none⟩,b8,9,(0,0),(3,2)⟩]
def short : Game := finish ChessMasterFries.g62 shortMoves
theorem shortReached : Played initial 71 short := ChessGuardedLine.joinPlay ChessMasterFries.reached62
  ((replay (g := ChessMasterFries.g62) (ss := shortMoves) (by decide +kernel) canEnd).2)
private def longMoves : List Ply := [⟨⟨(3,2),(6,5),none⟩,b8,1,(0,0),(2,2)⟩,
  ⟨⟨(5,6),(5,7),none⟩,ChessDefenseAdvance.packed 0x7009000b0000c0625c008c0000c00000606000000009060000060003000100 .white false false false false none,2,(0,0),(2,2)⟩,
  ⟨⟨(6,5),(7,6),none⟩,ChessDefenseAdvance.packed 0x7009002b0000c0605c008c0000c00000606000000009060000060003000100 .black false false false false none,3,(0,0),(2,2)⟩,
  ⟨⟨(2,7),(4,7),none⟩,ChessDefenseAdvance.packed 0x7900002b0000c0605c008c0000c00000606000000009060000060003000100 .white false false false false none,4,(0,0),(2,2)⟩,
  ⟨⟨(7,6),(7,7),none⟩,ChessDefenseAdvance.packed 0x207900000b0000c0605c008c0000c00000606000000009060000060003000100 .black false false false false none,5,(0,0),(3,2)⟩,
  ⟨⟨(5,7),(5,6),none⟩,ChessDefenseAdvance.packed 0x200900000b7000c0605c008c0000c00000606000000009060000060003000100 .white false false false false none,6,(0,0),(3,2)⟩,
  ⟨⟨(7,7),(7,6),none⟩,ChessDefenseAdvance.packed 0x900002b7000c0605c008c0000c00000606000000009060000060003000100 .black false false false false none,7,(0,0),(3,2)⟩,
  ⟨⟨(4,7),(2,7),none⟩,ChessDefenseAdvance.packed 0x9002b7000c0605c008c0000c00000606000000009060000060003000100 .white false false false false none,8,(0,0),(3,2)⟩,
  ⟨⟨(7,6),(6,5),none⟩,b8,9,(0,0),(3,2)⟩]
def long : Game := finish ChessMasterFries.g62 longMoves
theorem longReached : Played initial 71 long := ChessGuardedLine.joinPlay ChessMasterFries.reached62
  ((replay (g := ChessMasterFries.g62) (ss := longMoves) (by decide +kernel) canEnd).2)

theorem sameBoardClock : short.pos = long.pos ∧ short.clock = long.clock ∧ short.clock = 9 := ⟨rfl,rfl,rfl⟩
theorem differentClaimRights : Repeated 3 short ∧ ¬ Repeated 5 short ∧ ¬ CanClaimDraw long := by decide +kernel
private theorem freshList : ChessSingleVisits.distinctEarlier long := by decide +kernel
theorem whiteWinsLong : Guarantees .white (fun o => o = .whiteWins) long :=
  ChessSingleVisits.wins .black long attack (ChessClockAttack.le_credit attack (by decide))
    (ChessSingleVisits.of_distinct .black freshList)

private theorem winSafe {g : Game} (w : Guarantees .white (fun o => o = .whiteWins) g) : Safe .white g := by
  induction w with
  | ended he hi => exact .ended he (by rw [hi]; intro h; cases h)
  | claim live ht claim good => cases good
  | move m live ht legal _ ih => exact .move m live ht legal ih
  | reply live ht _ _ ih => exact .reply live ht (fun _ => by intro h; cases h) ih

theorem blackClaimsShort : Guarantees .black (fun o => o = .draw) short :=
  force_claim (g := short) rfl (m := ⟨(5,6),(5,7),none⟩) (by decide) (Or.inl differentClaimRights.1)

theorem bothShort : Safe .white short ∧ Safe .black short := by
  have safe := (ChessSingleVisits.forget .white long (ChessSingleVisits.of_distinct .white freshList)).mp (winSafe whiteWinsLong)
  refine ⟨ChessHistoryDominanceOrder.from_fresh (g := short) (p := long.pos) (k := long.clock)
    ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩ (Nat.le_refl _) .white safe,?_⟩
  apply ChessGuardedEvaluator.canDraw_sound
  decide +kernel

theorem blackLosesLong : ¬ Safe .black long := ChessClockDefense.loss_incompatible (c := .black) whiteWinsLong

#print axioms shortReached
#print axioms longReached
#print axioms differentClaimRights
#print axioms bothShort
#print axioms whiteWinsLong

end ChessFriesRepetition
