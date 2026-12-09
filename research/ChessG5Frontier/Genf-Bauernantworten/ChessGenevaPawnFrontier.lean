import ChessGenevaPawns
import ChessGenevaPawnMatesA
import ChessGenevaPawnMatesB
import ChessGenevaPawnMatesC
import ChessGenevaPawnMatesD
namespace ChessGenevaPawnFrontier
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessCheckingMate ChessMoveDecisions ChessSparseCandidates ChessMasterReplay
set_option maxHeartbeats 150000000
set_option maxRecDepth 24000

def actualEnd : Game → List Ply → Game
  | g,[] => g
  | g,s :: ss => actualEnd (g.next s.move) ss

theorem actualReplay {g : Game} {ss : List Ply} (v : verify g ss = true) :
    actualEnd g ss = finish g ss := by
  induction ss generalizing g with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp v
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨_,board⟩,clock⟩,_⟩,_⟩ := ok
    have eq : g.next s.move = ChessMasterReplay.next g s :=
      ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound board) clock rfl
    change actualEnd (g.next s.move) ss = finish (ChessMasterReplay.next g s) ss
    rw [eq]; exact ih tail

private theorem ownOptions {g : Game} (turn : g.pos.turn = .black)
    (live : ∀ o, ¬ Ended g o) (noClaim : ¬ CanClaimDraw g) :
    Safe .black g ↔ ∃ m, Legal g.pos m ∧ Safe .black (g.next m) := by
  constructor
  · intro h
    cases h with
    | ended e _ => exact (live _ e).elim
    | claim _ _ cl _ => exact (noClaim cl).elim
    | move m _ _ l safe => exact ⟨m,l,safe⟩
    | reply _ t _ _ => exact (t turn).elim
  · rintro ⟨m,l,safe⟩
    exact ChessPawnRepairs.pick turn l safe

private theorem oppMove {g : Game} {m : Move} (t : g.pos.turn = .white)
    (l : Legal g.pos m) (live : ∀ o, ¬ Ended g o) (safe : Safe .black g) : Safe .black (g.next m) := by
  cases safe with
  | ended e _ => exact (live _ e).elim
  | claim _ h _ _ => simp [t] at h
  | move _ _ h _ _ => simp [t] at h
  | reply _ _ _ children => exact children m l
def parentC := ChessPawnChain.fastEnd ChessGenevaKnights.opening 2 ⟨(3,0),(7,4),none⟩
def nodeC := parentC.next ⟨(7,4),(4,4),none⟩
def boardC := (ChessDefenseAdvance.packed 0x9ba78ab9ccc0c0cc0000000000020c0000060000000000006660666635410453 .black true true true true none)
theorem posC : nodeC.pos = boardC := ChessSafetyGraph.posEq_sound (by decide +kernel)
def keptC : List Move := [⟨(6,7),(4,6),none⟩,⟨(5,7),(4,6),none⟩,⟨(3,7),(4,6),none⟩]
def lostC : List Move := []
theorem legalC (m : Move) : Legal nodeC.pos m ↔ m ∈ keptC ∨ m ∈ lostC := by
  have cover : allLegal boardC (fun z => decide (z ∈ keptC ∨ z ∈ lostC)) = true := by decide +kernel
  have inside : (keptC ++ lostC).all (fun z => decide (Legal boardC z)) = true := by decide +kernel
  rw [posC]
  exact ⟨fun h => of_decide_eq_true ((allLegal_spec ..).mp cover m h),
    fun h => of_decide_eq_true (List.all_eq_true.mp inside m (List.mem_append.mpr h))⟩
private theorem possibleC : CanMate nodeC.pos := by
  rw [posC]
  apply ChessCheckingMate.step_mate (m := ⟨(5,7),(4,6),none⟩) (q := (ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000000000006660666635410453 .white true true true true none)) (by decide +kernel) (ChessSafetyGraph.posEq_sound (by decide +kernel))
  apply ChessCheckingMate.step_mate (m := ⟨(5,0),(2,3),none⟩) (q := (ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060400000000006660666635010453 .black true true true true none)) (by decide +kernel) (ChessSafetyGraph.posEq_sound (by decide +kernel))
  apply ChessCheckingMate.step_mate (m := ⟨(0,6),(0,5),none⟩) (q := (ChessDefenseAdvance.packed 0x9b078ab9cccac0c00000000c00020c0000060400000000006660666635010453 .white true true true true none)) (by decide +kernel) (ChessSafetyGraph.posEq_sound (by decide +kernel))
  apply ChessCheckingMate.step_mate (m := ⟨(4,4),(3,4),none⟩) (q := (ChessDefenseAdvance.packed 0x9b078ab9cccac0c00000000c00002c0000060400000000006660666635010453 .black true true true true none)) (by decide +kernel) (ChessSafetyGraph.posEq_sound (by decide +kernel))
  apply ChessCheckingMate.step_mate (m := ⟨(7,6),(7,5),none⟩) (q := (ChessDefenseAdvance.packed 0x9b078ab90ccac0c0c000000c00002c0000060400000000006660666635010453 .white true true true true none)) (by decide +kernel) (ChessSafetyGraph.posEq_sound (by decide +kernel))
  apply ChessCheckingMate.step_mate (m := ⟨(3,4),(5,6),none⟩) (q := (ChessDefenseAdvance.packed 0x9b078ab90c2ac0c0c000000c00000c0000060400000000006660666635010453 .black true true true true none)) (by decide +kernel) (ChessSafetyGraph.posEq_sound (by decide +kernel))
  exact ⟨_,.refl,ChessCheckingMate.isMate (by decide +kernel) (by decide +kernel)⟩
theorem safeC : Safe .black nodeC ↔ ∃ m ∈ keptC, Safe .black (nodeC.next m) := by
  have u : unique nodeC := by decide +kernel
  have n : nodeC.clock < 99 := by decide +kernel
  have l : Legal nodeC.pos ⟨(6,7),(4,6),none⟩ := (legalC _).mpr (.inl (by decide +kernel))
  rw [ownOptions rfl (ChessCheckingMate.live l possibleC u n) (no_claim u n)]
  constructor
  · rintro ⟨m,l,safe⟩
    rcases (legalC m).mp l with good | bad
    · exact ⟨m,good,safe⟩
    · cases bad
  · rintro ⟨m,h,safe⟩; exact ⟨m,(legalC m).mpr (.inl h),safe⟩
theorem uniformC (h : ChessGenevaPawns.Uniform 2) :
    ∃ m ∈ keptC, Safe .black (nodeC.next m) := by
  have parentSafe : Safe .black parentC := h ⟨(3,0),(7,4),none⟩ (by rw [ChessGenevaKnights.actual]; decide +kernel)
  have l : Legal parentC.pos ⟨(7,4),(4,4),none⟩ := by decide +kernel
  have can : CanMate parentC.pos := step_mate l rfl possibleC
  apply safeC.mp
  exact oppMove rfl l (ChessCheckingMate.live l can (by decide +kernel) (by decide +kernel)) parentSafe
#print axioms safeC
#print axioms uniformC
def parentG := ChessPawnChain.fastEnd ChessGenevaKnights.opening 6 ⟨(5,0),(2,3),none⟩
def nodeG := parentG.next ⟨(3,0),(7,4),none⟩
def boardG := (ChessDefenseAdvance.packed 0x9ba78ab9c0c0cccc000000002c0c000000060400000000006660666635010453 .black true true true true none)
theorem posG : nodeG.pos = boardG := ChessSafetyGraph.posEq_sound (by decide +kernel)
def keptG : List Move := [⟨(6,7),(7,5),none⟩,⟨(3,7),(4,6),none⟩,⟨(3,7),(5,5),none⟩,⟨(3,6),(3,4),none⟩]
def lostG : List Move := [⟨(6,7),(4,6),none⟩,⟨(6,7),(5,5),none⟩,⟨(5,7),(6,6),none⟩,⟨(5,7),(4,6),none⟩,⟨(5,7),(7,5),none⟩,⟨(5,7),(3,5),none⟩,⟨(5,7),(2,4),none⟩,⟨(5,7),(1,3),none⟩,⟨(5,7),(0,2),none⟩,⟨(4,7),(4,6),none⟩,⟨(1,7),(2,5),none⟩,⟨(1,7),(0,5),none⟩,⟨(7,6),(7,5),none⟩,⟨(3,6),(3,5),none⟩,⟨(2,6),(2,5),none⟩,⟨(1,6),(1,5),none⟩,⟨(0,6),(0,5),none⟩,⟨(6,4),(6,3),none⟩,⟨(2,6),(2,4),none⟩,⟨(1,6),(1,4),none⟩,⟨(0,6),(0,4),none⟩]
theorem legalG (m : Move) : Legal nodeG.pos m ↔ m ∈ keptG ∨ m ∈ lostG := by
  have cover : allLegal boardG (fun z => decide (z ∈ keptG ∨ z ∈ lostG)) = true := by decide +kernel
  have inside : (keptG ++ lostG).all (fun z => decide (Legal boardG z)) = true := by decide +kernel
  rw [posG]
  exact ⟨fun h => of_decide_eq_true ((allLegal_spec ..).mp cover m h),
    fun h => of_decide_eq_true (List.all_eq_true.mp inside m (List.mem_append.mpr h))⟩
private theorem possibleG : CanMate nodeG.pos := by
  rw [posG]
  apply ChessCheckingMate.step_mate (m := ⟨(0,6),(0,5),none⟩) (q := (ChessDefenseAdvance.packed 0x9ba78ab9c0c0ccc00000000c2c0c000000060400000000006660666635010453 .white true true true true none)) (by decide +kernel) (ChessSafetyGraph.posEq_sound (by decide +kernel))
  apply ChessCheckingMate.step_mate (m := ⟨(7,4),(5,6),none⟩) (q := (ChessDefenseAdvance.packed 0x9ba78ab9c020ccc00000000c0c0c000000060400000000006660666635010453 .black true true true true none)) (by decide +kernel) (ChessSafetyGraph.posEq_sound (by decide +kernel))
  exact ⟨_,.refl,ChessCheckingMate.isMate (by decide +kernel) (by decide +kernel)⟩
private theorem excludedG0 : ¬ Safe .black (nodeG.next ⟨(6,7),(4,6),none⟩) := by
  have h := ChessGenevaPawnMatesA.won4.2
  change Wins (finish initial ChessGenevaPawnMatesA.r4.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesA.r4.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG1 : ¬ Safe .black (nodeG.next ⟨(6,7),(5,5),none⟩) := by
  have h := ChessGenevaPawnMatesB.won4.2
  change Wins (finish initial ChessGenevaPawnMatesB.r4.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesB.r4.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG2 : ¬ Safe .black (nodeG.next ⟨(5,7),(6,6),none⟩) := by
  have h := ChessGenevaPawnMatesC.won4.2
  change Wins (finish initial ChessGenevaPawnMatesC.r4.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesC.r4.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG3 : ¬ Safe .black (nodeG.next ⟨(5,7),(4,6),none⟩) := by
  have h := ChessGenevaPawnMatesD.won4.2
  change Wins (finish initial ChessGenevaPawnMatesD.r4.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesD.r4.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG4 : ¬ Safe .black (nodeG.next ⟨(5,7),(7,5),none⟩) := by
  have h := ChessGenevaPawnMatesA.won3.2
  change Wins (finish initial ChessGenevaPawnMatesA.r3.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesA.r3.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG5 : ¬ Safe .black (nodeG.next ⟨(5,7),(3,5),none⟩) := by
  have h := ChessGenevaPawnMatesB.won2.2
  change Wins (finish initial ChessGenevaPawnMatesB.r2.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesB.r2.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG6 : ¬ Safe .black (nodeG.next ⟨(5,7),(2,4),none⟩) := by
  have h := ChessGenevaPawnMatesC.won3.2
  change Wins (finish initial ChessGenevaPawnMatesC.r3.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesC.r3.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG7 : ¬ Safe .black (nodeG.next ⟨(5,7),(1,3),none⟩) := by
  have h := ChessGenevaPawnMatesD.won3.2
  change Wins (finish initial ChessGenevaPawnMatesD.r3.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesD.r3.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG8 : ¬ Safe .black (nodeG.next ⟨(5,7),(0,2),none⟩) := by
  have h := ChessGenevaPawnMatesA.won2.2
  change Wins (finish initial ChessGenevaPawnMatesA.r2.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesA.r2.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG9 : ¬ Safe .black (nodeG.next ⟨(4,7),(4,6),none⟩) := by
  have h := ChessGenevaPawnMatesB.won1.2
  change Wins (finish initial ChessGenevaPawnMatesB.r1.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesB.r1.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG10 : ¬ Safe .black (nodeG.next ⟨(1,7),(2,5),none⟩) := by
  have h := ChessGenevaPawnMatesC.won0.2
  change Wins (finish initial ChessGenevaPawnMatesC.r0.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesC.r0.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG11 : ¬ Safe .black (nodeG.next ⟨(1,7),(0,5),none⟩) := by
  have h := ChessGenevaPawnMatesD.won2.2
  change Wins (finish initial ChessGenevaPawnMatesD.r2.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesD.r2.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG12 : ¬ Safe .black (nodeG.next ⟨(7,6),(7,5),none⟩) := by
  have h := ChessGenevaPawnMatesA.won5.2
  change Wins (finish initial ChessGenevaPawnMatesA.r5.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesA.r5.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG13 : ¬ Safe .black (nodeG.next ⟨(3,6),(3,5),none⟩) := by
  have h := ChessGenevaPawnMatesB.won0.2
  change Wins (finish initial ChessGenevaPawnMatesB.r0.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesB.r0.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG14 : ¬ Safe .black (nodeG.next ⟨(2,6),(2,5),none⟩) := by
  have h := ChessGenevaPawnMatesC.won2.2
  change Wins (finish initial ChessGenevaPawnMatesC.r2.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesC.r2.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG15 : ¬ Safe .black (nodeG.next ⟨(1,6),(1,5),none⟩) := by
  have h := ChessGenevaPawnMatesD.won1.2
  change Wins (finish initial ChessGenevaPawnMatesD.r1.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesD.r1.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG16 : ¬ Safe .black (nodeG.next ⟨(0,6),(0,5),none⟩) := by
  have h := ChessGenevaPawnMatesA.won1.2
  change Wins (finish initial ChessGenevaPawnMatesA.r1.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesA.r1.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG17 : ¬ Safe .black (nodeG.next ⟨(6,4),(6,3),none⟩) := by
  have h := ChessGenevaPawnMatesB.won3.2
  change Wins (finish initial ChessGenevaPawnMatesB.r3.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesB.r3.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG18 : ¬ Safe .black (nodeG.next ⟨(2,6),(2,4),none⟩) := by
  have h := ChessGenevaPawnMatesC.won1.2
  change Wins (finish initial ChessGenevaPawnMatesC.r1.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesC.r1.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG19 : ¬ Safe .black (nodeG.next ⟨(1,6),(1,4),none⟩) := by
  have h := ChessGenevaPawnMatesD.won0.2
  change Wins (finish initial ChessGenevaPawnMatesD.r0.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesD.r0.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
private theorem excludedG20 : ¬ Safe .black (nodeG.next ⟨(0,6),(0,4),none⟩) := by
  have h := ChessGenevaPawnMatesA.won0.2
  change Wins (finish initial ChessGenevaPawnMatesA.r0.opening) at h
  rw [← actualReplay (g := initial) (ss := ChessGenevaPawnMatesA.r0.opening) (by decide +kernel)] at h
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
theorem safeG : Safe .black nodeG ↔ ∃ m ∈ keptG, Safe .black (nodeG.next m) := by
  have u : unique nodeG := by decide +kernel
  have n : nodeG.clock < 99 := by decide +kernel
  have l : Legal nodeG.pos ⟨(6,7),(7,5),none⟩ := (legalG _).mpr (.inl (by decide +kernel))
  rw [ownOptions rfl (ChessCheckingMate.live l possibleG u n) (no_claim u n)]
  constructor
  · rintro ⟨m,l,safe⟩
    rcases (legalG m).mp l with good | bad
    · exact ⟨m,good,safe⟩
    · simp only [lostG, List.mem_cons, List.not_mem_nil, or_false] at bad
      rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (excludedG0 safe).elim
      · exact (excludedG1 safe).elim
      · exact (excludedG2 safe).elim
      · exact (excludedG3 safe).elim
      · exact (excludedG4 safe).elim
      · exact (excludedG5 safe).elim
      · exact (excludedG6 safe).elim
      · exact (excludedG7 safe).elim
      · exact (excludedG8 safe).elim
      · exact (excludedG9 safe).elim
      · exact (excludedG10 safe).elim
      · exact (excludedG11 safe).elim
      · exact (excludedG12 safe).elim
      · exact (excludedG13 safe).elim
      · exact (excludedG14 safe).elim
      · exact (excludedG15 safe).elim
      · exact (excludedG16 safe).elim
      · exact (excludedG17 safe).elim
      · exact (excludedG18 safe).elim
      · exact (excludedG19 safe).elim
      · exact (excludedG20 safe).elim
  · rintro ⟨m,h,safe⟩; exact ⟨m,(legalG m).mpr (.inl h),safe⟩
theorem uniformG (h : ChessGenevaPawns.Uniform 6) :
    ∃ m ∈ keptG, Safe .black (nodeG.next m) := by
  have parentSafe : Safe .black parentG := h ⟨(5,0),(2,3),none⟩ (by rw [ChessGenevaKnights.actual]; decide +kernel)
  have l : Legal parentG.pos ⟨(3,0),(7,4),none⟩ := by decide +kernel
  have can : CanMate parentG.pos := step_mate l rfl possibleG
  apply safeG.mp
  exact oppMove rfl l (ChessCheckingMate.live l can (by decide +kernel) (by decide +kernel)) parentSafe
#print axioms safeG
#print axioms uniformG
end ChessGenevaPawnFrontier
