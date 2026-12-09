import ChessChainE
namespace ChessGenevaKnights
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessPawnRepairs ChessPawnChain
open ChessSparseCandidates ChessMoveDecisions
set_option maxRecDepth 16384
set_option maxHeartbeats 100000000

def opening : Game := fastEnd initial 4 (whiteMove (d 4))
def board : Position := ChessDefenseAdvance.packed
  0x9ba78ab9ccc0cccc00000000000c000000060000000000006660666635412453
  .white true true true true (some (4,5))
def c6 : Move := ⟨(1,7),(2,5),none⟩
def f6 : Move := ⟨(6,7),(5,5),none⟩
theorem actual : opening.pos = board := ChessSafetyGraph.posEq_sound (by decide +kernel)

theorem count : (moves opening).length = 29 := by
  change (((candidates opening.pos).filter _).eraseDups).length = 29
  rw [actual]
  decide +kernel

def both (p : Position) (m : Move) : Bool :=
  !decide (Legal p m) || (decide (Legal (play p m) c6) && decide (Legal (play p m) f6))

theorem bothLegal (m : Move) (hm : Legal opening.pos m) :
    Legal (opening.next m).pos c6 ∧ Legal (opening.next m).pos f6 := by
  have cert : allLegal opening.pos (both opening.pos) = true := by rw [actual]; decide +kernel
  have ok := (allLegal_spec ..).mp cert m hm
  change Legal (play opening.pos m) c6 ∧ Legal (play opening.pos m) f6
  simpa [both,hm] using ok

def ReplyHolds := ∀ m, Legal opening.pos m →
  Safe .black ((opening.next m).next c6) ∨ Safe .black ((opening.next m).next f6)

theorem knightDefence (h : ReplyHolds) : Safe .black opening := by
  apply face (m := ⟨(6,0),(5,2),none⟩) (by decide)
  · rw [actual]; decide +kernel
  · intro m hm
    obtain ⟨lc,lf⟩ := bothLegal m hm
    rcases h m hm with a | b
    · exact pick rfl lc a
    · exact pick rfl lf b

/-- The 18 other noncentral first moves, the central branch and the knight frontier
    are sufficient for the unchanged official target. -/
theorem initialFromKnights (h : ReplyHolds)
    (other : ∀ m, Legal initial.pos m → m ≠ whiteMove (s 4) → m ≠ whiteMove (d 4) →
      Safe .black (fastEnd initial 4 m))
    (middle : Safe .white (centre initial 4) ∧ Safe .black (centre initial 4)) :
    type_of% @OMA.S_wp_first_move_advantage_in_chess.main := by
  apply pivot rfl ChessIrreversible.initial_past ChessChainE.check0 _ middle
  intro m hm hs
  by_cases eq : m = whiteMove (d 4)
  · subst m; exact knightDefence h
  · exact other m hm hs eq

#print axioms count
#print axioms bothLegal
#print axioms initialFromKnights
end ChessGenevaKnights
