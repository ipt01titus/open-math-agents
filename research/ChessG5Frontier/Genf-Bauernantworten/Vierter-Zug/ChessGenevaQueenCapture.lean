import ChessGenevaFourthF
namespace ChessGenevaQueenCapture
open OMA.S_wp_first_move_advantage_in_chess ChessGenevaMaterial ChessSparseCandidates ChessMoveDecisions
set_option maxHeartbeats 150000000
set_option maxRecDepth 20000
def knight : Move := ⟨(1,0),(2,2),none⟩
def takePawn : Move := ⟨(5,5),(5,1),none⟩
def takeQueen : Move := ⟨(4,0),(5,1),none⟩
def p := (ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400000005006660666635010403 .black true true true true none)
def q := (ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc000000002c0c000000060400000005006680666635010403 .white true true true true none)
def k := (ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc000000002c0c000000060400000005006610666635000403 .black false true false true none)

theorem board : play ChessGenevaFourthF.actual.pos knight = p := by
  rw [ChessGenevaFourthF.boardEq]
  exact ChessSafetyGraph.posEq_sound (by decide +kernel)

theorem legalKnight : Legal ChessGenevaFourthF.actual.pos knight := by
  rw [ChessGenevaFourthF.boardEq]; decide +kernel

theorem onlyCapture (m : Move) (l : Legal p m) : score (play p m) < 0 ↔ m = takePawn := by
  have t : allLegal p (fun z => !decide (Legal p z) || decide (score (play p z) < 0 ↔ z = takePawn)) = true := by decide +kernel
  simpa [l] using (allLegal_spec ..).mp t m l

theorem swing : Legal p takePawn ∧ play p takePawn = q ∧ score q = -1 ∧ Legal q takeQueen ∧ play q takeQueen = k ∧ score k = 8 :=
  ⟨by decide +kernel,ChessSafetyGraph.posEq_sound (by decide +kernel),by decide +kernel,
   by decide +kernel,ChessSafetyGraph.posEq_sound (by decide +kernel),by decide +kernel⟩
#print axioms onlyCapture
#print axioms swing
end ChessGenevaQueenCapture
