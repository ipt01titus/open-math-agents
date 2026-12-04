import ChessDefenseAdvance
namespace ChessDefenseAdvanceControls
open OMA.S_wp_first_move_advantage_in_chess ChessDefenseAdvance ChessMoveDecisions
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
-- After 1.e4 Nc6 2.Bc4 Nf6 3.Qh5.
def threat : Position := packed 0x90a78a09cccccccc00b00b002000000000060400000000006660666635010453 .black true true true true none
def rg8 : Move := ⟨(7,7),(6,7),none⟩
def mateMove : Move := ⟨(7,4),(5,6),none⟩
def e4 : Move := ⟨(4,1),(4,3),none⟩
def bc4 : Move := ⟨(5,0),(2,3),none⟩
def qh5 : Move := ⟨(3,0),(7,4),none⟩
def p1 := play initial.pos e4
def p2 := play p1 ChessBlackOpeningPolicy.knightOut
def p3 := play p2 bc4
def p4 := play p3 nf6

theorem prefix_legal : Legal initial.pos e4 ∧
    Legal p1 ChessBlackOpeningPolicy.knightOut ∧ Legal p2 bc4 ∧
    Legal p3 nf6 ∧ Legal p4 qh5 := by decide +kernel

theorem prefix_board : play p4 qh5 = threat := by
  apply ChessGuardedLine.eqPosition <;> decide +kernel

/-- The non-adaptive default fails in a real opening position. -/
theorem default_loses : Legal threat rg8 ∧ Legal (play threat rg8) mateMove ∧
    Checkmate (play (play threat rg8) mateMove) := by decide +kernel
/-- The adaptive reply is legal and excludes every immediate White mate. -/
theorem adapted_passes : Legal threat (response threat) ∧
    leaf (play threat (response threat)) = true := by decide +kernel

theorem adapted_safe (m : Move) (hm : Legal (play threat (response threat)) m) :
    ¬ Checkmate (play (play threat (response threat)) m) := leaf_sound adapted_passes.2 hm

theorem rejects_default : leaf (play threat rg8) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact leaf_sound yes default_loses.2.1 default_loses.2.2

#print axioms default_loses
#print axioms adapted_safe
#print axioms rejects_default
#print axioms prefix_legal
#print axioms prefix_board
end ChessDefenseAdvanceControls
