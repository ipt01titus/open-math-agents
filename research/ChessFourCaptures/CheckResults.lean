import Refutation
import Masked

open OMA.S_wp_first_move_advantage_in_chess FirstCapture FourCapture

-- Verify the four nested capture stages and both remaining premises.
example (early : ∀ d, Five.Contacts d) (close : ∀ d, Five.Closure d) :
    Through .white (Through .white (Through .white (Through .white (Unmated .white)))) initial ∧
    Through .black (Through .black (Through .black (Through .black (Unmated .black)))) initial :=
  Five.conditional_both early close

-- Replacing closure by a set of verified rows is sufficient.
example (early : ∀ d, Five.Contacts d)
    (tables : ∀ d, ∃ T : Masked.Table d, Masked.Checked T ∧
      T 4 (Masked.inner d) (Five.target d)) :
    stages .white 4 initial ∧ stages .black 4 initial :=
  Masked.conditional_both early tables

example (d : Color) (g : Game) (n : Nat) (T : Masked.Table d)
    (z : Masked.Mask d) (b : Board) (check : Masked.Checked T) (row : T n z b)
    (t : g.pos.turn = d.other) (ep : g.pos.enPassant = none)
    (fit : Masked.Covers z b g.pos.board) : stages d n g :=
  Masked.sound check g t ep row fit

-- Only the earlier eight-move route is refuted here.
example (d : Color) : ¬ FourCapture.Contacts d := Refutation.not_contacts d

#print axioms ThreeCapture.certificate
#print axioms ThreeCapture.alternating
#print axioms Fortress.Approach.afterKnight
#print axioms Fortress.Approach.afterPawn
#print axioms FourCapture.push
#print axioms FourCapture.advance
#print axioms FourCapture.firstOutside
#print axioms FourCapture.reached
#print axioms FourCapture.whiteFirst
#print axioms FourCapture.reduction
#print axioms FourCapture.conditional_both
#print axioms FourCapture.Refutation.key_same
#print axioms FourCapture.Refutation.distinct
#print axioms FourCapture.Refutation.firstCaptureMate
#print axioms FourCapture.Refutation.live
#print axioms FourCapture.Refutation.noStage
#print axioms FourCapture.Refutation.not_contacts
#print axioms FourCapture.Five.advance
#print axioms FourCapture.Five.reached
#print axioms FourCapture.Five.afterFirst
#print axioms FourCapture.Five.afterSecond
#print axioms FourCapture.Five.reduction
#print axioms FourCapture.Five.conditional_both
#print axioms FourCapture.Masked.shrink
#print axioms FourCapture.Masked.reveal
#print axioms FourCapture.Masked.mayReach
#print axioms FourCapture.Masked.mustReach
#print axioms FourCapture.Masked.noCheck
#print axioms FourCapture.Masked.kingOK
#print axioms FourCapture.Masked.charge
#print axioms FourCapture.Masked.project
#print axioms FourCapture.Masked.candidate
#print axioms FourCapture.Masked.misses
#print axioms FourCapture.Masked.defend
#print axioms FourCapture.Masked.notKing
#print axioms FourCapture.Masked.prepared
#print axioms FourCapture.Masked.sound
#print axioms FourCapture.Masked.closureFive
#print axioms FourCapture.Masked.closureEight
#print axioms FourCapture.Masked.conditional_both
