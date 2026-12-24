import Opening
import Fourth

open OMA.S_wp_first_move_advantage_in_chess FirstCapture

-- Verify independently the exact budget, initial game and premises.
example (hw : Fortress.Approach.Contacts .white (Fortress.Approach.eFirst .white))
    (hb : Fortress.Approach.Contacts .black (Fortress.Approach.eFirst .black)) :
    Through .white (Through .white (Through .white (Unmated .white))) initial ∧
    Through .black (Through .black (Through .black (Unmated .black))) initial :=
  Fortress.Approach.conditional_both hw hb

example (d : Color) (g : Game) (v : Fortress.Mode)
    (turn : g.pos.turn = d.other) (ep : g.pos.enPassant = none)
    (fit : Fortress.Fits d (Fortress.layout d v) g.pos.board) :
    stages d (Fortress.extra v + 1) g := Fortress.transfer d g v turn ep fit

#print axioms ThreeCapture.certificate
#print axioms ThreeCapture.alternating
#print axioms Fortress.safe
#print axioms Fortress.escape
#print axioms Fortress.inbound
#print axioms Fortress.outside
#print axioms Fortress.benign
#print axioms Fortress.take
#print axioms Fortress.waitMove
#print axioms Fortress.verified
#print axioms Fortress.layouts
#print axioms Fortress.quietTable
#print axioms Fortress.responseTable
#print axioms Fortress.respond
#print axioms Fortress.sound
#print axioms Fortress.transfer
#print axioms Fortress.settled
#print axioms Fortress.Approach.firstOutside
#print axioms Fortress.Approach.advance
#print axioms Fortress.Approach.reduction
#print axioms Fortress.Approach.afterKnight
#print axioms Fortress.Approach.afterPawn
#print axioms Fortress.Approach.from_contacts
#print axioms Fortress.Approach.conditional_both
#print axioms ThreeCapture.Fourth.fourth
#print axioms ThreeCapture.Fourth.live
