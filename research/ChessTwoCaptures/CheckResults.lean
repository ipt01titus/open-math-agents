import TwoCaptures

open OMA.S_wp_first_move_advantage_in_chess FirstCapture

-- Restate the target using the previously published, unchanged stage test.
example : ∀ d : Color, FirstCapture.stages d 2 initial := TwoCapture.stage_two
example : (∀ d : Color, Through d (Through d (Unmated d)) initial) :=
  fun d => TwoCapture.stage_two d

#check TwoCapture.stage_two
#check TwoCapture.both_sides
#print axioms TwoCapture.arrived
#print axioms TwoCapture.benign
#print axioms TwoCapture.blocked_congr
#print axioms TwoCapture.blocked_except
#print axioms TwoCapture.both_sides
#print axioms TwoCapture.empty
#print axioms TwoCapture.forbidden
#print axioms TwoCapture.harmless_congr
#print axioms TwoCapture.hits
#print axioms TwoCapture.inbound
#print axioms TwoCapture.noD
#print axioms TwoCapture.noKnight
#print axioms TwoCapture.notReach
#print axioms TwoCapture.oldFriend
#print axioms TwoCapture.outside
#print axioms TwoCapture.persist
#print axioms TwoCapture.quiet
#print axioms TwoCapture.safe
#print axioms TwoCapture.safeExcept
#print axioms TwoCapture.shut_congr
#print axioms TwoCapture.stage_two
#print axioms TwoCapture.start
#print axioms TwoCapture.stranded
#print axioms TwoCapture.strategy
#print axioms TwoCapture.strong_start
#print axioms TwoCapture.table
#print axioms TwoCapture.take
