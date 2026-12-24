import OtherReductions
import KnightTest
import BlackCaptures
import ForcedComplete
import SearchBridge

/-! Axiom audit. These checks do not import a proof of H2. -/
#print axioms BlackH2.exact_nonloss
#print axioms BlackH2.exact_horizon
#print axioms BlackH2.exact_R1
#print axioms BlackH2.exact_R3
#print axioms BlackH2.counterexample_prefix
#print axioms BlackH2.seven_positions
#print axioms BlackH2.finite_test
#print axioms BlackH2.Knights.short_line
#print axioms BlackH2.Knights.restrict_white
#print axioms BlackH2.exact_counterexample
#print axioms BlackH2.test_each
#print axioms BlackH2.test_all
#print axioms BlackH2.test_counterexample
#print axioms BlackH2.single_lines
#print axioms BlackH2.finite_cover
#print axioms BlackH2.first_black_capture
#print axioms BlackH2.exact_black_captures
#print axioms OwnCaptures.no_mate_after_fifteen
#print axioms OwnCaptures.Sharp.sharp
#print axioms OwnCaptures.Forced.complete
