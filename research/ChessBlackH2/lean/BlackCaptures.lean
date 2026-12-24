import BlackH2
import OwnOpening
import SharpOutcome

namespace BlackH2
open OMA.S_wp_first_move_advantage_in_chess OMA.R_wp_first_move_advantage_in_chess_R2

theorem exact_black_captures : H2 ↔ OwnCaptures.phases .black 15 initial :=
  exact_nonloss.trans (OwnCaptures.fifteen .black).symm

theorem first_black_capture : OwnCaptures.phases .black 1 initial :=
  OwnCaptures.first_own_capture .black

#print axioms exact_black_captures
#print axioms first_black_capture
#print axioms OwnCaptures.no_mate_after_fifteen
#print axioms OwnCaptures.Sharp.sharp
end BlackH2
