import WalkProof
import Conclusion
import Split0
import Split1
import Split2
import Split3
import Split4
import Split5
import Split6

/-!
Degree two is impossible in the two-root reduction of R(3,8).
Both the profile enumeration and the individual contact searches are
checked by the kernel. The other two cases remain explicit hypotheses.
-/
namespace TwoContacts.Kernel
open SimpleGraph RamseyNumbers RamseyCensus
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

theorem all_bases (j : Fin seven.size) : BaseCoverage j := by
  fin_cases j
  · exact base0
  · exact base1
  · exact base2
  · exact base3
  · exact base4
  · exact base5
  · exact base6

theorem coverage : Coverage := by
  intro j T mx good
  exact all_bases j T (fun i => (mx i).1) good

theorem degree_two_closed : H1 := TwoContacts.degree_two coverage

theorem remaining (three : H2) (four : H3) :
    classicalRamsey 3 8 = 28 :=
  TwoContacts.conditional_value coverage three four

#print axioms coverage
#print axioms degree_two_closed
#print axioms remaining
end TwoContacts.Kernel
