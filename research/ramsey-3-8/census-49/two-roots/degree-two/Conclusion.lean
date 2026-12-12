import Groups
import RCSeven

/-!
The degree-two branch depends only on Coverage. The other two branches
are unchanged from PR 273030. The final lower bound uses the 27-vertex
witness of the upstream R3 reduction, as in its proof of main.
-/
namespace TwoContacts
open SimpleGraph RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

theorem degree_two (cover : Coverage) : H1 :=
  degree_two_of_census RamseyCensus.complete6_17 (certificate_of_coverage cover)

theorem conditional_value (cover : Coverage) (three : H2) (four : H3) :
    classicalRamsey 3 8 = 28 := by
  have upper := upper_bound (degree_two cover) three four
  rw [classicalRamsey_eq_sInf]
  apply IsLeast.csInf_eq
  refine ⟨upper, ?_⟩
  intro n hn
  by_contra! smaller
  have mono : Monotone (fun m => IsGraphRamsey m 3 8) :=
    monotone_nat_of_le_succ fun m => IsGraphRamsey.succ m 3 8
  exact OMA.R_RamseyNumbers_ramsey_number_three_eight_R3.twentyseven_fails
    (mono (show n ≤ 27 by omega) hn)

#print axioms degree_two
#print axioms conditional_value
end TwoContacts
