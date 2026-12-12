import Hints

/-!
For any two contacts covered by the same group, exhibit five independent
vertices avoiding both. Only coverage by a common group remains to check.
-/
namespace TwoContacts
open RamseyCensus Finset

def family (j : Fin seven.size) := groups[j.val]?.getD []
def candidates (j : Fin seven.size) := hints[j.val]?.getD []

def Covered (group : List Nat) (U : Finset X) : Prop :=
  ∃ m ∈ group, ∀ i ∈ U, m.testBit i.val = true

def Coverage : Prop :=
  ∀ (j : Fin seven.size) (T : Rows), (∀ i, Maximal (Stable seven[j]) (T i)) → Good seven[j] T →
    ∃ group ∈ family j, ∀ (U : Finset X) (A : Finset L),
      Feasible seven[j] T U A → Covered group U

def valid (g : Code) (s : List X) : Bool :=
  (s.toFinset.card == 5) && s.all (fun i => s.all (fun k => !(edge g i k)))

def away (m : Nat) (s : List X) : Bool := s.all (fun i => !(m.testBit i.val))

set_option maxHeartbeats 0 in
theorem checkedWitnesses : ∀ j : Fin seven.size, (candidates j).all (valid seven[j]) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem checkedPairs : ∀ j : Fin seven.size,
    (family j).all (fun r => r.all (fun m => r.all (fun n =>
      (candidates j).any (fun s => away m s && away n s)))) = true := by
  decide +kernel

lemma separates {m : Nat} {s : List X} {U : Finset X}
    (hm : ∀ i ∈ U, m.testBit i.val = true) (h : away m s) : Disjoint s.toFinset U := by
  apply Finset.disjoint_left.mpr
  intro i hi hu
  have b : (!(m.testBit i.val)) = true := List.all_eq_true.mp h i (List.mem_toFinset.mp hi)
  simp [hm i hu] at b

theorem certificate_of_coverage (cover : Coverage) : Certificates := by
  intro j T mx good U W A B fu fw
  obtain ⟨r,hr,incl⟩ := cover j T mx good
  obtain ⟨m,hm,hu⟩ := incl U A fu
  obtain ⟨n,hn,hw⟩ := incl W B fw
  have rows := List.all_eq_true.mp (checkedPairs j) r hr
  have row := List.all_eq_true.mp rows m hm
  obtain ⟨s,hs,apart⟩ := List.any_eq_true.mp (List.all_eq_true.mp row n hn)
  simp only [Bool.and_eq_true] at apart
  have ok := List.all_eq_true.mp (checkedWitnesses j) s hs
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.not_eq_true'] at ok
  refine ⟨s.toFinset,?_,ok.1,separates hu apart.1,separates hw apart.2⟩
  intro i hi k hk _
  exact ok.2 i (List.mem_toFinset.mp hi) k (List.mem_toFinset.mp hk)

#print axioms certificate_of_coverage
end TwoContacts
