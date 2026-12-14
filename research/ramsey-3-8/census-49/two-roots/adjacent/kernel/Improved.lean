import Adjacent
import Sharp

/-! The degree-three case now only needs 16-vertex seeds with at most 36 edges. -/
open Finset SimpleGraph RamseyNumbers Sixteen
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace NextRoot

def TightThree : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → 42 ≤ D.edgeFinset.card → D.edgeFinset.card ≤ 49 →
    D.degree y = 3 → (∀ u, D.degree y ≤ D.degree u) →
    (∀ u, D.degree u = D.degree y →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 16 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card ≤ 36) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (D.edgeFinset.card = 49 → ∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card


theorem drop37 (solve : TightThree) : Middle := by
  intro W I fw dw fi di D dec y M n num tri free lb ub dy mn mx seed maximal sizes column
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set W)
  have e : K.edgeFinset.card ≤ 36 := by
    by_contra! high
    have eq : K.edgeFinset.card = 37 := le_antisymm seed.2.2.2.1 high
    have small : D.edgeFinset.card ≤ 48 := by
      by_contra! bad
      have h : K.edgeFinset.card ≤ 36 := seed.2.2.2.2.1 (le_antisymm ub bad)
      omega
    obtain ⟨x,xy,dx⟩ := seed.2.2.2.2.2 eq y dy
    have cut : K.edgeFinset.card + (∑ z ∈ D.neighborFinset y, D.degree z) =
        D.edgeFinset.card := removed_eq D tri y
    have h := mx x (dx.trans dy.symm)
    exact adjacent D tri free y x dy dx xy (by omega) seed.1 seed.2.1 seed.2.2.1 high
  exact solve W I D y M n num tri free lb ub dy mn mx ⟨seed.1,seed.2.1,seed.2.2.1,e⟩
    maximal sizes column

theorem remaining (d3 : TightThree) (d4 : SmallCase) :
    classicalRamsey 3 8 = 28 := remaining_two (drop37 d3) d4

#print axioms drop37
#print axioms remaining
end NextRoot
