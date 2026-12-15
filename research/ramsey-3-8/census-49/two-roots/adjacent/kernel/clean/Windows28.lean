import RowDistance
import Cut36

/-! A smaller, uniform search predicate for the two outstanding cases. -/
open Finset SimpleGraph RamseyNumbers RootCount
namespace CleanRoot

theorem at_least_four {V I : Type} [Fintype I] [DecidableEq V] [DecidableEq I]
    (D : SimpleGraph V) (M : I → Finset V) (num : Fintype.card I = 7)
    (stable : ∀ i, Dᶜ.IsClique (M i))
    (lim : TwoContacts.Limit D M) (sep : Spaced M) (i : I) :
    4 ≤ (M i).card := by
  let J := (univ : Finset I).erase i
  have n : J.card = 6 := by simp [J,num]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < J.card by omega)
  have lo : 3 ≤ (M i).card :=
    (sep i j (mem_erase.mp hj).1.symm).1.trans (card_le_card sdiff_subset)
  by_contra! h
  have miss (k : I) (hk : k ∈ J) : Disjoint (M k) (M i) := by
    have e := (sep i k (mem_erase.mp hk).1.symm).1
    have t := card_sdiff_add_card_inter (M i) (M k)
    exact Disjoint.symm (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  have := lim J (M i) (stable i) miss
  omega

/-- Only families with admissible rows and pair distances need to be considered.
The final parameter bounds how many rows a witness may use. -/
def Window (d e r : ℕ) : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → 42 ≤ D.edgeFinset.card → D.edgeFinset.card ≤ 49 →
    D.degree y = d → (∀ u, D.degree y ≤ D.degree u) →
    (∀ u, D.degree u = D.degree y →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 19 - d ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card ≤ e) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (48 ≤ D.edgeFinset.card → ∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    Spaced M → (∀ i, 4 ≤ (M i).card ∧ Eligible D (M i)) →
    ∃ (J : Finset I) (S : Finset V), J.card ≤ r ∧ Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card

theorem below_of_window {r : ℕ} (solve : Window 3 35 r) : Below36 := by
  intro V I fv dv fi di D dec y M n num tri free lb ub dy mn mx seed maximal sizes column
  by_contra no
  have lim : TwoContacts.Limit D M := by
    intro J S st miss
    by_contra! h
    exact no ⟨J,S,st,miss,h⟩
  have rows := fun i => (maximal i).1
  obtain ⟨sep,good⟩ := spacing D M n num tri free rows lim
  obtain ⟨J,S,_,st,miss,big⟩ := solve V I D y M n num tri free lb ub dy mn mx seed
    maximal sizes column sep (fun i => ⟨at_least_four D M num rows lim sep i,good i⟩)
  exact no ⟨J,S,st,miss,big⟩

theorem four_of_window {r : ℕ} (solve : Window 4 30 r) : Four := by
  intro V I fv dv fi di D dec y M n num tri free lb ub dy mn mx seed maximal sizes column
  by_contra no
  have lim : TwoContacts.Limit D M := by
    intro J S st miss
    by_contra! h
    exact no ⟨J,S,st,miss,h⟩
  have rows := fun i => (maximal i).1
  obtain ⟨sep,good⟩ := spacing D M n num tri free rows lim
  obtain ⟨J,S,_,st,miss,big⟩ := solve V I D y M n num tri free lb ub dy mn mx seed
    maximal sizes column sep (fun i => ⟨at_least_four D M num rows lim sep i,good i⟩)
  exact no ⟨J,S,st,miss,big⟩

theorem by_windows {r s : ℕ} (small : Window 3 35 r) (four : Window 4 30 s) :
    classicalRamsey 3 8 = 28 :=
  remaining (below_of_window small) (four_of_window four)

#print axioms at_least_four
#print axioms below_of_window
#print axioms four_of_window
#print axioms by_windows
end CleanRoot
