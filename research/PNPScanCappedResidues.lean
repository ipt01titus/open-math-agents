import Mathlib

/-! A capped set of residues suffices for avoiding fewer than cap forbidden
values. Injective arc labels and unions preserve this invariant. -/
namespace ScanCappedResidues
variable {α β : Type} [DecidableEq α] [DecidableEq β]
open Finset

abbrev Represents (k : ℕ) (small full : Finset α) :=
  small ⊆ full ∧ (small = full ∨ k ≤ small.card)

omit [DecidableEq α] in
theorem trans {k : ℕ} {a b c : Finset α} (ab : Represents k a b) (bc : Represents k b c) :
    Represents k a c := by
  refine ⟨ab.1.trans bc.1,?_⟩
  rcases ab.2 with rfl | big
  · exact bc.2
  · exact Or.inr big

theorem union {k : ℕ} {a b c d : Finset α} (ab : Represents k a b) (cd : Represents k c d) :
    Represents k (a ∪ c) (b ∪ d) := by
  refine ⟨union_subset_union ab.1 cd.1,?_⟩
  rcases ab.2 with h | h
  · rcases cd.2 with j | j
    · simp [h,j]
    · exact Or.inr (j.trans (card_le_card subset_union_right))
  · exact Or.inr (h.trans (card_le_card subset_union_left))

omit [DecidableEq α] in
theorem image {k : ℕ} {a b : Finset α} (ab : Represents k a b)
    (f : α → β) (inj : Function.Injective f) : Represents k (a.image f) (b.image f) := by
  refine ⟨image_subset_image ab.1,?_⟩
  rcases ab.2 with h | h
  · simp [h]
  · exact Or.inr (by simpa [card_image_of_injective a inj] using h)

omit [DecidableEq α] in
theorem avoids {k : ℕ} {a b forbidden : Finset α} (ab : Represents k a b)
    (limit : forbidden.card < k) :
    (∃ x ∈ a, x ∉ forbidden) ↔ ∃ x ∈ b, x ∉ forbidden := by
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,ab.1 hx,h⟩
  · intro h
    rcases ab.2 with rfl | big
    · exact h
    · exact exists_mem_notMem_of_card_lt_card (limit.trans_le big)

#print axioms trans
#print axioms union
#print axioms image
#print axioms avoids
end ScanCappedResidues
