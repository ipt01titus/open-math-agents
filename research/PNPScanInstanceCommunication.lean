import Mathlib
/-! Rectangle counting for protocols whose inputs are the two scan descriptions. -/
namespace ScanInstanceComm

/-- Two states on the complement diagonal cannot share a rejecting rectangle.
Any transcript of a deterministic two-party protocol has the rectangle property. -/
theorem transcripts {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (rejectLabel : Finset I → T)
    (crossing : ∀ a b, rejectLabel a = rejectLabel b →
      Disjoint a bᶜ ∧ Disjoint b aᶜ) : 2^(Fintype.card I) ≤ Fintype.card T := by
  classical
  have inj : Function.Injective rejectLabel := by
    intro a b eq
    obtain ⟨h1,h2⟩ := crossing a b eq
    apply Finset.Subset.antisymm
    · intro x ha
      by_contra hb
      exact Finset.disjoint_left.mp h1 ha (Finset.mem_compl.mpr hb)
    · intro x hb
      by_contra ha
      exact Finset.disjoint_left.mp h2 hb (Finset.mem_compl.mpr ha)
  simpa using Fintype.card_le_of_injective rejectLabel inj

theorem bit_cost {n c : ℕ} (label : Finset (Fin n) → Fin (2^c))
    (crossing : ∀ a b, label a = label b → Disjoint a bᶜ ∧ Disjoint b aᶜ) : n ≤ c := by
  have p := transcripts label crossing
  simp only [Fintype.card_fin] at p
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp p

#print axioms bit_cost
end ScanInstanceComm
