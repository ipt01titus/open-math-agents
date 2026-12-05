import Mathlib

/-! A conjunction of disjoint binary OR clauses has full matrix rank across
the cut separating all first literals from all second literals. -/
namespace ScanSubsetRank

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

theorem subset_sum_injective (c : Finset I → K)
    (h : ∀ t : Finset I, (∑ s : Finset I, if s ⊆ t then c s else 0) = 0)
    (t : Finset I) : c t = 0 := by
  induction t using Finset.strongInductionOn
  rename_i t ih
  have e := h t
  rw [Finset.sum_eq_single t] at e
  · simpa using e
  · intro s _ hne
    by_cases sub : s ⊆ t
    · simp [sub, ih s (Finset.ssubset_iff_subset_ne.mpr ⟨sub, hne⟩)]
    · simp [sub]
  · simp

theorem separation_rank {r : ℕ} (a : Finset I → Fin r → K) (b : Finset I → Fin r → K)
    (eqn : ∀ s t, (∑ j, a s j * b t j) = if s ⊆ t then 1 else 0) :
    2 ^ Fintype.card I ≤ r := by
  classical
  have indep : LinearIndependent K a := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply subset_sum_injective c
    intro t
    calc
      (∑ s : Finset I, if s ⊆ t then c s else 0) =
          ∑ s : Finset I, c s * (∑ j, a s j * b t j) := by
            apply Finset.sum_congr rfl
            intro s _
            rw [eqn]
            split_ifs <;> simp
      _ = ∑ j, (∑ s : Finset I, c s * a s j) * b t j := by
            simp_rw [Finset.mul_sum, ← mul_assoc, Finset.sum_mul]
            exact Finset.sum_comm
      _ = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            have hj := congrFun hc j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
            simp [hj]
  simpa using indep.fintype_card_le_finrank

#print axioms separation_rank
end ScanSubsetRank
