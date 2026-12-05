import Mathlib
/-! Sweep-and-halve verification of equality of two distances between marks. -/
namespace ScanMarkedOffsets

def verify : ℕ → ℕ → ℕ → Bool
  | 0, a, b => (a == 0) && (b == 0)
  | k+1, a, b => (a % 2 == b % 2) && verify k (a/2) (b/2)

theorem verify_iff (k a b : ℕ) : verify k a b = true ↔ a=b ∧ a < 2^k := by
  induction k generalizing a b with
  | zero => simp [verify]; omega
  | succ k ih => simp [verify,ih,pow_succ]; omega

theorem marked_inequality {I : Type} (x y : I → Bool) : x ≠ y ↔ ∃ i j, i=j ∧ x i ≠ y j := by
  classical
  constructor
  · intro hn
    by_contra! h
    exact hn (funext (fun i => h i i rfl))
  · rintro ⟨i,_,rfl,h⟩ rfl
    exact h rfl

#print axioms verify_iff
end ScanMarkedOffsets
