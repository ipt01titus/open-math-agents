import Mathlib

/-! Local algebra behind the rank argument. All intercepts below are
rational. No S-unit theorem is assumed or formalized in this file. -/
namespace A262922.Units

/-- At the center of the two triples an addition takes place.
The variables u and v absorb the outer division factors. -/
theorem overlapping (u x y v s R a b : ℚ)
    (prev : s = u - x + a) (add : y = x + R - 1 - s)
    (next : v = y - (s + 1) + b) :
    u - 2*x + y = R - 1 - a ∧ x - 2*y + v = b - R ∧
    s = x - y + R - 1 := by
  constructor
  · linarith
  constructor <;> linarith

/-- Vanishing of a pair of terms in each of two triples. The finite
list of possibilities uses only the constants of the equations. -/
theorem paired_cancellation (u x y v L M : ℚ)
    (l : u - 2*x + y = L) (r : x - 2*y + v = M)
    (hl : u - 2*x = 0 ∨ u + y = 0 ∨ -2*x + y = 0)
    (hr : x - 2*y = 0 ∨ x + v = 0 ∨ -2*y + v = 0)
    (h₁ : L + 2*M ≠ 0) (h₂ : 2*L + M ≠ 0) (hx : x ≠ 0) :
    (x = 2*L ∧ y = L) ∨ (x = M ∧ y = L) ∨
    (x = -L/2 ∧ y = -L/4) ∨ (x = -L/2 ∧ y = -M/2) ∨
    (x = -M/4 ∧ y = -M/2) ∨ (x = M ∧ y = 2*M) := by
  rcases hl with h|h|h <;> rcases hr with k|k|k
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exfalso
    apply h₂
    linarith
  · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · right; right; left
    constructor <;> linarith
  · right; right; right; left
    constructor <;> linarith
  · exfalso
    apply h₁
    linarith
  · exfalso
    apply hx
    linarith
  · right; right; right; right; left
    constructor <;> linarith
  · right; right; right; right; right
    constructor <;> linarith

/-- The excluded coincidences include the exceptional offset R=3. -/
theorem constants (R L M : ℚ) (bound : 4 ≤ R)
    (left : L = -1 ∨ L = R-1) (right : M = -1 ∨ M = -R) :
    L + 2*M ≠ 0 ∧ 2*L + M ≠ 0 := by
  rcases left with l|l <;> rcases right with r|r <;>
    constructor <;> intro bad <;> linarith

/-- Two occurrences of the same normalized lane state differ by a
multiple of its reduced denominator. The intercept is scaled by q. -/
theorem same_residue (m j a q x y : ℕ) (red : Nat.Coprime a q)
    (eq : q*x + j*a = q*y + m*a) : q ∣ j-m := by
  have same : (j-m)*a = q*y-q*x := by
    rw [Nat.sub_mul]
    omega
  apply red.symm.dvd_of_dvd_mul_right
  rw [same]
  exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)

/-- A block of additions with a repeated state contains no intervening
growth of the denominator. -/
theorem unchanged (i j k : ℕ) (q : ℕ → ℕ)
    (chain : ∀ u v, i ≤ u → u ≤ v → v ≤ j → q u ∣ q v)
    (same : q i = q j) (ik : i ≤ k) (kj : k ≤ j) : q k = q i := by
  have l := chain i k le_rfl ik kj
  have r := chain k j ik kj le_rfl
  rw [← same] at r
  exact Nat.dvd_antisymm r l

/-- Before w first reaches zero it strictly increases on every division.
On an addition a positive incoming slope suffices. -/
theorem negative_progress (w s g : ℚ) (neg : w < 0) (pos : 0 ≤ s)
    (div : 1 < g) : w < (w+s)/g := by
  apply (lt_div_iff₀ (by linarith : 0 < g)).mpr
  nlinarith

#print axioms overlapping
#print axioms paired_cancellation
#print axioms constants
#print axioms same_residue
#print axioms unchanged
#print axioms negative_progress
end A262922.Units
