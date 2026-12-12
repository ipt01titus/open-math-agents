import Mathlib

/-! Arithmetic of shifted affine words, with modulus as time coordinate.
The signed projection is taken at a multiple of the product of two
least common multiples. The lemmas below do not assume periodicity. -/
namespace A262922.Clock
open Finset

/-- At offset i from B the actual constant gcd is also the common
divisor of the projected value, the offset and the divisor bound G. -/
theorem projection (B i x y g G : ℤ)
    (center : G ∣ B) (shift : G ∣ x - y) (bound : g ∣ G)
    (gx : g ∣ x) (gm : g ∣ B + i)
    (exactGcd : ∀ d : ℤ, d ∣ x → d ∣ B+i → d ∣ g) :
    ∀ d : ℤ, d ∣ g ↔ d ∣ y ∧ d ∣ i ∧ d ∣ G := by
  intro d
  constructor
  · intro h
    have dG := h.trans bound
    have dy := dvd_sub (h.trans gx) (dG.trans shift)
    have di := dvd_sub (h.trans gm) (dG.trans center)
    exact ⟨by simpa using dy, by simpa using di, dG⟩
  · rintro ⟨dy,di,dG⟩
    exact exactGcd d (by simpa using dvd_add (dG.trans shift) dy)
      (dvd_add (dG.trans center) di)

/-- Two actual occurrences which have the same projection have the
same divisor if both are ordinary. -/
theorem common_gcd (i y g h G : ℤ) (gp : 0 < g) (hp : 0 < h)
    (a : ∀ d : ℤ, d ∣ g ↔ d ∣ y ∧ d ∣ i ∧ d ∣ G)
    (b : ∀ d : ℤ, d ∣ h ↔ d ∣ y ∧ d ∣ i ∧ d ∣ G) : g = h := by
  have gh := (b g).mpr ((a g).mp (dvd_refl _))
  have hg := (a h).mpr ((b h).mp (dvd_refl _))
  exact le_antisymm (Int.le_of_dvd hp gh) (Int.le_of_dvd gp hg)

/-- The signed value after an update is determined by the common gcd.
Both additions and divisions are written without case splitting. -/
theorem next_value (x x' s s' B i R g c : ℚ)
    (actual : g*x' = x + c*(B+i+R)) (slope : g*s' = s+c) :
    g*(x'-B*s') = (x-B*s)+c*(i+R) := by
  linear_combination actual - B*slope

/-- Difference transport for words having the same operations.
One can scale the slopes by any common denominator. -/
theorem transport (k : ℕ) (u v g c : ℕ → ℤ)
    (hu : ∀ i < k, g i * u (i+1) = u i + c i)
    (hv : ∀ i < k, g i * v (i+1) = v i + c i) :
    u 0 - v 0 = (∏ i ∈ range k, g i) * (u k - v k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega)),
        prod_range_succ, mul_assoc, mul_sub (g k), hu k (by omega), hv k (by omega)]
    ring

/-- Backward propagation of denominator divisibility. -/
theorem integral_prefix (k j : ℕ) (s : ℕ → ℚ) (g c : ℕ → ℤ)
    (step : ∀ i < k, s i = (g i : ℚ)*s (i+1) - (c i : ℚ))
    (endInt : ∃ a : ℤ, (j : ℚ)*s k = a) :
    ∀ i ≤ k, ∃ a : ℤ, (j : ℚ)*s i = a := by
  induction k with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    exact this.symm ▸ endInt
  | succ k ih =>
    intro i hi
    by_cases h : i = k+1
    · exact h.symm ▸ endInt
    apply ih (fun t ht => step t (by omega)) _ i (by omega)
    obtain ⟨a,ha⟩ := endInt
    refine ⟨g k*a-(j:ℤ)*c k, ?_⟩
    push_cast
    rw [step k (by omega), ← ha]
    ring

/-- A common prefix ending just before the earlier of two resets.
Both scaled slopes are integers on the prefix. -/
theorem apart (k : ℕ) (j r : ℤ) (u v g c : ℕ → ℤ)
    (hu : ∀ i < k, g i * u (i+1) = u i + c i)
    (hv : ∀ i < k, g i * v (i+1) = v i + c i)
    (diff : u 0 ≠ v 0)
    (bounded : |u 0 - v 0| < 6*j*r)
    (lower : (2:ℤ)^(k/4) ≤ ∏ i ∈ range k, g i) :
    (2:ℤ)^(k/4) < 6*j*r := by
  have h := transport k u v g c hu hv
  have d : (∏ i ∈ range k, g i) ∣ |u 0 - v 0| := by
    rw [h, abs_mul, abs_of_nonneg (le_trans (by positivity : 0 ≤ (2:ℤ)^(k/4)) lower)]
    exact dvd_mul_right _ _
  exact lt_of_le_of_lt (lower.trans (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr diff)) d)) bounded

#print axioms projection
#print axioms common_gcd
#print axioms next_value
#print axioms transport
#print axioms integral_prefix
#print axioms apart
end A262922.Clock
