import Mathlib

/-! Cancellation away from p. The common factors of p in the final
denominators can be discarded, since the product G already contains them. -/
namespace A262922.Sync

/-- A common non-p denominator at the end suffices. Here D clears each
initial scaled slope, F clears the non-p denominators at the end, and
G = P*W. The two final slopes are represented over (D*P*F). -/
theorem prime_free {a b u v A D P W F : ℕ}
    (pos : 0 < P) (posF : 0 < F)
    (first : (a+A*D)*P*F = P*W*u)
    (second : (b+A*D)*P*F = P*W*v)
    (small : a*F < W) (small' : b*F < W) : a = b := by
  have ha : (a+A*D)*F = W*u := by
    apply Nat.eq_of_mul_eq_mul_left pos
    linear_combination first
  have hb : (b+A*D)*F = W*v := by
    apply Nat.eq_of_mul_eq_mul_left pos
    linear_combination second
  have modEq : (a+A*D)*F ≡ (b+A*D)*F [MOD W] := by
    rw [ha,hb]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  rw [add_mul, add_mul] at modEq
  exact Nat.mul_right_cancel posF ((Nat.ModEq.add_right_cancel' _ modEq).eq_of_lt_of_lt small small')

/-- A prime larger than 2 cannot divide both designated moduli.
The argument works for any modulus greater than 2. -/
theorem two_positions {p i : ℕ} (hp : 2 < p) (first : p ∣ i) :
    ¬ p ∣ i+2 := by
  intro d
  have h := (Nat.dvd_add_iff_right first).mpr d
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) h)

/-- Odd divisors preserve parity under exact division. -/
theorem odd_division {x y g : ℕ} (hg : g%2 = 1) (e : x = g*y) : x%2 = y%2 := by
  rw [e,Nat.mul_mod,hg,one_mul,Nat.mod_mod]

/-- If no even gcd occurs at the two even endpoints, at least one
designated step has to divide. A triple starts at even modulus m. -/
theorem triple {m R x y z : ℕ} (even : m%2 = 0)
    (start : x%2 = 1) (stop : z%2 = 1)
    (left : y = x + m + R ∨ y%2 = x%2)
    (mid : z = y + (m+1) + R ∨ z%2 = y%2) :
    (R%2 = 0 → z ≠ y + (m+1) + R) ∧
    (R%2 = 1 → y ≠ x + m + R) := by
  rcases left with h | h <;> rcases mid with k | k <;> constructor <;> omega

/-- A negative history at K costs one congruence class, and can
only affect the single depth t equal to the valuation of K. -/
theorem history {p t k K : ℕ} (hp : 0 < p) (unit : ¬ p ∣ k)
    (congr : p^t*k ≡ K [MOD p^(t+1)]) : p^t ∣ K ∧ ¬ p^(t+1) ∣ K := by
  constructor
  · exact (congr.dvd_iff (pow_dvd_pow _ (by omega : t ≤ t+1))).mp (dvd_mul_right _ _)
  · intro h
    have d := (congr.dvd_iff (dvd_refl _)).mpr h
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne')] at d
    exact unit d

#print axioms prime_free
#print axioms two_positions
#print axioms odd_division
#print axioms triple
#print axioms history
end A262922.Sync
