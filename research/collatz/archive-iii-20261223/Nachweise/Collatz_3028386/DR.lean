import Std
namespace DR
theorem drBudget (c u g n : Nat) (h : 1000*c ≤ 585*u) (hu : u ≤ g)
    (ht : n = c+g) : 1585*c ≤ 585*n := by omega
theorem drStart (x m : Nat) (h : 0 < x) (hb : m ∣ x) : m ≤ x := Nat.le_of_dvd h hb

theorem strip (a b t : Nat) (h : Nat.gcd a b = 1) (hd : a ∣ b*t) : a ∣ t := by
  have g := Nat.dvd_gcd (Nat.dvd_mul_right a t) hd
  rw [Nat.gcd_mul_right, h, Nat.one_mul] at g
  exact g

theorem separate (L u s t : Nat) (hs : 0 < s) (ht : 0 < t)
    (h : 3^u*s = 2^L*t) : 2^L ≤ s ∧ 3^u ≤ t := by
  have cop : Nat.gcd (2^L) (3^u) = 1 := by
    apply Nat.gcd_pow_left_of_gcd_eq_one
    rw [Nat.gcd_comm]
    apply Nat.gcd_pow_left_of_gcd_eq_one
    decide
  constructor
  · exact drStart s _ hs (strip _ _ _ cop (by rw [h]; exact Nat.dvd_mul_right _ _))
  · exact drStart t _ ht (strip _ _ _ (by rw [Nat.gcd_comm]; exact cop)
      (by rw [← h]; exact Nat.dvd_mul_right _ _))

theorem ceilingStep (b p q : Nat) (hb : b + p ≤ q) (hp : 0 < p) :
    3*b + p + 2*p ≤ 3*q ∧ b+2*p ≤ 3*q := by omega

theorem boundary (x v h m : Nat) (hb : h ≤ v+x) (hc : 2*v ≤ h)
    (hm : m ≤ v) : h ≤ 2*x ∧ m ≤ x := by omega

theorem gapPrice (a e p c k : Nat) (h : c+a ≤ a+e+(3*k+2)*p) :
    c ≤ e+(3*k+2)*p := by omega

set_option exponentiation.threshold 1100 in
set_option maxRecDepth 8192 in
theorem decimal : 3^200 < 2^317 ∧ 3^630 < 2^1000 ∧ 3^631 > 2^1000 := by decide
#print axioms separate
#print axioms decimal
end DR
