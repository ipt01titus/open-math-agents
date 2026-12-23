import Std
namespace DQ

theorem dqGrowth (x y : Nat) (h : 2*y ≤ 3*x+1) : 2*(y+1) ≤ 3*(x+1) := by omega
theorem dqCount (N L : Nat) (h : N ≤ L+(L+1)) : N ≤ 2*L+1 := by omega

-- Distinct initial odd states cannot realize the same word below this cap.
-- v is the total halving count, delta the positive input difference.
theorem separate (L v delta z : Nat) (h : 3^L * delta = 2^v * z)
    (even : 2 ∣ z) (pos : 0 < delta) : 2^(v+1) ≤ delta := by
  have hd : 2^(v+1) ∣ 3^L * delta := by
    rw [h, Nat.pow_succ]
    exact Nat.mul_dvd_mul_left _ even
  have hg : Nat.gcd (2^(v+1)) (3^L) = 1 := by
    apply Nat.gcd_pow_left_of_gcd_eq_one
    rw [Nat.gcd_comm]
    apply Nat.gcd_pow_left_of_gcd_eq_one
    decide
  have g := Nat.dvd_gcd (Nat.dvd_mul_right (2^(v+1)) delta) hd
  rw [Nat.gcd_mul_right, hg, Nat.one_mul] at g
  exact Nat.le_of_dvd pos g

theorem doubled (i j k : Nat) (h : i < j) (hj : j ≤ k+1) :
    i + 2*(j-i) ≤ 2*k+2 := by omega

-- A group of a stretches with b full windows contributes at most this many matches.
theorem groupBound (a L b w : Nat) (hb : b ≤ L+1)
    (hw : w ≤ a*(L-1) + b) : w ≤ a*(L-1) + L + 1 := by omega


set_option exponentiation.threshold 1100 in
set_option maxRecDepth 8192 in
theorem constants : 3^631 > 2^1000 ∧ 4^241 > 3^241*2^100 ∧ 3^200 < 2^317 ∧ 585*482 < 282000 := by decide

#print axioms constants
#print axioms separate
end DQ
