import Std
namespace DU

theorem duLoss (p q a b : Nat) (h : b ≤ a) : b*(p+q) ≤ a*p+b*q := by
  rw [Nat.mul_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right p h) _
theorem duCut (p q d : Nat) (h : p+q ≤ d) : p ≤ d := by omega

-- A chain of L rises beginning at an odd number y satisfies
-- 2^L * (last+1) = 3^L * (y+1).
theorem peak (L y last : Nat) (odd : 2 ∣ last+1)
    (chain : 2^L*(last+1) = 3^L*(y+1)) :
    2^(L+1) ∣ y+1 ∧ 3^L ≤ last := by
  have cop : Nat.gcd (2^(L+1)) (3^L) = 1 := by
    apply Nat.gcd_pow_left_of_gcd_eq_one
    rw [Nat.gcd_comm]
    apply Nat.gcd_pow_left_of_gcd_eq_one
    decide
  have hd : 2^(L+1) ∣ 3^L*(y+1) := by
    rw [← chain, Nat.pow_succ]
    exact Nat.mul_dvd_mul_left _ odd
  have g := Nat.dvd_gcd (Nat.dvd_mul_right (2^(L+1)) (y+1)) hd
  rw [Nat.gcd_mul_right, cop, Nat.one_mul] at g
  refine ⟨g, ?_⟩
  have ge := Nat.le_of_dvd (Nat.succ_pos y) g
  have h := Nat.mul_le_mul_left (3^L) ge
  rw [← chain, Nat.pow_succ, Nat.mul_left_comm] at h
  have he := Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide : 0 < 2))
  have hp := Nat.pow_pos (n:=L) (by decide : 0 < 3)
  omega

theorem early (m t L F : Nat) (hm : 0 < m)
    (len : 152992*m ≤ 1000000*L)
    (high : 415000*t + 584900*L ≤ 1000000*F + 18*m)
    (low : 1000*F ≤ 262*m)
    (fit : F+L ≤ t) :
    414*m < 1000*t ∧ 1000*t < 416*m ∧ 63*t < 100*F := by omega

theorem apart (m n : Nat) (h : m < n)
    (bound : min (580000*m) (415000*(n-m)) ≤ 1040*n) :
    500*m < n ∨ 997*n < 1000*m := by omega

set_option exponentiation.threshold 400 in
theorem constants : 2^84 < 3^53 ∧ 3^200 < 2^317 ∧
    1000000 < 8*(2*65536) ∧ 300*1000 < 732*415 := by decide
#print axioms peak
#print axioms early
#print axioms apart
end DU
