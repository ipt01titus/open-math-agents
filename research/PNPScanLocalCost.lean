import Mathlib

/-! Arithmetic used in transferring fixed-exponent lower bounds through a
quasilinear output size and polylogarithmic cost per requested input bit. -/
namespace ScanLocalCost
open Filter Real Asymptotics
open scoped Topology

theorem absorb (c d r : ℝ) (gap : c < d) :
    ∀ᶠ x : ℝ in atTop, x^c * (Real.log x)^r ≤ x^d := by
  have sm := isLittleO_log_rpow_rpow_atTop r (sub_pos.mpr gap)
  filter_upwards [sm.bound (by norm_num : (0:ℝ)<1),eventually_ge_atTop (1:ℝ)] with x hx h1
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg h1
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg hx0.le _),one_mul] at hx
  calc
    _ ≤ x^c * x^(d-c) := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hx0.le _)
    _ = x^d := by rw [← Real.rpow_add hx0]; congr 1; ring

theorem time_slack (c d k j : ℝ) (gap : c<d) :
    ∀ᶠ x : ℝ in atTop, (x*(Real.log x)^k)^c * (Real.log x)^j ≤ x^d := by
  filter_upwards [absorb c d (k*c+j) gap,eventually_gt_atTop (1:ℝ)] with x h hx
  have pos : 0 < x := by linarith
  have hl := Real.log_pos hx
  simpa only [Real.mul_rpow pos.le (Real.rpow_nonneg hl.le _),
    ← Real.rpow_mul hl.le,mul_assoc,← Real.rpow_add hl] using h

theorem example_exponent : (9/5 : ℝ)^3 - (9/5 : ℝ)^2 - 2*(9/5 : ℝ) + 1 = -1/125 := by norm_num

theorem padded_enumeration {m n cost : ℕ} (h : 2^m ≤ n) :
    2^m * cost ≤ n * cost := Nat.mul_le_mul_right _ h

#print axioms absorb
#print axioms time_slack
#print axioms example_exponent
end ScanLocalCost
