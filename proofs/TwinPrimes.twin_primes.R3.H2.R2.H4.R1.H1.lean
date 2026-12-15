import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R2_H4_R1
import Mathlib

-- Credit: @ipt01titus
/-
Upper bound for the reciprocal mass of rough primes and semiprimes.
The cumulative sums H count at most k factors, including repetitions
and the unit. Mark a prime power d using the von Mangoldt function.
Dropping the exact multiplicity of the mark costs nothing for an
upper bound, since the complementary factor has at most k-1 factors.
A delayed integral inequality gives an elementary majorant at level 6.

The auxiliary estimates, divisor switch, staircase integrals and
cutoff limits below are reused or adapted from @mattdax. The original
elementary Mertens estimates credit @deetilya, @Oceanswave and contributors.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/TwinPrimes.twin_primes.R3.H2.R2.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mse-511808.lean (via LTS Wiki)

section
section

namespace ShiftedPrimeBrun
open Finset Filter Real
open scoped BigOperators
noncomputable section
open scoped ArithmeticFunction.vonMangoldt

lemma log_factorial_eq_sum (n : ℕ) :
    log (n.factorial : ℝ) = ∑ i ∈ Ioc 0 n, log (i : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), ih,
      sum_Ioc_succ_top (Nat.zero_le n)]
    exact add_comm _ _

lemma log_factorial_eq_vonMangoldt_sum (n : ℕ) :
    log (n.factorial : ℝ) = ∑ d ∈ Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) := by
  rw [log_factorial_eq_sum]
  calc
    _ = ∑ i ∈ Ioc 0 n, ∑ d ∈ Ioc 0 n, if d ∣ i then Λ d else 0 := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_Ioc.mp hi
      rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hi'.1, (Nat.le_of_dvd hi'.1 hd).trans hi'.2⟩, hd⟩
      · exact fun ⟨_, hd⟩ => ⟨hd, hi'.1.ne'⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

def mangoldtSum (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)

lemma mangoldtSum_bounds {n : ℕ} (hn : 0 < n) :
    log (n : ℝ) - 1 ≤ mangoldtSum n ∧ mangoldtSum n ≤ log (n : ℝ) + 7 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : (n : ℝ) * log (n : ℝ) - n ≤ log (n.factorial : ℝ) := by
    have h := Stirling.le_log_factorial_stirling hn.ne'
    have hπ : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.pi_gt_three])
    linarith [log_natCast_nonneg n]
  have h₂ : log (n.factorial : ℝ) ≤ (n : ℝ) * log (n : ℝ) := by
    rw [log_factorial_eq_sum]
    calc
      _ ≤ ∑ _ ∈ Ioc 0 n, log (n : ℝ) := sum_le_sum fun d hd =>
        log_le_log (by exact_mod_cast (mem_Ioc.mp hd).1) (by exact_mod_cast (mem_Ioc.mp hd).2)
      _ = _ := by simp
  have hψ : ∑ d ∈ Ioc 0 n, Λ d ≤ 7 * (n : ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) hnR.le
    simp only [Chebyshev.psi, Nat.floor_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]) hnR.le)
  have he : (n : ℝ) * mangoldtSum n = ∑ d ∈ Ioc 0 n, Λ d * ((n : ℝ) / d) := by
    rw [mangoldtSum, mul_sum]
    apply sum_congr rfl
    intro d hd
    ring
  have hl : log (n.factorial : ℝ) ≤ (n : ℝ) * mangoldtSum n := by
    rw [he, log_factorial_eq_vonMangoldt_sum]
    exact sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
  have hu : (n : ℝ) * mangoldtSum n ≤ log (n.factorial : ℝ) + ∑ d ∈ Ioc 0 n, Λ d := by
    rw [he, log_factorial_eq_vonMangoldt_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    rw [← mul_add_one]
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    have hdpos := (mem_Ioc.mp hd).1
    rw [div_le_iff₀ (by exact_mod_cast hdpos)]
    have h := (Nat.lt_mul_div_succ n hdpos).le
    exact_mod_cast (by simpa [mul_comm] using h : n ≤ (n / d + 1) * d)
  constructor <;> apply le_of_mul_le_mul_left _ hnR <;> linarith
end
end ShiftedPrimeBrun
end
end

section
namespace TwinBilinear
open Filter Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma log_nat : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
end
end TwinBilinear
end

section
namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory

def cap (t : ℝ) := ⌊Real.exp t⌋₊

lemma cap_mono : Monotone cap :=
  fun _ _ h => Nat.floor_mono (Real.exp_le_exp.mpr h)

lemma below_cap {t : ℝ} {d : ℕ} (hd : 0 < d) :
    d ≤ cap t ↔ Real.log d ≤ t := by
  rw [cap,Nat.le_floor_iff (Real.exp_pos _).le,Real.log_le_iff_le_exp (by positivity)]

lemma cap_top : Tendsto cap atTop atTop :=
  tendsto_nat_floor_atTop.comp Real.tendsto_exp_atTop

lemma cap_pos {t : ℝ} (ht : 0 ≤ t) : 1 ≤ cap t :=
  (below_cap one_pos).mpr (by simpa)
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory

lemma cap_log {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - Real.log (cap t) ∧ t - Real.log (cap t) ≤ 1 := by
  have hu := cap_pos ht
  have hh : (1:ℝ) ≤ cap t := by exact_mod_cast hu
  have hp : 0 < (cap t:ℝ) := by linarith
  have hs : Real.exp t ≤ 2*(cap t:ℝ) := by
    have h : Real.exp t < (cap t:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have he := Real.log_le_log (Real.exp_pos _) hs
  rw [Real.log_exp,Real.log_mul (by norm_num) hp.ne'] at he
  exact ⟨sub_nonneg.mpr ((below_cap hu).mp le_rfl),by linarith [Real.log_two_lt_d9]⟩
end
end TwinSelberg
end

section
namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory

def scale (r : ℝ) (x : ℕ) := r * Real.log x

lemma scale_top {r : ℝ} (hr : 0 < r) : Tendsto (scale r) atTop atTop :=
  log_nat.const_mul_atTop hr
end
end TwinSelberg
end

section
namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg
open TwinBilinear (log_nat)
open ShiftedPrimeBrun (mangoldtSum mangoldtSum_bounds)
open scoped Topology
noncomputable section

def cutoff (r : ℝ) (x : ℕ) := cap (scale r x)

lemma cutoff_top {r : ℝ} (h : 0 < r) : Tendsto (cutoff r) atTop atTop :=
  cap_top.comp (scale_top h)

lemma cutoff_mono {s t : ℝ} (h : s ≤ t) (x : ℕ) : cutoff s x ≤ cutoff t x :=
  cap_mono (mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg x))

lemma cutoff_bound {r : ℝ} (h : 0 ≤ r) (x : ℕ) : Real.log (cutoff r x) ≤ r*Real.log x :=
  sub_nonneg.mp (cap_log (mul_nonneg h (Real.log_natCast_nonneg x))).1

lemma cutoff_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℕ => Real.log (cutoff r x)/Real.log x) atTop (𝓝 r) := by
  have h := (tendsto_const_nhds (x:=r)).sub (tendsto_inv_atTop_zero.comp log_nat)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [log_nat.eventually_gt_atTop 0] with x hl
    have hd := (cap_log (mul_pos hr hl).le).2
    rw [le_div_iff₀ hl,Function.comp_apply,sub_mul,inv_mul_cancel₀ hl.ne']
    exact sub_le_comm.mp hd
  filter_upwards [log_nat.eventually_gt_atTop 0] with x hl
  exact (div_le_iff₀ hl).mpr (cutoff_bound hr.le x)
end
end TwinLinear
end
namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def Free (z n : ℕ) : Prop := ∀ p ∈ z.primesLE, ¬ p ∣ n

def sift (z x : ℕ) := (Icc 1 x).filter (Free z)

lemma mem_sift {z x n : ℕ} : n ∈ sift z x ↔ (0 < n ∧ n ≤ x) ∧ Free z n := by
  simp [sift,Nat.lt_iff_add_one_le]

lemma Free.one (z : ℕ) : Free z 1 :=
  fun _ hp => (Nat.mem_primesLE.mp hp).2.not_dvd_one

lemma Free.of_dvd {z n d : ℕ} (hn : Free z n) (hd : d ∣ n) : Free z d :=
  fun p hp h => hn p hp (h.trans hd)

lemma Free.mul {z m n : ℕ} (hm : Free z m) (hn : Free z n) : Free z (m*n) :=
  fun p hp h => ((Nat.mem_primesLE.mp hp).2.dvd_mul.mp h).elim (hm p hp) (hn p hp)

lemma Free.coprime {z d a : ℕ} (hd : Free z d) (ha : a ∈ (z+1).smoothNumbers) :
    d.Coprime a := by
  refine Nat.coprime_of_dvd fun q hq h1 h2 => hd q (Nat.mem_primesLE.mpr ⟨?_,hq⟩) h1
  exact Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp ha q hq h2)

lemma Free.large {z d p : ℕ} (hd : Free z d) (hp : p.Prime) (h : p ∣ d) : z < p :=
  lt_of_not_ge fun h' => hd p (Nat.mem_primesLE.mpr ⟨h',hp⟩) h

lemma sift_harmonic {z x : ℕ} (hz : 0 < z) (hx : 0 < x) :
    (∑ d ∈ sift z x, 1/(d:ℝ)) * Real.log z ≤ 1+Real.log x+Real.log z := by
  let T := (sift z x) ×ˢ (Icc 1 z)
  let f : ℕ × ℕ → ℕ := fun i => i.1*i.2
  have hf : ∀ i ∈ T, ∀ j ∈ T, f i = f j → i.1 ∣ j.1 := by
    intro i hi j hj he
    have hi' := (mem_sift.mp (mem_product.mp hi).1).2
    obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_product.mp hj).2
    exact (hi'.coprime (Nat.mem_smoothNumbers_of_lt ha (Nat.lt_succ_of_le hb))).dvd_of_dvd_mul_right
      (show i.1 ∣ f j from he ▸ dvd_mul_right _ _)
  have hi : Set.InjOn f T := by
    rintro ⟨d,a⟩ hu ⟨e,b⟩ hv he
    have eq : d=e := Nat.dvd_antisymm (hf _ hu _ hv he) (hf _ hv _ hu he.symm)
    subst e
    exact Prod.ext rfl (Nat.mul_left_cancel (mem_sift.mp (mem_product.mp hu).1).1.1 he)
  have hs : T.image f ⊆ Icc 1 (x*z) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hd,ha⟩ := mem_product.mp hi
    obtain ⟨hh,hu⟩ := (mem_sift.mp hd).1
    obtain ⟨hb,hb'⟩ := mem_Icc.mp ha
    exact mem_Icc.mpr ⟨Nat.mul_pos hh hb,Nat.mul_le_mul hu hb'⟩
  have ht : Real.log z ≤ ∑ a ∈ Icc 1 z, 1/(a:ℝ) := by
    have hh := (Real.log_le_log (by positivity : 0 < (z:ℝ))
      (show (z:ℝ) ≤ ↑(z+1:ℕ) by simp)).trans (log_add_one_le_harmonic z)
    rw [harmonic_eq_sum_Icc] at hh
    simpa [one_div] using hh
  have hx' := harmonic_le_one_add_log (x*z)
  rw [harmonic_eq_sum_Icc,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),←add_assoc] at hx'
  push_cast at hx'
  refine (mul_le_mul_of_nonneg_left ht (sum_nonneg fun i _ => by positivity)).trans ?_
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => (n:ℝ)⁻¹)
    hs (fun _ _ _ => by positivity)).trans hx')
  rw [sum_image hi]
  rw [sum_mul_sum]
  simp only [T,f,sum_product,Nat.cast_mul,one_div,mul_inv_rev,mul_comm,le_refl]
end
end TwinInteger
section
namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {K x n : ℕ}

lemma free_iff {z : ℕ} (hn : 1 < n) : Free z n ↔ z < n.minFac := by
  constructor
  · exact fun h => h.large (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)
  intro h p hp hd
  exact (not_le.mpr h) ((Nat.minFac_le_of_dvd (Nat.mem_primesLE.mp hp).2.two_le hd).trans
    (Nat.mem_primesLE.mp hp).1)
end
end TwinInteger
end

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift)
open TwinLinear (cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ} {a b : ℝ} {k : ℕ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)
open ShiftedPrimeBrun (mangoldtSum mangoldtSum_bounds)

def area (f : ℝ → ℝ) (t : ℝ) := ∫ v in (0:ℝ)..t, f v

lemma area_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (area f) :=
  intervalIntegral.continuous_primitive hf.intervalIntegrable 0

lemma area_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (area f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

def limitN (z : ℕ) (t : ℝ) := cap (t * Real.log z)

def R (z : ℕ) (t : ℝ) := ∑ n ∈ sift z (limitN z t), 1/(n:ℝ)

def loc (z n : ℕ) := Real.log n / Real.log z

lemma loc_nn (z n : ℕ) : 0 ≤ loc z n :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

lemma at_limit (hz : 0 < Real.log z) (hn : 0 < n) :
    n ≤ limitN z t ↔ loc z n ≤ t := by
  rw [limitN,below_cap hn,loc,div_le_iff₀ hz]

lemma R_begin (hz : 1 < z) (ht : 0 ≤ t) (hu : t ≤ 1) : R z t = 1 := by
  have hh : sift z (limitN z t) = {1} := by
    ext n
    rw [mem_sift,mem_singleton]
    constructor
    · rintro ⟨⟨hp,hi⟩,hf⟩
      by_contra hn
      have hh := (TwinInteger.free_iff (by omega : 1 < n)).mp hf
      have hb := (below_cap hp).mp hi
      have hl := Real.log_lt_log (by exact_mod_cast (show 0 < z by omega))
        (Nat.cast_lt.mpr (hh.trans_le (Nat.minFac_le (by omega))))
      exact hl.not_ge (hb.trans (mul_le_of_le_one_left (Real.log_natCast_nonneg _) hu))
    · rintro rfl
      exact ⟨⟨by decide,cap_pos (mul_nonneg ht (Real.log_natCast_nonneg _))⟩,Free.one _⟩
  simp [R,hh]

lemma R_upper (hz : 1 < z) (hl : 1 ≤ Real.log z) (ht : 0 ≤ t) : R z t ≤ t+2 := by
  have hh := mul_nonneg ht (Real.log_natCast_nonneg z)
  have h := TwinInteger.sift_harmonic (by omega : 0 < z) (cap_pos hh)
  apply le_of_mul_le_mul_right _ (by linarith : 0 < Real.log z)
  unfold R limitN
  linarith only [h,(cap_log hh).1,hl]

def stair (z : ℕ) (t : ℝ) (n : ℕ) :=
  (Set.Icc (loc z n) t).indicator (fun _ => 1/(n:ℝ))

lemma stair_int (ht : 0 ≤ t) (z n : ℕ) :
    IntervalIntegrable (stair z t n) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  exact MeasureTheory.IntegrableOn.indicator
    (MeasureTheory.integrableOn_const (hs:=isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc

lemma stair_area (ht : 0 ≤ t) (hu : t ≤ u) (z n : ℕ) :
    area (stair z u n) t = max (t-loc z n) 0 / n := by
  rw [area,integral_of_le ht,←MeasureTheory.integral_Icc_eq_integral_Ioc,stair,
    MeasureTheory.setIntegral_indicator measurableSet_Icc,Set.Icc_inter_Icc,
    MeasureTheory.setIntegral_const,smul_eq_mul,Real.volume_real_Icc,
    sup_eq_right.mpr (loc_nn z n),inf_eq_left.mpr hu,mul_one_div]

def primePower (z x : ℕ) := ∑ d ∈ sift z x, (vonMangoldt d)/d

lemma pp_above (hz : 0 < z) (hx : z ≤ x) :
    primePower z x ≤ Real.log x - Real.log z + 8 := by
  have hs : (sift z x).filter (fun d => 1 < d) ⊆ Ioc z x := by
    intro d hd
    obtain ⟨hm,hd⟩ := mem_filter.mp hd
    obtain ⟨⟨_,hu⟩,hf⟩ := mem_sift.mp hm
    exact mem_Ioc.mpr ⟨((TwinInteger.free_iff hd).mp hf).trans_le
      (Nat.minFac_le (by omega)),hu⟩
  have he : primePower z x ≤ ∑ d ∈ Ioc z x, (vonMangoldt d)/d := by
    rw [primePower,←sum_filter_of_ne (p:=fun d => 1 < d)]
    · exact sum_le_sum_of_subset_of_nonneg hs (fun d _ _ =>
        div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
    intro d hd h
    have hp := (mem_sift.mp hd).1.1
    by_contra! hh
    have : d = 1 := by omega
    simp [this,vonMangoldt_apply_one] at h
  have hi : Ioc z x = Ioc 0 x \ Ioc 0 z := by
    ext n
    rw [Finset.mem_sdiff,mem_Ioc,mem_Ioc,mem_Ioc]
    omega
  rw [hi,sum_sdiff_eq_sub (Ioc_subset_Ioc_right hx)] at he
  have ht := (mangoldtSum_bounds (hz.trans_le hx)).2
  have hl := (mangoldtSum_bounds hz).1
  unfold mangoldtSum at ht hl
  linarith only [ht,hl,he]

lemma pp_zero (hx : x ≤ z) : primePower z x = 0 := by
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨⟨hp,hu⟩,hf⟩ := mem_sift.mp hd
  have hi : d = 1 := by
    by_contra h
    have hh := (TwinInteger.free_iff (by omega : 1 < d)).mp hf
    exact hh.not_ge ((Nat.minFac_le (by omega)).trans (hu.trans hx))
  rw [hi,vonMangoldt_apply_one,zero_div]


lemma pp_bound (hz : 1 < z) (ht : 0 ≤ t) :
    primePower z (limitN z t) ≤ max (t-1) 0 * Real.log z + 8 := by
  rcases le_total z (limitN z t) with h|h
  · have hl := Real.log_natCast_nonneg z
    have hu := (cap_log (mul_nonneg ht hl)).1
    have hb := mul_le_mul_of_nonneg_right (le_max_left (t-1) 0) hl
    have he := pp_above (by omega : 0 < z) h
    unfold limitN at *
    linarith only [hu,hb,he]
  rw [pp_zero h]
  exact add_nonneg (mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg _)) (by norm_num)

lemma factor_out (hz : 0 < Real.log z) (hm : 0 < m) (hd : 0 < d) :
    m*d ≤ limitN z t ↔ d ≤ limitN z (t-loc z m) := by
  rw [at_limit hz (Nat.mul_pos hm hd),at_limit hz hd,loc,loc,loc,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity),add_div]
  constructor <;> intro h <;> linarith

lemma product_sift {a b : ℕ} (hm : m ∈ sift z x) (ha : a*b=m) :
    a ∈ sift z x ∧ Free z b ∧ 0 < b := by
  obtain ⟨⟨hp,hu⟩,hf⟩ := mem_sift.mp hm
  have had : a ∣ m := ⟨b,ha.symm⟩
  have hbd : b ∣ m := ⟨a,by rw [mul_comm,ha]⟩
  exact ⟨mem_sift.mpr ⟨⟨Nat.pos_of_dvd_of_pos had hp,(Nat.le_of_dvd hp had).trans hu⟩,
    hf.of_dvd had⟩,hf.of_dvd hbd,Nat.pos_of_dvd_of_pos hbd hp⟩

lemma divisor_swap (hz : 0 < Real.log z) (t : ℝ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ sift z (limitN z t), ∑ d ∈ n.divisors, f n d) =
      ∑ m ∈ sift z (limitN z t), ∑ d ∈ sift z (limitN z (t-loc z m)), f (m*d) d := by
  rw [sum_sigma' _ (fun n : ℕ => n.divisors) f,
    sum_sigma' _ (fun m : ℕ => sift z (limitN z (t-loc z m))) (fun m d => f (m*d) d)]
  refine sum_bij' (fun q _ => ⟨q.1/q.2,q.2⟩) (fun r _ => ⟨r.1*r.2,r.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,d⟩ h
    obtain ⟨hn,hd⟩ := mem_sigma.mp h
    have he := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
    obtain ⟨hm,hf,hp⟩ := product_sift hn he
    refine mem_sigma.mpr ⟨hm,mem_sift.mpr ⟨⟨hp,?_⟩,hf⟩⟩
    exact (factor_out hz (mem_sift.mp hm).1.1 hp).mp (he.trans_le (mem_sift.mp hn).1.2)
  · rintro ⟨m,d⟩ h
    obtain ⟨hm,hd⟩ := mem_sigma.mp h
    obtain ⟨⟨hp,_⟩,hf⟩ := mem_sift.mp hm
    obtain ⟨⟨hd0,hdu⟩,hdf⟩ := mem_sift.mp hd
    exact mem_sigma.mpr ⟨mem_sift.mpr ⟨⟨Nat.mul_pos hp hd0,(factor_out hz hp hd0).mpr hdu⟩,
      hf.mul hdf⟩, Nat.mem_divisors.mpr ⟨dvd_mul_left d m,(Nat.mul_pos hp hd0).ne'⟩⟩
  · rintro ⟨n,d⟩ h
    have he := Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
    change (⟨n/d*d,d⟩ : Σ _ : ℕ, ℕ) = _
    rw [he]
  · rintro ⟨m,d⟩ h
    have hd : 0 < d := (mem_sift.mp (mem_sigma.mp h).2).1.1
    change (⟨m*d/d,d⟩ : Σ _ : ℕ, ℕ) = _
    rw [Nat.mul_div_cancel m hd]
  · rintro ⟨n,d⟩ h
    change f n d = f (n/d*d) d
    rw [Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_sigma.mp h).2).1]

def slice (z k : ℕ) (t : ℝ) := (sift z (limitN z t)).filter (fun n => cardFactors n ≤ k)

def H (z k : ℕ) (t : ℝ) := ∑ n ∈ slice z k t, 1/(n:ℝ)

lemma slice_mem : n ∈ slice z k t ↔ n ∈ sift z (limitN z t) ∧ cardFactors n ≤ k :=
  mem_filter

lemma H_nn (z k : ℕ) (t : ℝ) : 0 ≤ H z k t := sum_nonneg fun _ _ => by positivity

lemma H_le (z k : ℕ) (t : ℝ) : H z k t ≤ R z t :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity


lemma H_zero (z : ℕ) (ht : 0 ≤ t) : H z 0 t = 1 := by
  have hh : slice z 0 t = {1} := by
    ext n
    rw [slice_mem,Nat.le_zero,cardFactors_eq_zero_iff_eq_zero_or_one,mem_singleton]
    constructor
    · rintro ⟨hn,h⟩
      exact h.resolve_left (mem_sift.mp hn).1.1.ne'
    rintro rfl
    exact ⟨mem_sift.mpr ⟨⟨by decide,cap_pos (mul_nonneg ht
      (Real.log_natCast_nonneg _))⟩,Free.one _⟩,Or.inr rfl⟩
  simp [H,hh]

lemma H_steps (hz : 0 < Real.log z) (k : ℕ) (t : ℝ) {u : ℝ} (hu : u ≤ t) :
    H z k u = ∑ n ∈ slice z k t, stair z t n u := by
  have hh : slice z k u = (slice z k t).filter (fun n => u ∈ Set.Icc (loc z n) t) := by
    ext n
    simp only [mem_filter,slice_mem,mem_sift,Set.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hp,hq⟩,hf⟩,he⟩
      have ha := (at_limit hz hp).mp hq
      exact ⟨⟨⟨⟨hp,(at_limit hz hp).mpr (ha.trans hu)⟩,hf⟩,he⟩,ha,hu⟩
    · rintro ⟨⟨⟨⟨hp,_⟩,hf⟩,he⟩,ha,_⟩
      exact ⟨⟨⟨hp,(at_limit hz hp).mpr ha⟩,hf⟩,he⟩
  rw [H,hh,sum_filter]
  exact sum_congr rfl fun _ _ => by rw [stair,Set.indicator_apply]

lemma H_int (hz : 0 < Real.log z) (k : ℕ) (ht : 0 ≤ t) :
    IntervalIntegrable (H z k) volume 0 t := by
  apply IntervalIntegrable.congr (f:=∑ n ∈ slice z k t, stair z t n) ?_
    (IntervalIntegrable.sum _ (fun n _ => stair_int ht z n))
  rw [Set.uIoc_of_le ht]
  intro u hu
  rw [Finset.sum_apply,H_steps hz k t hu.2]

lemma H_area (hz : 0 < Real.log z) (k : ℕ) (ht : 0 ≤ t) (hu : t ≤ u) :
    area (H z k) t = ∑ n ∈ slice z k u, max (t-loc z n) 0 / n := by
  have hh : area (H z k) t =
      ∫ v in (0:ℝ)..t, ∑ n ∈ slice z k u, stair z u n v := by
    refine integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le ht] at hv
    exact H_steps hz k u (hv.2.trans hu)
  rw [hh,integral_finsetSum (f:=stair z u) (fun n _ => ?_)]
  · exact sum_congr rfl fun n _ => stair_area ht hu z n
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact MeasureTheory.IntegrableOn.indicator
      (MeasureTheory.integrableOn_const (hs:=isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc

lemma H_log (hz : 0 < Real.log z) (k : ℕ) (ht : 0 ≤ t) :
    (t*H z k t-area (H z k) t)*Real.log z =
      ∑ n ∈ slice z k t, Real.log n / n := by
  rw [H_area hz k ht le_rfl,H,mul_sum,←sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun n hn => ?_
  have hh := (mem_sift.mp (slice_mem.mp hn).1).1
  have hu := (at_limit hz hh.1).mp hh.2
  rw [max_eq_left (sub_nonneg.mpr hu),loc]
  field_simp
  ring
/-- Writing log n as a sum over prime powers and removing a nontrivial
mark leaves at most k factors. No squarefreeness restriction is used. -/
lemma mark_upper (hz : 0 < Real.log z) (k : ℕ) (t : ℝ) :
    (∑ n ∈ slice z (k+1) t, Real.log n / n) ≤
      ∑ m ∈ slice z k t, primePower z (limitN z (t-loc z m)) / m := by
  let f := fun (n d : ℕ) => if cardFactors n ≤ k+1 then vonMangoldt d/(n:ℝ) else 0
  have he : (∑ n ∈ slice z (k+1) t, Real.log n / n) =
      ∑ n ∈ sift z (limitN z t), ∑ d ∈ n.divisors, f n d := by
    rw [slice,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : cardFactors n ≤ k+1
    · simp only [f,if_pos h,←sum_div,vonMangoldt_sum]
    simp [f,h]
  rw [he,divisor_swap hz t f,slice,sum_filter]
  refine sum_le_sum fun m hm => ?_
  have hmp := (mem_sift.mp hm).1.1
  by_cases h : cardFactors m ≤ k
  · rw [if_pos h,primePower,sum_div]
    refine sum_le_sum fun d _ => ?_
    unfold f
    split
    · rw [Nat.cast_mul]
      exact le_of_eq (by ring)
    exact div_nonneg (div_nonneg vonMangoldt_nonneg (by positivity)) (by positivity)
  rw [if_neg h]
  apply le_of_eq
  refine sum_eq_zero fun d hd => ?_
  have hdp := (mem_sift.mp hd).1.1
  by_cases hd1 : d = 1
  · simp [f,hd1,vonMangoldt_apply_one]
  have hdn : cardFactors d ≠ 0 := by
    rw [Ne,cardFactors_eq_zero_iff_eq_zero_or_one]
    omega
  have hprod : ¬cardFactors (m*d) ≤ k+1 := by
    rw [cardFactors_mul hmp.ne' hdp.ne']
    omega
  exact if_neg hprod

lemma H_step (hz : 1 < z) (hl : 1 ≤ Real.log z) (k : ℕ) (ht : 1 ≤ t) :
    t*H z (k+1) t - area (H z (k+1)) t ≤ area (H z k) (t-1) + (t+2)*8/Real.log z := by
  have ht' : 0 ≤ t := by linarith
  have hl' : 0 < Real.log z := by linarith
  apply (mul_le_mul_iff_left₀ hl').mp
  rw [add_mul,div_mul_cancel₀ _ hl'.ne',H_log hl' _ ht']
  refine (mark_upper hl' k t).trans ?_
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ((H_le z k t).trans (R_upper hz hl ht')) (by norm_num : (0:ℝ) ≤ 8)))
  rw [H_area hl' k (by linarith : 0 ≤ t-1) (show t-1 ≤ t by linarith),H,sum_mul,sum_mul,
    ←sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  have hu := (mem_sift.mp (slice_mem.mp hm).1).1
  have hv := (at_limit hl' hu.1).mp hu.2
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul,←add_div,
    show t-1-loc z m = t-loc z m-1 by ring]
  exact div_le_div_of_nonneg_right (pp_bound hz (sub_nonneg.mpr hv)) (Nat.cast_nonneg _)
def Major (f : ℝ → ℝ) (z k : ℕ) (B : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → H z k t - f t ≤ B*t^2

lemma area_major {f : ℝ → ℝ} (hl : 0 < Real.log z) (hf : Continuous f)
    (h : Major f z k a) (ht : 0 ≤ t) :
    area (H z k) t - area f t ≤ a*t^3/3 := by
  have hs := (H_int hl k ht).sub (hf.intervalIntegrable 0 t)
  have hc : Continuous (fun v : ℝ => a*v^2) := by fun_prop
  have hh : (∫ v in (0:ℝ)..t, a*v^2) = a*t^3/3 := by
    rw [integral_const_mul,integral_pow]
    norm_num
    ring
  rw [area,area,←intervalIntegral.integral_sub (H_int hl k ht) (hf.intervalIntegrable 0 t),←hh]
  exact integral_mono_on ht hs (hc.intervalIntegrable _ _) fun v hv => h v hv.1

def Delayed (f g : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → area g (t-1) ≤ t*f t - area f t

lemma H_improve {f g : ℝ → ℝ} (hz : 1 < z) (hl : 1 ≤ Real.log z)
    (hf : Continuous f) (hg : Continuous g) (hd : Delayed f g)
    (hf0 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 1 ≤ f t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Major f z (k+1) a) (h' : Major g z k b) :
    Major f z (k+1) (3*(8:ℝ)/Real.log z + a/3 + b/3) := by
  intro t ht
  have hl' : 0 < Real.log z := by linarith
  have hc : (0:ℝ) < 8 := by norm_num
  rcases le_total t 1 with hu|hu
  · exact (sub_nonpos.mpr (((H_le _ _ _).trans (R_begin hz ht hu).le).trans (hf0 t ht hu))).trans (by positivity)
  have h₁ := area_major hl' hf h ht
  have h₂ := area_major hl' hg h' (show 0 ≤ t-1 by linarith)
  have h₃ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ t-1) (by linarith : t-1 ≤ t) 3) hb
  have hc' : t+2 ≤ 3*t^3 := by
    have he := pow_le_pow_right₀ hu (by decide : 1 ≤ 3)
    rw [pow_one] at he
    linarith
  have h₄ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hc.le) hl'.le
  apply le_of_mul_le_mul_left _ (by linarith : 0 < t)
  rw [show t*((3*(8:ℝ)/Real.log z + a/3 + b/3)*t^2) =
      (3*t^3)*(8:ℝ)/Real.log z + a*t^3/3 + b*t^3/3 by ring]
  linarith only [h₁,h₂,h₃,h₄,H_step hz hl k hu,hd t hu]
lemma H_major {f g : ℝ → ℝ} (hz : 1 < z) (hl : 1 ≤ Real.log z)
    (hf : Continuous f) (hg : Continuous g) (hd : Delayed f g)
    (hf0 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 1 ≤ f t)
    (hfg : ∀ t : ℝ, 1 ≤ t → 0 ≤ f t)
    (hb : 0 ≤ b) (h' : Major g z k b) :
    Major f z (k+1) (6*(8:ℝ)/Real.log z + b) := by
  let a := 6*(8:ℝ)/Real.log z + b
  have hl' : 0 < Real.log z := by linarith
  have hc : (0:ℝ) < 8 := by norm_num
  have ha : 0 ≤ a := by unfold a;positivity
  have hi (n : ℕ) : Major f z (k+1) (a+3*(1/3)^n) := by
    induction n with
    | zero =>
      intro t ht
      rw [pow_zero,mul_one]
      rcases le_total t 1 with h|h
      · exact (sub_nonpos.mpr (((H_le _ _ _).trans (R_begin hz ht h).le).trans
          (hf0 t ht h))).trans (by positivity)
      have hh := (H_le z (k+1) t).trans (R_upper hz hl ht)
      have hg := hfg t h
      nlinarith only [hh,hg,h,sq_nonneg (t-1),mul_nonneg ha (sq_nonneg t)]
    | succ n ih =>
      have h := H_improve hz hl hf hg hd hf0 (by positivity) hb ih h'
      intro t ht
      refine (h t ht).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [pow_succ]
      unfold a
      rw [mul_div_assoc (6:ℝ),mul_div_assoc (3:ℝ)]
      linarith only [hb,div_pos hc hl']
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num)
  intro t ht
  have he := ((hh.const_mul 3).const_add a).mul_const (t^2)
  rw [mul_zero,add_zero] at he
  exact ge_of_tendsto he (Eventually.of_forall fun n => hi n t ht)

lemma delayed_of_deriv {f g f' : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (ha : 1 ≤ a) (hf0 : ∀ t : ℝ, t ≤ a → f t = 0)
    (hg0 : ∀ t : ℝ, 0 < t → t ≤ a-1 → g t = 0)
    (hf' : ∀ t : ℝ, a < t → HasDerivAt f (f' t) t)
    (hd : ∀ t : ℝ, a < t → g (t-1) ≤ t*f' t) :
    Delayed f g := by
  let D := fun t => t*f t - area f t - area g (t-1)
  have hh (t : ℝ) (ht : 1 ≤ t) (hu : t ≤ a) : 0 ≤ D t := by
    have hs : area f t = 0 := by
      suffices area f t = ∫ _ in (0:ℝ)..t, (0:ℝ) by simpa
      apply integral_congr
      intro v hv
      rw [Set.uIcc_of_le (by linarith : (0:ℝ) ≤ t)] at hv
      exact hf0 v (hv.2.trans hu)
    have h₁ : area g (t-1) = 0 := by
      by_cases he : t = 1
      · simp [he,area]
      suffices area g (t-1) = ∫ _ in (0:ℝ)..(t-1), (0:ℝ) by simpa
      unfold area
      rw [integral_of_le (by linarith),integral_of_le (by linarith)]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v hv =>
        hg0 v hv.1 (hv.2.trans (by linarith))
    unfold D
    rw [hf0 t hu,hs,mul_zero]
    linarith
  intro t ht
  apply sub_nonneg.mp
  rcases le_total t a with hu|hu
  · exact hh t ht hu
  have hc : Continuous D :=
    ((continuous_id.mul hf).sub (area_cont hf)).sub
      ((area_cont hg).comp (continuous_id.sub continuous_const))
  have hm : MonotoneOn D (Set.Ici a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun v => v*f' v - g (v-1))
      (convex_Ici a) hc.continuousOn ?_ ?_
    · rw [interior_Ici]
      intro v hv
      apply HasDerivAt.hasDerivWithinAt
      have he := ((((hasDerivAt_id' v).mul (hf' v hv)).sub
        (area_deriv hf v)).sub ((area_deriv hg (v-1)).comp_sub_const v 1))
      convert! he using 1
      ring
    rw [interior_Ici]
    exact fun v hv => sub_nonneg.mpr (hd v hv)
  exact (hh a ha le_rfl).trans (hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu)

lemma add_delay {f g h j : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hj : Continuous j) (ha : Delayed f g) (hb : Delayed h j) :
    Delayed (fun t => f t + h t) (fun t => g t + j t) := by
  intro t ht
  have x := ha t ht
  have y := hb t ht
  unfold area at *
  rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
  linarith only [x,y]

lemma first_delay {f g : ℝ → ℝ} (hf : Continuous f) (h : Delayed f g) :
    Delayed (fun t => 1 + f t) g := by
  intro t ht
  have x := h t ht
  unfold area at *
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    integral_const,smul_eq_mul]
  linarith only [x]

def logPlus (t : ℝ) := Real.log (max 1 t)

lemma logPlus_zero (ht : t ≤ 1) : logPlus t = 0 := by
  rw [logPlus,max_eq_left ht,Real.log_one]

lemma logPlus_nn (t : ℝ) : 0 ≤ logPlus t := Real.log_nonneg (le_max_left _ _)

lemma logPlus_cont : Continuous logPlus :=
  (continuous_const.max continuous_id).log fun x =>
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ x)).ne'

lemma logPlus_delay : Delayed logPlus (fun _ => 1) := by
  refine delayed_of_deriv (a:=1) (f':=fun t => t⁻¹) logPlus_cont continuous_const le_rfl
    (fun _ ht => logPlus_zero ht) (fun _ h h' => by linarith) ?_ ?_
  · intro t ht
    refine (Real.hasDerivAt_log (by linarith : t ≠ 0)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with u hu
    rw [logPlus,max_eq_right (le_of_lt hu)]
  intro t ht
  exact le_of_eq (mul_inv_cancel₀ (show t ≠ 0 by linarith)).symm


def first (t : ℝ) := 1 + logPlus t

lemma first_cont : Continuous first := continuous_const.add logPlus_cont

lemma first_delayed : Delayed first (fun _ => 1) := first_delay logPlus_cont logPlus_delay

lemma first_major (hz : 1 < z) (hl : 1 ≤ Real.log z) :
    Major first z 1 (6*8/Real.log z) := by
  rw [←add_zero (6*8/Real.log z)]
  refine H_major (k:=0) hz hl first_cont continuous_const first_delayed
    (fun t _ _ => le_add_of_nonneg_right (logPlus_nn t))
    (fun t _ => add_nonneg zero_le_one (logPlus_nn t)) le_rfl ?_
  intro t ht
  rw [H_zero z ht]
  simp

/-- A five-term bound for log (1-r) on the range needed after rescaling. -/
def logTail (r : ℝ) := r + r^2/2 + r^3/3 + r^4/4 + r^5/5

def extra (r : ℝ) := Real.log (1-r) + logTail r

lemma extra_diff {r : ℝ} (hr : r ≤ 1/2) :
    HasDerivAt extra (-(r^5)/(1-r)) r := by
  have h := hasDerivAt_id' r
  have hh : 0 < 1-r := by linarith
  have he := (h.const_sub 1).log hh.ne'
  convert! he.add ((((h.add ((h.pow 2).div_const 2)).add ((h.pow 3).div_const 3)).add
    ((h.pow 4).div_const 4)).add ((h.pow 5).div_const 5)) using 1
  norm_num
  field_simp
  ring

lemma log_tail_upper {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2) :
    Real.log (1-r) + logTail r ≤ 0 := by
  have hm : AntitoneOn extra (Set.Icc 0 (1/2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun v => -(v^5)/(1-v))
      (convex_Icc 0 (1/2)) (fun v hv => (extra_diff hv.2).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun v hv => (extra_diff hv.2.le).hasDerivWithinAt
    rw [interior_Icc]
    intro v hv
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg hv.1.le 5))
      (by linarith [hv.2])
  have h := hm (Set.left_mem_Icc.mpr (by norm_num)) ⟨hr,hu⟩ hr
  rw [show extra 0 = 0 by norm_num [extra,logTail]] at h
  exact h

def correction (v : ℝ) := v + v^2/4 + v^3/9 + v^4/16 + v^5/25

def antider (t : ℝ) := Real.log t ^ 2/2 + correction (1/t)

def twoHigh (t : ℝ) := antider (max 2 t) - antider 2

def twoDiff (t : ℝ) := (Real.log t - logTail (1/t)) / t

lemma correction_deriv (r : ℝ) :
    HasDerivAt correction (1 + r/2 + r^2/3 + r^3/4 + r^4/5) r := by
  have h := hasDerivAt_id' r
  convert! ((((h.add ((h.pow 2).div_const 4)).add ((h.pow 3).div_const 9)).add
    ((h.pow 4).div_const 16)).add ((h.pow 5).div_const 25)) using 1
  norm_num
  ring

lemma antider_deriv (ht : 0 < t) : HasDerivAt antider (twoDiff t) t := by
  have h : HasDerivAt (fun t : ℝ => 1/t) (-(1/t^2)) t := by
    simpa [one_div,inv_pow] using hasDerivAt_inv ht.ne'
  have hh := ((Real.hasDerivAt_log ht.ne').pow 2).div_const (2:ℝ)
  convert! hh.add ((correction_deriv _).comp t h) using 1
  unfold twoDiff logTail
  norm_num
  field_simp
  ring

lemma twoHigh_deriv (ht : 2 < t) : HasDerivAt twoHigh (twoDiff t) t := by
  refine ((antider_deriv (by linarith : 0 < t)).sub_const (antider 2)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [twoHigh,max_eq_right (le_of_lt hu)]

lemma twoHigh_cont : Continuous twoHigh := by
  suffices Continuous (fun t : ℝ => antider (max 2 t)) from this.sub continuous_const
  rw [continuous_iff_continuousAt]
  intro t
  have hh : 0 < max (2:ℝ) t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact (antider_deriv hh).continuousAt.comp
    (continuous_const.max continuous_id).continuousAt

lemma twoHigh_zero (ht : t ≤ 2) : twoHigh t = 0 := by
  rw [twoHigh,max_eq_left ht,sub_self]

lemma twoHigh_delay : Delayed twoHigh logPlus := by
  refine delayed_of_deriv (a:=2) twoHigh_cont logPlus_cont (by norm_num)
    (fun _ ht => twoHigh_zero ht) (fun _ _ ht => logPlus_zero (by linarith)) (fun _ ht => twoHigh_deriv ht) ?_
  intro t ht
  have ht' : 0 < t := by linarith
  have hu : 1/t ≤ 1/2 := (div_le_div_of_nonneg_left zero_le_one (by norm_num) ht.le)
  have hh := log_tail_upper (by positivity) hu
  rw [show 1-1/t = (t-1)/t by field_simp,Real.log_div (by linarith) ht'.ne'] at hh
  rw [twoDiff,mul_div_cancel₀ _ ht'.ne',logPlus,max_eq_right (by linarith)]
  linarith only [hh]


def second (t : ℝ) := first t + twoHigh t

lemma second_cont : Continuous second := first_cont.add twoHigh_cont

lemma log_two_sq : Real.log 2 ^ 2 ≤ (0.69315:ℝ)^2 :=
  pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) (by linarith [Real.log_two_lt_d9]) _

lemma second_nn (t : ℝ) : 0 ≤ second t := by
  have hi : 0 ≤ 1 / max (2:ℝ) t := div_nonneg zero_le_one
    (le_trans (by norm_num) (le_max_left _ _))
  have hc : 0 ≤ correction (1 / max (2:ℝ) t) := by unfold correction; positivity
  unfold second first twoHigh antider
  have hb : correction (1/2) ≤ 0.6 := by norm_num [correction]
  linarith only [logPlus_nn t,hc,hb,sq_nonneg (Real.log (max 2 t)),log_two_sq]

lemma second_major (hz : 1 < z) (hl : 1 ≤ Real.log z) :
    Major second z 2 (96/Real.log z) := by
  have hd : Delayed second first :=
    add_delay first_cont continuous_const twoHigh_cont logPlus_cont first_delayed twoHigh_delay
  rw [show 96/Real.log z = 6*8/Real.log z + 6*8/Real.log z by ring]
  refine H_major (k:=1) hz hl second_cont first_cont hd ?_ (fun t _ => second_nn t)
    (div_nonneg (by norm_num) (by linarith)) (first_major hz hl)
  intro t _ ht
  rw [second,first,logPlus_zero ht,twoHigh_zero (by linarith),add_zero,add_zero]

lemma value_six : second 6 < 3.7495 := by
  have hu : Real.log 6 ≤ 1.79176 := by
    rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have h₁ := pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hu 2
  have h₂ : (0.69314:ℝ)^2 ≤ Real.log 2 ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.log_two_gt_d9]) _
  rw [second,first,logPlus,max_eq_right (by norm_num : (1:ℝ) ≤ 6),twoHigh,
    max_eq_right (by norm_num : (2:ℝ) ≤ 6)]
  unfold antider correction
  linarith only [hu,h₁,h₂]

def z7 := cutoff (1/7)

lemma z7_top : Tendsto z7 atTop atTop := cutoff_top (by norm_num : (0:ℝ) < 1/7)

lemma z7_pos (x : ℕ) : 0 < z7 x :=
  cap_pos (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/7) (Real.log_natCast_nonneg _))

def endpoint (x : ℕ) :=
  Real.log 2 / Real.log (z7 x) + Real.log x / Real.log (z7 x) - 1

lemma endpoint_limit : Tendsto endpoint atTop (𝓝 6) := by
  have he := (cutoff_limit (by norm_num : (0:ℝ) < 1/7)).inv₀ (by norm_num)
  simp only [inv_div] at he
  have ha := (tendsto_const_nhds (x:=Real.log 2)).div_atTop (log_nat.comp z7_top)
  have ht := (ha.add he).sub_const 1
  norm_num at ht
  exact ht

lemma cover (hx : 0 < x) (hz : 0 < Real.log (z7 x)) (ht : 0 ≤ endpoint x) :
    let M := (Ioc 1 (2*x)).filter (fun m =>
      z7 x < m.minFac ∧ m*z7 x ≤ 2*x ∧ cardFactors m ≤ 2)
    1 + (∑ m ∈ M, 1/(m:ℝ)) ≤ H (z7 x) 2 (endpoint x) := by
  intro M
  have he : 1 ∈ slice (z7 x) 2 (endpoint x) := by
    refine slice_mem.mpr ⟨mem_sift.mpr ⟨⟨by decide,cap_pos (mul_nonneg ht hz.le)⟩,
      Free.one _⟩,?_⟩
    rw [show cardFactors 1 = 0 from cardFactors_eq_zero_iff_eq_zero_or_one.mpr (Or.inr rfl)]
    decide
  have hs : M ⊆ (slice (z7 x) 2 (endpoint x)).erase 1 := by
    intro m hm
    obtain ⟨hm,hf,hu,hk⟩ := mem_filter.mp hm
    have hm1 := (mem_Ioc.mp hm).1
    have hmp : 0 < m := by omega
    refine mem_erase.mpr ⟨hm1.ne',slice_mem.mpr ⟨mem_sift.mpr ⟨⟨hmp,?_⟩,
      (TwinInteger.free_iff hm1).mpr hf⟩,hk⟩⟩
    have hp := z7_pos x
    have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hmp hp)) (Nat.cast_le.mpr hu)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h
    rw [at_limit hz hmp,loc,endpoint]
    field_simp
    linarith only [h]
  rw [H,←add_sum_erase _ _ he,Nat.cast_one,div_one]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))

/-- The factor 2 in the window and the floor in z affect only the vanishing error. -/
theorem small_mass :
    ∀ᶠ x : ℕ in atTop,
      let M := (Ioc 1 (2*x)).filter (fun m =>
        z7 x < m.minFac ∧ m*z7 x ≤ 2*x ∧ cardFactors m ≤ 2)
      (∑ m ∈ M, 1/(m:ℝ)) ≤ 2.75 := by
  have ha := (tendsto_const_nhds (x:=(96:ℝ))).div_atTop (log_nat.comp z7_top)
  have hb := (second_cont.continuousAt.tendsto.comp endpoint_limit).add
    (ha.mul (endpoint_limit.pow 2))
  rw [zero_mul,add_zero] at hb
  filter_upwards [eventually_gt_atTop 0,z7_top.eventually_gt_atTop 1,
    (log_nat.comp z7_top).eventually_ge_atTop 1,
    endpoint_limit.eventually_const_lt (by norm_num : (0:ℝ) < 6),
    hb.eventually_lt_const (show second 6 < 3.75 by linarith only [value_six])]
    with x hx hz hl ht hu
  change 1 ≤ Real.log (z7 x) at hl
  change second (endpoint x) + 96/Real.log (z7 x) * endpoint x ^ 2 < 3.75 at hu
  have hc := cover hx (by linarith) ht.le
  have hd := second_major hz hl (endpoint x) ht.le
  dsimp only at hc ⊢
  linarith only [hc,hd,hu]
end
end TwinBuchstab

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R2_H4_R1.H1 := by
  filter_upwards [TwinBuchstab.small_mass] with x hx
  exact le_trans hx (by norm_num : (2.75:ℝ) ≤ 2.77)
