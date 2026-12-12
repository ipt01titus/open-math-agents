import Mathlib

/-! Local arithmetic and counting for the even-denominator estimate in A262922.
The Montgomery--Vaughan estimate and its application are in the written proof. -/
namespace A262922.Density
open Finset

/-- An even divisor at an even denominator forces at least a doubling. -/
theorem even_jump {n q g a r : ℕ} (red : n.Coprime q) (eq : 2 ∣ q)
    (eg : 2 ∣ g) (step : a*(q*g) = n*r) : 2*q ∣ r := by
  have cop : n.Coprime 2 := (Nat.Coprime.of_dvd_left eq red.symm).symm
  apply (cop.mul_right red).symm.dvd_of_dvd_mul_left
  rw [← step]
  apply dvd_mul_of_dvd_right
  rw [mul_comm 2 q]
  exact Nat.mul_dvd_mul_left _ eg

/-- Even gcds in a suffix use distinct factors of two in its endpoint. -/
theorem hit_budget (q g : ℕ → ℕ) (k : ℕ) (e : 2 ∣ q 0)
    (grow : ∀ i < k, q i ∣ q (i+1))
    (jump : ∀ i < k, 2 ∣ q i → 2 ∣ g i → 2*q i ∣ q (i+1)) :
    2 ^ ((range k).filter (fun i => 2 ∣ g i)).card * q 0 ∣ q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun i hi => grow i (by omega)) (fun i hi => jump i (by omega))
    have ev := e.trans ((dvd_mul_left _ _).trans prev)
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), pow_succ, mul_comm _ 2, mul_assoc]
      exact (Nat.mul_dvd_mul_left 2 prev).trans (jump k (by omega) ev h)
    · exact prev.trans (grow k (by omega))

/-- Each ordinary step has either the additive update or an exact quotient. -/
def Step (R m x y : ℕ) : Prop :=
  (x.gcd m = 1 ∧ y = x + m + R) ∨ (x.gcd m ≠ 1 ∧ x = x.gcd m * y)

/-- No odd factor in the possible divisor range. -/
def Rough (m B : ℕ) : Prop := ∀ d : ℕ, d ∣ m → d ≤ B → ¬ 2 ∣ d → d = 1

theorem rough_add {R m x y B : ℕ} (s : Step R m x y) (r : Rough m B)
    (bound : x.gcd m ≤ B) (nohit : ¬ 2 ∣ x.gcd m) : y = x + m + R := by
  have hg := r _ (Nat.gcd_dvd_right _ _) bound nohit
  exact s.elim And.right (fun h => (h.1 hg).elim)

theorem nohit_odd {m x : ℕ} (em : 2 ∣ m) (h : ¬ 2 ∣ x.gcd m) : ¬ 2 ∣ x :=
  fun hx => h (Nat.dvd_gcd hx em)

theorem preserve {R m x y : ℕ} (s : Step R m x y) (even : 2 ∣ m+R)
    (nohit : ¬ 2 ∣ x.gcd m) : 2 ∣ x ↔ 2 ∣ y := by
  rcases s with ⟨_, a⟩ | ⟨_, d⟩
  · omega
  · have h : 2 ∣ x ↔ 2 ∣ x.gcd m * y := Iff.of_eq (congrArg (fun z => 2 ∣ z) d)
    rw [h, Nat.prime_two.dvd_mul, or_iff_right nohit]

/-- At the even ends of three consecutive updates, one must hit.
For even R the middle is rough, for odd R the left endpoint is rough. -/
theorem force_pair {R m x y z B : ℕ} (em : 2 ∣ m)
    (s : Step R m x y) (t : Step R (m+1) y z)
    (b : x.gcd m ≤ B) (c : y.gcd (m+1) ≤ B)
    (rr : (2 ∣ R ∧ Rough (m+1) B) ∨ (¬ 2 ∣ R ∧ Rough m B)) :
    2 ∣ x.gcd m ∨ 2 ∣ z.gcd (m+2) := by
  by_contra! h
  have hx := nohit_odd em h.1
  have hz := nohit_odd (show 2 ∣ m+2 by omega) h.2
  have mid : ¬ 2 ∣ y.gcd (m+1) :=
    fun d => (show ¬ 2 ∣ m+1 by omega) (d.trans (Nat.gcd_dvd_right _ _))
  rcases rr with ⟨he,hr⟩ | ⟨ho,hr⟩
  · have hy := preserve s (by omega) h.1
    have hz' := rough_add t hr c mid
    omega
  · have hy := rough_add s hr b h.1
    have hz' := preserve t (by omega) mid
    omega

/-- Index the pairs by their left endpoints. At most two pairs per hit. -/
theorem pair_count (P H : Finset ℕ) (cover : ∀ i ∈ P, i ∈ H ∨ i+2 ∈ H) :
    P.card ≤ 2 * H.card := by
  have sub : P ⊆ H ∪ H.image (fun i => i-2) := by
    intro i hi
    rcases cover i hi with a | b
    · exact mem_union_left _ a
    · exact mem_union_right _ (mem_image.mpr ⟨i+2,b,by omega⟩)
  have bd := (card_le_card sub).trans (card_union_le _ _)
  rw [two_mul]
  exact bd.trans (Nat.add_le_add_left card_image_le _)

/-- Finite lower-tail inequality to use with a centered moment bound. -/
theorem low_tail {ι : Type*} (U S : Finset ι) (sub : S ⊆ U) (v : ℕ)
    (N : ι → ℝ) (μ : ℝ) (pos : 0 ≤ μ) (low : ∀ i ∈ S, N i ≤ μ/2) :
    (S.card : ℝ) * (μ/2)^(2*v) ≤ ∑ i ∈ U, (N i - μ)^(2*v) := by
  calc
    _ = ∑ _i ∈ S, (μ/2)^(2*v) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, (N i - μ)^(2*v) := by
      apply sum_le_sum
      intro i hi
      rw [pow_mul, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [low i hi, mul_nonneg pos (sub_nonneg.mpr (low i hi)), sq_nonneg (N i - μ/2)]) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun i _ _ => Even.pow_nonneg
      (even_two_mul v) _

#print axioms even_jump
#print axioms hit_budget
#print axioms rough_add
#print axioms nohit_odd
#print axioms preserve
#print axioms force_pair
#print axioms pair_count
#print axioms low_tail
end A262922.Density
