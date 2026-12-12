import Mathlib

namespace A262922.Adaptive

open Finset

/-- Two allowed projected successors for each exceptional prime. The sets
of primes permitting a given residue have small total weight on average. -/
theorem cheap_residue (R S : Finset ℕ) (hne : R.Nonempty)
    (w : ℕ → ℝ) (hw : ∀ l ∈ S, 0 ≤ w l)
    (a b : ℕ → ℕ) :
    ∃ r ∈ R, (R.card : ℝ) * (∑ l ∈ S with a l = r ∨ b l = r, w l)
      ≤ 2 * ∑ l ∈ S, w l := by
  let cost (r : ℕ) := ∑ l ∈ S with a l = r ∨ b l = r, w l
  have one (l : ℕ) (hl : l ∈ S) :
      (∑ r ∈ R, if a l = r ∨ b l = r then w l else 0) ≤ 2 * w l := by
    calc
      _ ≤ ∑ r ∈ R, ((if a l = r then w l else 0) + (if b l = r then w l else 0)) := by
        apply sum_le_sum
        intro r _
        have := hw l hl
        by_cases ha : a l = r <;> by_cases hb : b l = r
        all_goals simp [ha, hb]
        all_goals linarith
      _ ≤ 2 * w l := by
        rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
        have := hw l hl
        split_ifs <;> linarith
  have total : ∑ r ∈ R, cost r ≤ 2 * ∑ l ∈ S, w l := by
    simp only [cost, sum_filter]
    rw [sum_comm, mul_sum]
    exact sum_le_sum one
  have av : (∑ r ∈ R, (R.card : ℝ) * cost r) ≤ ∑ _r ∈ R, 2 * ∑ l ∈ S, w l := by
    rw [← mul_sum, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left total (by positivity)
  exact exists_le_of_sum_le hne av

/-- If all affordable prime sets can be forced into the center, one of
the remaining residues has no possible successor. -/
theorem adaptive_obstruction (R S : Finset ℕ) (hne : R.Nonempty)
    (w : ℕ → ℝ) (hw : ∀ l ∈ S, 0 ≤ w l) (a b : ℕ → ℕ)
    (realize : ∀ r ∈ R, ∀ F : Finset ℕ, F ⊆ S →
      (R.card : ℝ) * (∑ l ∈ F, w l) ≤ 2 * ∑ l ∈ S, w l →
      ∃ l ∈ S, l ∉ F ∧ (a l = r ∨ b l = r)) : False := by
  obtain ⟨r, hr, budget⟩ := cheap_residue R S hne w hw a b
  obtain ⟨l, hl, miss, hit⟩ :=
    realize r hr _ (filter_subset _ _) budget
  exact miss (mem_filter.mpr ⟨hl,hit⟩)

/-- The common product of the ordinary divisors divides a difference of
starting numerators. Additions have multiplier one and a common increment. -/
theorem sync_identity (k : ℕ) (a b g c : ℕ → ℤ)
    (ha : ∀ i < k, g i * a (i+1) = a i + c i)
    (hb : ∀ i < k, g i * b (i+1) = b i + c i) :
    a 0 - b 0 = (∏ i ∈ range k, g i) * (a k - b k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega)),
        prod_range_succ, mul_assoc, mul_sub (g k), ha k (by omega), hb k (by omega)]
    ring

/-- A common word determines the residue of the projected center. -/
theorem sync_residue (k : ℕ) (a b g c : ℕ → ℤ) (p t u z : ℤ)
    (ha : ∀ i < k, g i * a (i+1) = a i + c i)
    (hb : ∀ i < k, g i * b (i+1) = b i + c i)
    (long : (a 0 - b 0).natAbs < (∏ i ∈ range k, g i).natAbs)
    (unit : IsCoprime p (a 0))
    (ht : p ∣ z + t * a 0) (hu : p ∣ z + u * b 0) :
    p ∣ t-u := by
  have hd : (∏ i ∈ range k, g i) ∣ a 0 - b 0 :=
    ⟨_,sync_identity k a b g c ha hb⟩
  have eq := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd long)
  rw [← eq] at hu
  apply unit.dvd_of_dvd_mul_right
  rw [sub_mul]
  simpa only [add_sub_add_left_eq_sub] using dvd_sub ht hu

/-- A reset repeats at the next translate. Distinct indices need not be
distinct residues in a proposed single-reset reduction. -/
theorem reset_translate (T N : ℕ) (x d : ℕ → ℕ)
    (per : ∀ i, d (i+T) = d i) (aff : ∀ i, x (i+T) = x i + d i)
    (i : ℕ) (pos : 0 < d i) (flat : d (i+1) = 0)
    (aligned : T*x i = d i*(N+i+2)) :
    0 < d (i+T) ∧ d (i+T+1) = 0 ∧ T*x (i+T) = d (i+T)*(N+(i+T)+2) := by
  rw [per, show i+T+1=i+1+T by omega, per, aff]
  refine ⟨pos,flat,?_⟩
  rw [mul_add, aligned]
  ring

/-- For a positive projected value with all its small factors forced,
the only exceptional successors are l and l+pR. -/
theorem exceptional_successor (z small l g p R y : ℕ)
    (hz : z = small * l) (hsmall : 0 < small) (hl : Nat.Prime l)
    (hdiv : g ∣ z) (forced : small ∣ g) (miss : ¬ l ∣ g)
    (step : y = if g = 1 then z + p*R else z/g) :
    y = l ∨ y = l + p*R := by
  obtain ⟨k, hk⟩ := forced
  rw [hk, hz] at hdiv
  have kd : k ∣ l := (Nat.mul_dvd_mul_iff_left hsmall).mp hdiv
  rcases (Nat.dvd_prime hl).mp kd with one | full
  · rw [one,mul_one] at hk
    subst g
    rw [step,hz]
    by_cases h : small = 1
    · right
      simp [h]
    · left
      simp [h, Nat.mul_div_cancel_left _ hsmall]
  · subst k
    exact False.elim (miss (by rw [hk]; exact dvd_mul_left _ _))

/-- The nonzero-index projection update when the center screens the
possible gcd at that index. -/
theorem projected_divisor (x n p t B i z g : ℤ)
    (projection : z = p*x-t*n) (gx : g ∣ x) (gn : g ∣ n)
    (gm : g ∣ B+i) (screen : g ∣ B)
    (maximal : ∀ d : ℤ, d ∣ x → d ∣ B+i → d ∣ g)
    (forced : ∀ d : ℤ, d ∣ i → d ∣ z → d ∣ t ∧ d ∣ B ∧ IsCoprime d p) :
    ∀ d : ℤ, d ∣ g ↔ d ∣ i ∧ d ∣ z := by
  intro d
  constructor
  · intro hd
    have gi : g ∣ i := by simpa using dvd_sub gm screen
    rw [projection]
    exact ⟨hd.trans gi, hd.trans (dvd_sub (dvd_mul_of_dvd_right gx p)
      (dvd_mul_of_dvd_right gn t))⟩
  · rintro ⟨di,dz⟩
    obtain ⟨dt,db,co⟩ := forced d di dz
    apply maximal d _ (dvd_add db di)
    apply co.dvd_of_dvd_mul_left
    rw [projection] at dz
    simpa using dvd_add dz (dvd_mul_of_dvd_left dt n)

#print axioms exceptional_successor
#print axioms projected_divisor
#print axioms cheap_residue
#print axioms adaptive_obstruction
#print axioms sync_identity
#print axioms sync_residue
#print axioms reset_translate

end A262922.Adaptive
