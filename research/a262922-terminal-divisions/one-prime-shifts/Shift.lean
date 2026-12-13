import Mathlib

/-! Arithmetic for the one-prime shifts in the A262922 mixed-period argument.
The finite comparison uses a denominator valid at the end of the common
word, so earlier slope denominators divide it by transport. -/
namespace A262922.Shift
open Finset

/-- The period increment cannot be a unit at an ordinary multiple of p.
Use injectivity on residue classes to find a translate with p dividing x. -/
theorem ordinary_increment {p x m b T g : ℕ} (prime : Nat.Prime p)
    (pm : p ∣ m) (pt : p ∣ T) (gb : g ∣ b)
    (fixed : ∀ k : ℕ, (x+k*b).gcd (m+k*T) = g) : p ∣ b := by
  by_contra miss
  have cop := prime.coprime_iff_not_dvd.mpr miss
  let f (i : ℕ) := (x+i*b)%p
  have closed : ∀ i ∈ range p, f i ∈ range p :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ prime.pos)
  have inj : Set.InjOn f ↑(range p) := by
    intro i hi j hj e
    have eq : x+i*b ≡ x+j*b [MOD p] := e
    have md := Nat.ModEq.cancel_right_of_coprime cop.gcd_eq_one
      (Nat.ModEq.add_left_cancel' x eq)
    exact md.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have sub : (range p).image f ⊆ range p := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact closed i hi
  have eq : (range p).image f = range p :=
    eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge
  obtain ⟨k,_,hk⟩ := mem_image.mp (show 0 ∈ (range p).image f by
    rw [eq]
    exact mem_range.mpr prime.pos)
  have hx : p ∣ x+k*b := Nat.dvd_of_mod_eq_zero hk
  have dv := Nat.dvd_gcd hx (dvd_add pm (dvd_mul_of_dvd_right pt k))
  rw [fixed k] at dv
  exact miss (dv.trans gb)

/-- Once the increment is a unit it stays a unit up to the reset. -/
theorem unit_forward {p T : ℕ} (b : ℕ → ℕ) (n : ℕ) (pt : p ∣ T)
    (start : ¬ p ∣ b 0)
    (steps : ∀ i < n, b (i+1) = b i + T ∨ b (i+1) ∣ b i) :
    ¬ p ∣ b n := by
  induction n with
  | zero => exact start
  | succ i ih =>
    have old := ih (fun j hj => steps j (by omega))
    intro dv
    apply old
    rcases steps i (by omega) with h|h
    · rw [h] at dv
      exact (Nat.dvd_add_iff_left pt).mpr dv
    · exact dv.trans h

/-- If i=1,...,H avoid a prime, divisibility backwards through an
ordinary prefix costs only the divisor at the central step. -/
theorem at_origin {p H : ℕ} (b : ℕ → ℕ) (g : ℕ → ℕ) (pp : Nat.Prime p)
    (start : p ∣ b 0) (last : ¬ p ∣ b (H+1))
    (steps : ∀ i ≤ H, p ∣ b i → p ∣ g i * b (i+1))
    (avoid : ∀ i, 0 < i → i ≤ H → ¬ p ∣ g i) : p ∣ g 0 := by
  by_contra miss
  have all : ∀ i ≤ H+1, p ∣ b i := by
    intro i
    induction i with
    | zero => exact fun _ => start
    | succ i ih =>
      intro hi
      have h := steps i (by omega) (ih (by omega))
      rcases pp.dvd_mul.mp h with a | a
      · by_cases e : i = 0
        · exact (miss (e ▸ a)).elim
        · exact (avoid i (by omega) (by omega) a).elim
      · exact a
  exact last (all _ le_rfl)

/-- With common scaling, the product of all divisors divides the initial
slope difference. Each addition contributes the same increment. -/
theorem scale_sync (a b g c : ℕ → ℤ) (k : ℕ)
    (ha : ∀ i < k, g i * a (i+1) = a i + c i)
    (hb : ∀ i < k, g i * b (i+1) = b i + c i) :
    a 0 - b 0 = (∏ i ∈ range k, g i) * (a k - b k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega)),
        prod_range_succ, mul_assoc, mul_sub (g k), ha k (by omega), hb k (by omega)]
    ring

theorem equal_start (a b g c : ℕ → ℤ) (k : ℕ)
    (ha : ∀ i < k, g i * a (i+1) = a i + c i)
    (hb : ∀ i < k, g i * b (i+1) = b i + c i)
    (bound : (a 0 - b 0).natAbs < (∏ i ∈ range k, g i).natAbs) :
    a 0 = b 0 := by
  have d : (∏ i ∈ range k, g i) ∣ a 0 - b 0 := ⟨_, scale_sync a b g c k ha hb⟩
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d bound)

/-- If y_1=1/d with p | d then the slope denominator q is divisible by p. -/
theorem fraction_forces {p d x B n q : ℕ}
    (pd : p ∣ d) (identity : d*(x*q) = d*(B*n) + q) : p ∣ q :=
  (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left pd (B*n))).mpr
    (identity ▸ (dvd_mul_of_dvd_left pd (x*q)))

/-- Integral y_1 excludes a slope with denominator divisible by p at
a center whose residue is nonzero. -/
theorem integral_excludes {p x B n q : ℕ}
    (pq : p ∣ q) (cop : n.Coprime q) (identity : x*q = B*n+q) : p ∣ B := by
  have h : p ∣ B*n+q := identity ▸ dvd_mul_of_dvd_right pq x
  have h' := (Nat.dvd_add_iff_left pq).mpr h
  exact (Nat.Coprime.of_dvd_left pq cop.symm).dvd_of_dvd_mul_right h'

/-- Two equal initial slopes with the same fractional signed seed fix
the same center residue. The factor d must be cancelled over the integers. -/
theorem same_residue {p d x y B C n q : ℕ} (hd : 0 < d)
    (pd : p ∣ d) (cop : n.Coprime q)
    (hx : d*(x*q) = d*(B*n)+q) (hy : d*(y*q) = d*(C*n)+q) :
    B ≡ C [MOD p] := by
  have pq := fraction_forces pd hx
  have e : d*(x*q+C*n) = d*(y*q+B*n) := by
    rw [mul_add, mul_add, hx, hy]
    omega
  have e' := Nat.eq_of_mul_eq_mul_left hd e
  have a : x*q ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right pq x)
  have b : y*q ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right pq y)
  have h : 0+C*n ≡ 0+B*n [MOD p] :=
    (a.symm.add_right _).trans (by rw [e']; exact b.add_right _)
  exact Nat.ModEq.cancel_right_of_coprime
    (Nat.Coprime.of_dvd_left pq cop.symm).gcd_eq_one (Nat.ModEq.add_left_cancel' 0 h.symm)

/-- A family of more than a residues, with no two sharing the same positive
exponent, must include an integral seed. -/
theorem integral_exists (S : Finset ℕ) (a : ℕ) (f : ℕ → ℕ)
    (large : a < S.card) (limit : ∀ i ∈ S, f i ≤ a)
    (pin : ∀ i ∈ S, ∀ j ∈ S, 0 < f i → f i = f j → i = j) :
    ∃ i ∈ S, f i = 0 := by
  by_contra! h
  have small : S.card ≤ (range a).card := by
    apply card_le_card_of_injOn (fun i => f i - 1)
    · intro i hi
      have := limit i hi
      have := h i hi
      exact mem_range.mpr (show f i - 1 < a by omega)
    · intro i hi j hj e
      change f i - 1 = f j - 1 at e
      have ai := h i hi
      have aj := h j hj
      exact pin i hi j hj (by omega) (by omega)
  rw [card_range] at small
  omega

#print axioms ordinary_increment
#print axioms unit_forward
#print axioms at_origin
#print axioms scale_sync
#print axioms equal_start
#print axioms fraction_forces
#print axioms integral_excludes
#print axioms same_residue
#print axioms integral_exists
end A262922.Shift
