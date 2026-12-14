import Mathlib

/-! Finite counting and the separation argument in the depth comparison.
m is a precision. U=(p-1)*p^(m-1) is the number of unit residues. -/
namespace A262922.Capacity
open Finset

/-- For equal slopes and the same signed seed, a residue class of
the normalized code determines the unit multiplier. -/
theorem cancel_unit {p m k l a b : ℕ} (cop : p.Coprime a)
    (h : b*(a*k) ≡ b*(a*l) [MOD b*p^m]) (hb : b ≠ 0)
    (hk : k < p^m) (hl : l < p^m) : k = l := by
  have eq := Nat.ModEq.mul_left_cancel' hb h
  exact (Nat.ModEq.cancel_left_of_coprime (cop.pow_left m).gcd_eq_one eq).eq_of_lt_of_lt hk hl

/-- At a fractional seed, scaling the code equality by d recovers
the same unit modulo the full modulus d*M. -/
theorem cancel_fraction {d M a k l x y : ℕ} (cop : (d*M).Coprime a)
    (hx : d*x = 1+a*k) (hy : d*y = 1+a*l) (agree : x ≡ y [MOD M])
    (hk : k < d*M) (hl : l < d*M) : k = l := by
  have eq := agree.mul_left' d
  rw [hx,hy] at eq
  exact (Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one
    (Nat.ModEq.add_left_cancel' 1 eq)).eq_of_lt_of_lt hk hl

/-- Equal normalized products determine the depth from p-adic valuation. -/
theorem depth_unique {p t u k l : ℕ} (hk : ¬ p ∣ k) (hl : ¬ p ∣ l)
    (hp : 0 < p) (eq : p^t*k = p^u*l) : t = u := by
  have aux : ∀ a b c d : ℕ, a < b → p^a*c = p^b*d → p ∣ c := by
    intro a b c d h e
    have dv : p^(a+1) ∣ p^a*c := e.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow p h) d
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne')] at dv
    exact dv
  exact le_antisymm (le_of_not_gt fun h => hl (aux u t l k h eq.symm))
    (le_of_not_gt fun h => hk (aux t u k l h eq))

/-- An injection on each category bounds a finite population by the
sum of the category capacities. -/
theorem budget {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (labels : Finset β) (slots : β → Finset γ)
    (tag : α → β) (code : α → γ) (mem : ∀ x ∈ S, tag x ∈ labels)
    (slot : ∀ x ∈ S, code x ∈ slots (tag x))
    (unique : ∀ x ∈ S, ∀ y ∈ S, tag x = tag y → code x = code y → x = y) :
    S.card ≤ ∑ b ∈ labels, (slots b).card := by
  rw [← Finset.card_sigma]
  apply card_le_card_of_injOn (fun x => (⟨tag x, code x⟩ : Σ _ : β, γ))
  · intro x hx
    exact mem_sigma.mpr ⟨mem x hx, slot x hx⟩
  · intro x hx y hy eq
    have h₁ : tag x = tag y := congrArg Sigma.fst eq
    have h₂ : code x = code y := congrArg (fun z : Σ _ : β, γ => z.2) eq
    exact unique x hx y hy h₁ h₂

/-- Geometric capacity of all fractional labels together. -/
theorem fractions (p n : ℕ) (hp : 3 ≤ p) :
    4*(∑ i ∈ range (n+1), p^i) < 3*((p-1)*p^n) := by
  induction n with
  | zero => simp; omega
  | succ i ih =>
    rw [sum_range_succ, pow_succ]
    have k : 2*(p^i*p) ≤ (p-1)*(p^i*p) := Nat.mul_le_mul_right _ (by omega)
    have f : 3*((p-1)*p^i) ≤ (p-1)*(p^i*p) := by
      rw [← mul_assoc (p-1) (p^i) p, mul_comm 3]
      exact Nat.mul_le_mul_left _ hp
    omega

/-- Rounding down after allowing for discarded previous histories. -/
theorem depth_bound {e h K L U B C : ℕ}
    (frac : 4*C < 3*U) (bad : 4*B ≤ U)
    (count : (e-h-1)*U ≤ (K+1+L)*U+C+B) :
    e ≤ h+K+L+2 := by
  by_contra! he
  have d := Nat.mul_le_mul_right U (show K+1+L+1 ≤ e-h-1 by omega)
  rw [add_mul,one_mul] at d
  omega

/-- Use every depth strictly below e+K. The K integral labels
spent on the extra depths cancel from the final inequality. -/
theorem all_depths {e h K L U B C : ℕ}
    (frac : 4*C < 3*U) (bad : 4*B ≤ U)
    (count : (e+K-h-1)*U ≤ (K+1+L)*U+C+B) :
    e ≤ h+L+2 := by
  have h₀ := depth_bound frac bad count
  omega

/-- If the original first denominator has exponent e and the early
product exponent K, the transported denominator contains p^(e+K).
Here n is the numerator, q the denominator, and A the accumulated sum. -/
theorem exponent_transport {p n q A G J e K z : ℕ} (hp : p.Prime)
    (unit : ¬p ∣ n) (pq : p ∣ q) (eq : p^e ∣ q) (hit : p^K ∣ G)
    (transport : J*(n+A*q) = q*G*z) : p^(e+K) ∣ J := by
  have u : ¬ p ∣ n+A*q :=
    fun d => unit ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right pq A)).mpr d)
  have c := (hp.coprime_iff_not_dvd.mpr u).pow_left (e+K)
  apply c.dvd_of_dvd_mul_right
  rw [transport,pow_add]
  exact dvd_mul_of_dvd_left (mul_dvd_mul eq hit) _

/-- The original slope cannot give a seed-one code agreeing to K+1
digits at any tested depth. The valuation t of B is less than e+K. -/
theorem forbid_original {p e K n q A B x : ℕ} (hp : p.Prime)
    (pq : p ∣ q) (unit : ¬ p ∣ n) (peq : p^e ∣ q)
    (depth : ¬ p^(e+K) ∣ B) (agree : p^(K+1) ∣ x)
    (code : x*q = B*(n+A*q)) : False := by
  have u : ¬ p ∣ n+A*q :=
    fun d => unit ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right pq A)).mpr d)
  apply depth
  apply ((hp.coprime_iff_not_dvd.mpr u).pow_left (e+K)).dvd_of_dvd_mul_right
  rw [← code, pow_add, mul_comm x q]
  exact mul_dvd_mul peq (dvd_trans (pow_dvd_pow _ (by omega : K ≤ K+1)) agree)

#print axioms all_depths
#print axioms exponent_transport
#print axioms forbid_original

/-- Combining the depth bound with the terminal denominator budget. -/
theorem double_exponent {e h K L v : ℕ}
    (cap : e ≤ h+K+L+2) (terminal : e+K ≤ v) :
    2*e ≤ v+h+L+2 := by omega

#print axioms cancel_unit
#print axioms cancel_fraction
#print axioms depth_unique
#print axioms budget
#print axioms fractions
#print axioms depth_bound
#print axioms double_exponent
end A262922.Capacity
