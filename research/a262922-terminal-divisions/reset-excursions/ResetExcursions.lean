import Mathlib

namespace A262922.ResetExcursions

/-- Backwards along a division run ending at modulus m, a reduced numerator
is strictly greater than its distance from the reset. -/
theorem terminal_numerator (m L : ℕ) (large : L ≤ m)
    (P Q g : ℕ → ℕ)
    (positive : ∀ i ≤ L, 0 < P i ∧ 0 < Q i)
    (reduced : ∀ i ≤ L, (P i).Coprime (Q i))
    (denom : ∀ i ≤ L, Q i ∣ m)
    (step : ∀ i < L,
      2 ≤ g i ∧ g i ∣ m-(i+1) ∧
      P (i+1)*Q i = P i*g i*Q (i+1)) :
    L < P L := by
  have bound : ∀ i ≤ L, i < P i := by
    intro i hi
    induction i with
    | zero => exact (positive 0 (by omega)).1
    | succ i ih =>
      have small : i < L := by omega
      have old := ih (by omega)
      obtain ⟨hg, hm, eq⟩ := step i small
      have dv : P i ∣ P (i+1) := by
        apply (reduced i (by omega)).dvd_of_dvd_mul_right
        rw [eq]
        exact ⟨g i*Q (i+1),by ring⟩
      have up : P i ≤ P (i+1) := Nat.le_of_dvd (positive (i+1) hi).1 dv
      by_contra! bad
      have ep : P (i+1) = P i := by omega
      have ei : P i = i+1 := by omega
      have ee : Q i = g i*Q (i+1) := by
        rw [ep, mul_assoc] at eq
        exact Nat.eq_of_mul_eq_mul_left (positive i (by omega)).1 eq
      have gq : g i ∣ Q i := ⟨Q (i+1),ee⟩
      have gm : g i ∣ m := gq.trans (denom i (by omega))
      have gi : g i ∣ i+1 := by
        have hsub : m-(m-(i+1)) = i+1 := by omega
        rw [← hsub]
        exact Nat.dvd_sub gm hm
      have one : g i ∣ 1 := by
        rw [← (reduced i (by omega)).gcd_eq_one]
        exact Nat.dvd_gcd (ei ▸ gi) gq
      have := Nat.le_of_dvd (by decide : 0 < 1) one
      omega
  exact bound L le_rfl

/-- Exact balance for an excursion with two additions. A is the product of
the t divisions between them, and L counts the divisions after the second. -/
theorem two_add_balance {R C A t L : ℕ} (hR : 3 ≤ R) (hC : 0 < C)
    (ht : t ≤ A) (empty : t=0 → A=1) (num : L ≤ A)
    (balance : C+(A+1)*(R-1)=(A+1)*L+t+1) :
    R-1 ≤ L ∧ 0 < t ∧ t+1 ≤ C := by
  have lower : R-1 ≤ L := by
    by_contra! bad
    have hh := Nat.mul_le_mul_left (A+1) (show L+1 ≤ R-1 by omega)
    nlinarith
  have cost : t+1 ≤ C := by
    have hh := Nat.mul_le_mul_left (A+1) lower
    omega
  have nonempty : 0 < t := by
    by_contra! bad
    have := empty (by omega)
    omega
  exact ⟨lower,nonempty,cost⟩

/-- Starting at 1 requires at least three additions before the next reset,
when R is at least three. -/
theorem no_two_add_from_one {R A t L : ℕ} (hR : 3 ≤ R)
    (ht : t ≤ A) (empty : t=0 → A=1) (num : L ≤ A)
    (balance : 1+(A+1)*(R-1)=(A+1)*L+t+1) : False := by
  obtain ⟨_,pos,cost⟩ := two_add_balance hR (by decide : 0 < 1) ht empty num balance
  omega

/-- The arithmetic bound stated directly for reduced rational slopes. -/
theorem terminal_rat_numerator (m L : ℕ) (large : L ≤ m)
    (s : ℕ → ℚ) (g : ℕ → ℕ)
    (positive : ∀ i ≤ L, 0 < s i)
    (denom : ∀ i ≤ L, (s i).den ∣ m)
    (step : ∀ i < L, 2 ≤ g i ∧ g i ∣ m-(i+1) ∧
      s (i+1) = (g i : ℚ)*s i) :
    L < (s L).num.natAbs := by
  let P := fun i => (s i).num.natAbs
  let Q := fun i => (s i).den
  have ppos (i : ℕ) (hi : i ≤ L) : 0 < P i := by
    exact Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr (positive i hi)))
  have repr (i : ℕ) (hi : i ≤ L) : (P i : ℚ)/(Q i : ℚ)=s i := by
    have nn := (Rat.num_pos.mpr (positive i hi)).le
    have cast : (P i : ℤ)=(s i).num := by
      dsimp [P]
      rw [Int.natCast_natAbs,abs_of_nonneg nn]
    calc
      _ = ((s i).num : ℚ)/(s i).den := by
        have cq : (P i : ℚ)=((s i).num : ℚ) := by exact_mod_cast cast
        rw [cq]
      _ = s i := Rat.num_div_den _
  apply terminal_numerator m L large P Q g
  · intro i hi
    exact ⟨ppos i hi, Rat.den_pos _⟩
  · intro i hi
    exact Rat.reduced _
  · exact denom
  · intro i hi
    obtain ⟨hg,hm,edge⟩ := step i hi
    refine ⟨hg,hm,?_⟩
    have left := (repr (i+1) (by omega)).trans edge
    rw [← repr i (by omega)] at left
    have qi : (Q i : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos (s i)).ne'
    have qj : (Q (i+1) : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos (s (i+1))).ne'
    field_simp at left
    have ee : P (i+1)*Q i = Q (i+1)*g i*P i := by exact_mod_cast left
    nlinarith [ee]

/-- The balance equation follows from the actual update moduli of two adds. -/
theorem two_add_geometry {R C A t L a : ℕ} (hR : 1 ≤ R)
    (aligned : C+a+R+A*(a+t+1+R)=(a+t+L+2)*(A+1)) :
    C+(A+1)*(R-1)=(A+1)*L+t+1 := by
  have rr : R=R-1+1 := by omega
  nlinarith

/-- The product of t nontrivial ordinary divisors is greater than t. -/
theorem divisor_product (t : ℕ) (g : ℕ → ℕ)
    (nontrivial : ∀ i < t, 2 ≤ g i) :
    t < ∏ i ∈ Finset.range t, g i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have old := ih (fun i hi => nontrivial i (by omega))
    have last := nontrivial t (by omega)
    rw [Finset.prod_range_succ]
    nlinarith

/-- The preceding geometry with three additions, starting from 1. -/
theorem three_add_geometry {R A B t v L a : ℕ}
    (aligned : 1+a+R+A*(a+t+1+R)+A*B*(a+t+v+2+R)=
      (a+t+v+L+3)*(1+A+A*B)) :
    L+1 < R ∧
      (R-(L+1))*(1+A+A*B)=(A+1)*(v+1)+t := by
  have geometry : (1+A+A*B)*R =
      (1+A+A*B)*(L+1)+(A+1)*(v+1)+t := by nlinarith
  have strict : L+1 < R := by
    by_contra! h
    have := Nat.mul_le_mul_left (1+A+A*B) h
    nlinarith
  refine ⟨strict,?_⟩
  have rr : R=R-(L+1)+(L+1) := by omega
  rw [rr] at geometry
  nlinarith

/-- The same bound for any actual run of positive integer gcd divisions. -/
theorem integer_division_run (a L : ℕ) (hm : 0 < a+L)
    (b g : ℕ → ℕ) (positive : ∀ i ≤ L, 0 < b i)
    (step : ∀ i < L, 2 ≤ g i ∧ g i ∣ a+i ∧
      b (i+1)*g i=b i) :
    L < ((b 0 : ℚ)/(a+L)).num.natAbs := by
  let m := a+L
  let s := fun i => (b (L-i) : ℚ)/m
  let G := fun i => g (L-(i+1))
  have all := terminal_rat_numerator m L (by dsimp [m]; omega) s G
  suffices bound : L < (s L).num.natAbs by simpa [s,m] using bound
  apply all
  · intro i hi
    dsimp [s]
    exact div_pos (by exact_mod_cast positive (L-i) (by omega)) (by exact_mod_cast hm)
  · intro i hi
    have dv := Rat.den_dvd (b (L-i) : ℤ) (m : ℤ)
    simpa only [s, Rat.divInt_eq_div,Int.cast_natCast,Int.natCast_dvd_natCast] using dv
  · intro i hi
    let k := L-(i+1)
    have kl : k < L := by dsimp [k]; omega
    obtain ⟨hg,hd,eq⟩ := step k kl
    have ks : k+1=L-i := by dsimp [k]; omega
    have indices : a+k=m-(i+1) := by dsimp [k,m]; omega
    refine ⟨hg,indices ▸ hd,?_⟩
    have cast : (b k : ℚ)=(g k : ℚ)*b (k+1) := by exact_mod_cast (by nlinarith [eq] : b k=g k*b (k+1))
    change (b k : ℚ)/m = (g k : ℚ)*((b (L-i) : ℚ)/m)
    rw [← ks,cast]
    ring

end A262922.ResetExcursions

#print axioms A262922.ResetExcursions.terminal_numerator
#print axioms A262922.ResetExcursions.no_two_add_from_one

#print axioms A262922.ResetExcursions.terminal_rat_numerator
#print axioms A262922.ResetExcursions.two_add_geometry

#print axioms A262922.ResetExcursions.integer_division_run
#print axioms A262922.ResetExcursions.three_add_geometry
