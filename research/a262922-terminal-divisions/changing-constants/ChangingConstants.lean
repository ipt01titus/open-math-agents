import Mathlib

namespace A262922.ChangingConstants

/-- The terminal division count is bounded even when the first-add constant
is larger than one. -/
theorem terminal_length {C R E U L : ℤ} (hC : 0 < C) (hU : 1 ≤ U)
    (hE : 0 ≤ E) (balance : C+U*(R-L-1)=E) : L ≤ R+C-1 := by
  by_contra! h
  have neg : R-L-1 < 0 := by omega
  have mult : U*(R-L-1) ≤ R-L-1 := by nlinarith
  omega

/-- Absolute values in a Horner recurrence have a uniform forward bound. -/
theorem horner_abs_bound (r : ℕ) (H c : ℕ → ℤ) (g : ℕ → ℕ)
    (C B : ℤ) (_hB : 0 ≤ B) (initial : |H 0| ≤ C)
    (coeff : ∀ i < r, |c i| ≤ B)
    (multiplier : ∀ i < r, 1 ≤ g i)
    (edge : ∀ i < r, H i=(g i : ℤ)*H (i+1)+c i) :
    ∀ i ≤ r, |H i| ≤ C+i*B := by
  intro i hi
  induction i with
  | zero => simpa using initial
  | succ i ih =>
    have old := ih (by omega)
    have hg : (1:ℤ) ≤ g i := by exact_mod_cast multiplier i (by omega)
    have hc := coeff i (by omega)
    have eq : (g i : ℤ)*H (i+1)=H i-c i := by linarith [edge i (by omega)]
    have tri : |H i-c i| ≤ |H i|+|c i| := abs_sub _ _
    have gg : |(g i : ℤ)|=(g i : ℤ) := abs_of_nonneg (by omega)
    have prod : (g i : ℤ)*|H (i+1)| ≤ C+(i+1)*B := by
      rw [← gg,← abs_mul,eq]
      nlinarith
    have pos := abs_nonneg (H (i+1))
    have small : |H (i+1)| ≤ (g i : ℤ)*|H (i+1)| := by nlinarith
    simpa [Nat.cast_add,Nat.cast_one] using small.trans prod

/-- A nonzero inner Horner value bounds its multiplier. -/
theorem nonzero_multiplier_bound (r : ℕ) (H c : ℕ → ℤ) (g : ℕ → ℕ)
    (C B : ℤ) (hB : 0 ≤ B) (initial : |H 0| ≤ C)
    (coeff : ∀ i < r, |c i| ≤ B)
    (multiplier : ∀ i < r, 1 ≤ g i)
    (edge : ∀ i < r, H i=(g i : ℤ)*H (i+1)+c i)
    {i : ℕ} (hi : i < r) (nonzero : H (i+1) ≠ 0) :
    (g i : ℤ) ≤ C+(i+1)*B := by
  have old := horner_abs_bound r H c g C B hB initial coeff multiplier edge i (by omega)
  have hc := coeff i hi
  have hg : (1:ℤ) ≤ g i := by exact_mod_cast multiplier i hi
  have eq : (g i : ℤ)*H (i+1)=H i-c i := by linarith [edge i hi]
  have tri : |H i-c i| ≤ |H i|+|c i| := abs_sub _ _
  have gg : |(g i : ℤ)|=(g i : ℤ) := abs_of_nonneg (by omega)
  have positive : 1 ≤ |H (i+1)| := by
    have := abs_pos.mpr nonzero
    omega
  rw [← eq,abs_mul,gg] at tri
  nlinarith

/-- Positive coefficients force a positive value in the suffix Horner sum. -/
theorem positive_suffix (r : ℕ) (H c : ℕ → ℤ) (g : ℕ → ℕ)
    (end_value : H r=c r)
    (growth : ∀ i < r, c i+1 ≤ c (i+1))
    (multiplier : ∀ i < r, 1 ≤ g i)
    (edge : ∀ i < r, H i=(g i : ℤ)*H (i+1)+c i) :
    ∀ i ≤ r, 0 < c i → 0 < H i := by
  have backwards : ∀ d ≤ r, 0 < c (r-d) → 0 < H (r-d) := by
    intro d hd
    induction d with
    | zero => simpa only [Nat.sub_zero,end_value] using id
    | succ d ih =>
      intro hp
      have low : r-(d+1) < r := by omega
      have indices : r-(d+1)+1=r-d := by omega
      have next : 0 < c (r-d) := by
        have := growth (r-(d+1)) low
        rw [indices] at this
        omega
      have hh := ih (by omega) next
      have hg : (1:ℤ) ≤ g (r-(d+1)) := by exact_mod_cast multiplier _ low
      have he := edge (r-(d+1)) low
      rw [indices] at he
      nlinarith
  intro i hi hp
  have index : r-(r-i)=i := by omega
  simpa only [index] using backwards (r-i) (by omega) (by simpa only [index] using hp)

/-- A zero inner Horner value pays for the entire gap sum from the starting
constant. This controls the singular case for arbitrary reset constants. -/
theorem zero_prefix_cost (r : ℕ) (H c : ℕ → ℤ) (g : ℕ → ℕ)
    (C D S : ℤ) (initial : H 0 = -C) (first : c 0=D-S)
    (end_value : H r=c r)
    (growth : ∀ i < r, c i+1 ≤ c (i+1))
    (multiplier : ∀ i < r, 1 ≤ g i)
    (edge : ∀ i < r, H i=(g i : ℤ)*H (i+1)+c i)
    {j : ℕ} (hj : 0 < j) (jr : j ≤ r) (zero : H j=0) : S ≤ C+D := by
  have cj : c j ≤ 0 := by
    by_contra! h
    have := positive_suffix r H c g end_value growth multiplier edge j jr h
    omega
  have grow (i d : ℕ) (hd : i+d ≤ r) : c i+d ≤ c (i+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have old := ih (by omega)
      have last := growth (i+d) (by omega)
      rw [show i+(d+1)=i+d+1 by omega]
      push_cast
      linarith
  have negative (i : ℕ) (hi : i < j) : c i ≤ -1 := by
    have hh := grow i (j-i) (by omega)
    have index : i+(j-i)=j := by omega
    rw [index] at hh
    have pos : (1:ℤ) ≤ ((j-i : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ j-i by omega)
    omega
  have back : ∀ d ≤ j, H (j-d) ≤ 0 := by
    intro d hd
    induction d with
    | zero => simp [zero]
    | succ d ih =>
      have low : j-(d+1) < j := by omega
      have indices : j-(d+1)+1=j-d := by omega
      have hh := ih (by omega)
      have hc := negative _ low
      have hg : (1:ℤ) ≤ g (j-(d+1)) := by exact_mod_cast multiplier _ (by omega)
      have he := edge (j-(d+1)) (by omega)
      rw [indices] at he
      nlinarith
  have one : H 1 ≤ 0 := by
    have index : j-(j-1)=1 := by omega
    simpa only [index] using back (j-1) (by omega)
  have e0 := edge 0 (by omega)
  have gg : (1:ℤ) ≤ g 0 := by exact_mod_cast multiplier 0 (by omega)
  rw [initial,first] at e0
  nlinarith

/-- The gap bound for arbitrary starting constants. The zero-coefficient
case and the nonzero-coefficient case cover every Horner chain. -/
theorem gap_dichotomy (R C r S M : ℕ) (D : ℤ)
    (H c : ℕ → ℤ) (g t : ℕ → ℕ)
    (initial : H 0 = -(C:ℤ)) (first : c 0=D-S)
    (end_value : H r=c r)
    (growth : ∀ i < r, c i+1 ≤ c (i+1))
    (edge : ∀ i < r, H i=(g i : ℤ)*H (i+1)+c i)
    (products : ∀ i < r, 2^(t i) ≤ g i)
    (coeff : ∀ i < r, |c i| ≤ (C+R+S:ℕ))
    (upper : D ≤ (R:ℤ)-1)
    (gap_le : M ≤ S) (total : S ≤ r*(M+1))
    (attained : ∃ i < r, t i=M) :
    M < C+R ∨ 2^M ≤ C+r*(C+R+r*(M+1)) := by
  have mult : ∀ i < r, 1 ≤ g i := by
    intro i hi
    have hpos : 0 < 2^(t i) := pow_pos (by decide) _
    have hp := products i hi
    omega
  by_cases zero : ∃ j, 0 < j ∧ j ≤ r ∧ H j=0
  · obtain ⟨j,hj,jr,hzero⟩ := zero
    have cost := zero_prefix_cost r H c g C D S initial first end_value growth mult edge hj jr hzero
    left
    have cast : (M:ℤ) ≤ S := by exact_mod_cast gap_le
    have hh : (M:ℤ) < C+R := by omega
    exact_mod_cast hh
  · obtain ⟨i,hi,eq⟩ := attained
    have nz : H (i+1) ≠ 0 := by
      intro h
      exact zero ⟨i+1,by omega,by omega,h⟩
    have init : |H 0| ≤ (C:ℤ) := by simp [initial]
    have hh := nonzero_multiplier_bound r H c g C (C+R+S) (by positivity)
      init (by simpa only [Nat.cast_add] using coeff) mult edge hi nz
    have ng : g i ≤ C+(i+1)*(C+R+S) := by exact_mod_cast hh
    have pow : 2^M ≤ g i := by simpa only [eq] using products i hi
    have stage : (i+1)*(C+R+S) ≤ r*(C+R+S) := Nat.mul_le_mul_right _ (by omega)
    have final : r*(C+R+S) ≤ r*(C+R+r*(M+1)) :=
      Nat.mul_le_mul_left r (by omega)
    right
    omega

end A262922.ChangingConstants
#print axioms A262922.ChangingConstants.terminal_length
#print axioms A262922.ChangingConstants.nonzero_multiplier_bound
#print axioms A262922.ChangingConstants.zero_prefix_cost

#print axioms A262922.ChangingConstants.gap_dichotomy
