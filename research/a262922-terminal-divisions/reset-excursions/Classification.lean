import Mathlib
namespace A262922.ResetExcursions

private theorem pow_bound (k : ℕ) : 2*(k+3)+2 ≤ 2^(k+3) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k+1+3=(k+3)+1 by omega, pow_succ]
    nlinarith

private theorem pow_bound_two (k : ℕ) : k+2+2 ≤ 2^(k+2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k+1+2=(k+2)+1 by omega,pow_succ]
    nlinarith

/-- The three possible products and gaps in a three-add excursion starting at 1. -/
theorem three_add_classification {A B t v D : ℕ}
    (hA : 2^t ≤ A) (hB : 2^v ≤ B)
    (taBound : t < A) (vbBound : v < B) (hD : 0 < D)
    (balance : D*(1+A+A*B)=(A+1)*(v+1)+t) :
    (t=0 ∧ v=1 ∧ A=1 ∧ B=2 ∧ D=1) ∨
    (t=0 ∧ v=2 ∧ A=1 ∧ B=4 ∧ D=1) ∨
    (t=1 ∧ v=1 ∧ A=2 ∧ B=2 ∧ D=1) := by
  have Ap : 0 < A := by omega
  have cap : 1+A+A*B ≤ (A+1)*(v+1)+t := by
    have := Nat.le_mul_of_pos_left (1+A+A*B) hD
    nlinarith
  have vsmall : v ≤ 2 := by
    by_contra! big
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le big
    have vb : 2*v+2 ≤ 2^v := by
      rw [hk]
      simpa [Nat.add_comm] using pow_bound k
    have mult : A*(2*v+2) ≤ A*B := Nat.mul_le_mul_left A (vb.trans hB)
    nlinarith
  have vpos : 0 < v := by
    by_contra! z
    have vzero : v=0 := by omega
    rw [vzero] at cap
    nlinarith
  have cases : v=1 ∨ v=2 := by omega
  rcases cases with ev | ev
  · subst v
    norm_num at hB cap balance
    have two : B=2 := by nlinarith
    subst B
    have ta : A=t+1 := by nlinarith
    have deq : D=1 := by nlinarith
    have ts : t ≤ 1 := by
      by_contra! big
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le big
      have hh : t+2 ≤ 2^t := by
        rw [hk]
        simpa [Nat.add_comm] using pow_bound_two k
      omega
    rcases (show t=0 ∨ t=1 by omega) with et | et
    · left
      omega
    · right; right
      omega
  · subst v
    norm_num at hB cap balance
    have one : A=1 := by nlinarith
    subst A
    have tz : t=0 := by omega
    subst t
    have deq : D=1 := by nlinarith
    have four : B=4 := by nlinarith
    right; left
    omega

/-- The remaining three-add pattern cannot occur in consecutive excursions. -/
theorem no_adjacent_three_add {R n : ℕ}
    (range : R=4 ∨ R=6 ∨ R=8)
    (first : n%7=1) (second : (n+R+4)%7=1) : False := by
  rcases range with h|h|h <;> omega

end A262922.ResetExcursions
#print axioms A262922.ResetExcursions.three_add_classification
#print axioms A262922.ResetExcursions.no_adjacent_three_add
