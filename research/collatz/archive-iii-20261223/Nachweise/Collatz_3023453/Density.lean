import Std
namespace DN
theorem lag2 (j : Nat) (hj : 18 ≤ j) :
    262144*(j-17) ≤ 2^j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.add_succ, Nat.pow_succ]
    omega

def overhead (m : Nat) :=
  if m+4 ≤ 524288 then 0 else (22*(m+4)+524287)/524288
def power (m : Nat) := 9 + 1726*(m+3)/24727 + overhead m

theorem exponents (m j : Nat) (hj : 18 ≤ j) (hm : 2^j ≤ m)
    (hu : m < 2^(j+1)) :
    143*(j+3+power m) < 10*m ∧ 2*(m+4) ≤ 2^(j+3) := by
  have step := lag2 j hj
  rw [Nat.pow_succ] at hu
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
  unfold power overhead
  split <;> omega

theorem rhinBound (m j : Nat) (hj : 18 ≤ j) (hm : 2^j ≤ m)
    (hu : m < 2^(j+1)) :
    (2*((m+4)*2^(power m)))^143 < 2^(10*m) := by
  obtain ⟨step,upper⟩ := exponents m j hj hm hu
  have h := Nat.pow_le_pow_right (show 2>0 by decide) step
  rw [Nat.pow_succ] at h
  have pos : 0 < 2^(143*(j+3+power m)) := Nat.pow_pos (by decide)
  rw [← Nat.mul_assoc]
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ upper) 143)
  rw [← Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm _ 143]
  omega

theorem density (H k W L high : Nat)
    (hH : 4*W+k ≤ H) (hW : 0<W)
    (hL : 2*L < 2*W+(H-k))
    (cover : H-k-L ≤ 524288*high) : H-k < 2097152*high := by omega
#print axioms rhinBound
#print axioms density
end DN
