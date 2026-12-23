import Std
namespace Orbit
theorem doWindow (a b k : Nat) (h : a*k ≤ b) (hk : k > 0) : a ≤ b :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ hk) h
theorem doScale (a b c : Nat) (h : a+b ≤ c) : a ≤ c := by omega

def threshold (m : Nat) := (m+4)*2^(12+3493*m/50000)

theorem lag (j : Nat) (hj : 19 ≤ j) :
    524288*(j-18) ≤ 2^j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.add_succ, Nat.pow_succ]
    omega

theorem large (m j : Nat) (hj : 19 ≤ j) (hm : 2^j ≤ m)
    (hu : m < 2^(j+1)) :
    (threshold m)^143 < 2^(10*m) := by
  have step := lag j hj
  rw [Nat.pow_succ] at hu
  have upper : m+4 ≤ 2^(j+2) := by
    rw [Nat.pow_succ,Nat.pow_succ]
    omega
  have exponent : 143*(j+2+(12+3493*m/50000)) < 10*m := by omega
  have h := Nat.pow_le_pow_right (show 2>0 by decide) exponent
  rw [Nat.pow_succ] at h
  have pos : 0 < 2^(143*(j+2+(12+3493*m/50000))) := Nat.pow_pos (by decide)
  unfold threshold
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ upper) 143)
  rw [← Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm _ 143]
  omega

theorem lower (m : Nat) (hm : 71 ≤ m) :
    4915200 ≤ threshold m ∧ 100*(m+3) ≤ threshold m := by
  have he : 16 ≤ 12+3493*m/50000 := by omega
  have h := Nat.mul_le_mul_left (m+4) (Nat.pow_le_pow_right (show 2>0 by decide) he)
  unfold threshold
  omega

theorem starts (H k P R L : Nat) (hk : 100*k ≤ H) (hP : 100 ≤ P)
    (hR : P*R ≤ H) (hL : H ≤ L+k+R) : 98*H ≤ 100*L := by
  have h := Nat.mul_le_mul_right R hP
  omega

theorem average (H k P L R S : Nat) (hR : P*R ≤ H)
    (hL : 98*H ≤ 100*L) (hS : S ≤ k*R) : 98*P*S ≤ 100*k*L := by
  calc
    _ ≤ 98*P*(k*R) := Nat.mul_le_mul_left _ hS
    _ = 98*k*(P*R) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ 98*k*H := Nat.mul_le_mul_left _ hR
    _ = k*(98*H) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ k*(100*L) := Nat.mul_le_mul_left _ hL
    _ = _ := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
#print axioms large
#print axioms lower
#print axioms starts
#print axioms average
end Orbit
