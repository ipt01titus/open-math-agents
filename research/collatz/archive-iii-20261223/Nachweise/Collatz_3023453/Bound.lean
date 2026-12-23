import Std
namespace DN

theorem dnRhin (m b : Nat) (h : 2^(143*b) < 2^(10*m)) : 143*b < 10*m := by
  apply Nat.lt_of_not_ge
  intro hn
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (show 2>0 by decide) hn) h

theorem dnWindow (t a : Nat) (h : t ≤ 2^a) : t*t ≤ 2^(2*a) := by
  rw [Nat.two_mul,Nat.pow_add]
  exact Nat.mul_le_mul h h

theorem branch (x : Int) (lo : -107000 ≤ 100000*x - 63092)
    (hi : 100000*x - 63094 ≤ 107000) :
    x=0 ∨ x=1 := by omega

theorem lag (j : Nat) (hj : 18 ≤ j) :
    262144*(j-17) ≤ 2^j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.add_succ, Nat.pow_succ]
    omega

theorem ceiling (m j : Nat) (hj : 18 ≤ j) (hm : 2^j ≤ m)
    (hu : m < 2^(j+1)) :
    143*(j+2+ (9+1726*(m+3)/24727)) < 10*m ∧ m+5 ≤ 2^(j+2) := by
  have step := lag j hj
  rw [Nat.pow_succ] at hu
  rw [Nat.pow_succ, Nat.pow_succ]
  omega

def limit (m : Nat) := (m+4)*2^(9+1726*(m+3)/24727)+(m+3)

theorem large (m j : Nat) (hj : 18 ≤ j) (hm : 2^j ≤ m)
    (hu : m < 2^(j+1)) :
    (limit m)^143 < 2^(10*m) := by
  obtain ⟨step,upper⟩ := ceiling m j hj hm hu
  let e := 9+1726*(m+3)/24727
  have gap : m+3 ≤ 2^e := by
    have h := lag j hj
    have le : j+2 ≤ e := by unfold e; omega
    exact Nat.le_trans (by omega : m+3 ≤ 2^(j+2))
      (Nat.pow_le_pow_right (show 2>0 by decide) le)
  have bd : limit m ≤ 2^(j+2+e) := by
    rw [Nat.pow_add]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (2^e) upper)
    rw [Nat.succ_mul (m+4)]
    exact Nat.add_le_add_left gap _
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left bd 143)
  rw [← Nat.pow_mul, Nat.mul_comm _ 143]
  have h := Nat.pow_le_pow_right (show 2>0 by decide) step
  rw [Nat.pow_succ] at h
  have pos : 0 < 2^(143*(j+2+e)) := Nat.pow_pos (by decide)
  change 2^(143*(j+2+e)) * 2 ≤ 2^(10*m) at h
  omega

#print axioms large
end DN
