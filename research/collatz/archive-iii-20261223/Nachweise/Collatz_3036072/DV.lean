import Std
namespace DV

-- u,v are the positive half-differences (odd input or output minus 1)/2.
theorem twos (d u v : Nat) (hv : 0 < v) (chain : 4^d*v = 3^d*u) :
    3^d ∣ v ∧ 2*3^d ≤ 2*v := by
  have cop : Nat.gcd (3^d) (4^d) = 1 := by
    apply Nat.gcd_pow_left_of_gcd_eq_one
    rw [Nat.gcd_comm]
    apply Nat.gcd_pow_left_of_gcd_eq_one
    decide
  have hd : 3^d ∣ 4^d*v := by rw [chain]; exact Nat.dvd_mul_right _ _
  have g := Nat.dvd_gcd (Nat.dvd_mul_right (3^d) v) hd
  rw [Nat.gcd_mul_right, cop, Nat.one_mul] at g
  exact ⟨g, Nat.mul_le_mul_left 2 (Nat.le_of_dvd hv g)⟩

-- All quantities here may be in common fixed-point units.
theorem combine (f d lam h a b x xs e1 e2 c1 c2 loss one1 one2 : Nat)
    (base : d+h+a+b+x+xs ≤ f+lam+2*(e1+e2))
    (front : c1+2*e1 ≤ a+one1)
    (back : c2+2*e2 ≤ b+one2+x+loss)
    (terminal : loss ≤ h) :
    d+c1+c2 ≤ f+lam+one1+one2 := by omega

-- Units of 10^-3, reserving 0.001 N for small errors
theorem frontWindow (n marked : Nat) (pos : 0 < n)
    (dense : 499*n ≤ 1000*marked)
    (cover : 1000*marked ≤ 585*(n-marked)+201*n) : False := by omega

theorem backWindow (n marked : Nat) (pos : 0 < n)
    (dense : 499*n ≤ 1000*marked)
    (cover : 2000*marked ≤ 817*n) : False := by omega

end DV
#print axioms DV.twos
#print axioms DV.combine
#print axioms DV.frontWindow
#print axioms DV.backWindow
