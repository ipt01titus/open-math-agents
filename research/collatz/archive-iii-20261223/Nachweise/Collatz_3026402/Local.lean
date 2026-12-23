import Std
namespace DP
theorem dpLayers (x n : Nat) (h : x < 2*n) : 3*x+1 < 6*n := by omega
theorem dpLoop (u d l : Nat) (h : u = d) (hk : l ≤ u+d) : l ≤ 2*u := by omega

def A : Nat := 11571718688839
def Q : Nat := 18340740190704
def R : Nat := 6050001
def D : Nat := 2460
def cap (y : Nat) := (631*y+999)/1000

set_option exponentiation.threshold 1100 in
set_option maxRecDepth 8192 in
theorem certificate :
    1000 * A * ((64*6050000+65)*2^29 + A) < 693*3*2^100 ∧
    2^23 * 2 * Q < 3*2^71 ∧ 2^100 < 3^64 ∧ 2^1000 < 3^631 := by decide

theorem gap (p S : Nat) (h : 0 < p) (hp : p < A)
    (lt : Q*p < A*S) : Q*p+1 ≤ A*S ∧ 0 < p ∧ p < A := by omega

theorem groupedCheck : (R+D-1)/D = D ∧
    631*(2*(R+D)*1000+R*(R+D)+D*D*(D+1))+2000*(R+2*D)<2000*A := by decide

theorem groupArithmetic (w v t : Nat) 
    (hw : 2*v ≤ R*(R+D)+D*D*(D+1))
    (hv : 1000*w ≤ 631*(1000*(R+D)+v)+1000*(R+2*D))
    (hl : t ≤ w) : t < A := by
  unfold R D at *
  unfold A
  omega

theorem large (h : Nat) (hh : 46 ≤ h) :
    (6050000+2)*(16*(h+1)+20+6050001)+1 < 2^h := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hh
  clear hh
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.add_succ 46 i, Nat.pow_succ]
    omega

theorem smallEndpoint (p L N : Nat) (bound : N ≤ 6050000)
    (hL : L ≤ 64) (h : p ≤ N*L+L+1) : p ≤ 387200065 := by
  have t := Nat.mul_le_mul bound hL
  omega

#print axioms groupArithmetic
#print axioms large
-- Positivity of A*G and p*E < ln 2 imply Q*p < A*S+1.
-- This lemma also rules out equality without any real arithmetic.
theorem determinant (p S : Nat) (h : 0 < p) (hp : p < A)
    (bound : Q*p < A*S+1) : Q*p+1 ≤ A*S := by
  have ne : Q*p ≠ A*S := by
    intro he
    have hg : Nat.gcd A Q = 1 := by decide
    have hd : A ∣ Q*p := he.symm ▸ Nat.dvd_mul_right A S
    have ht := Nat.dvd_gcd (Nat.dvd_mul_right A p) hd
    rw [Nat.gcd_mul_right, hg, Nat.one_mul] at ht
    exact Nat.not_le.mpr hp (Nat.le_of_dvd h ht)
  exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ bound) ne)

#print axioms determinant
end DP
