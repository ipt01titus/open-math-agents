import DX
import DY
namespace DZ

-- A cut before a nonrise separates all runs. l,k are the two maxima.
theorem split (x y m j r s l k B : Nat)
    (hl : l ≤ r) (hk : k ≤ s) (front : DX.Chain y x m r)
    (marked : 4^m*(2*(x-1)) < 3^(m+(r-l))*(y+1)^2)
    (hit : 3^(m+j+B+(r+s-max l k))*(y+1)^2 ≤ 4^(m+j+B+1))
    (large : 4^(j+B+1) ≤ 2*(x-1)*3^(j+B+s)) :
    l < k ∧ 3^(j+B+(s-k))*(x+1)^2 ≤ 4^(j+B+1) := by
  have lt : l < k := by
    apply Nat.lt_of_not_ge
    intro ge
    rw [show max l k = l by omega] at hit
    exact Nat.not_lt_of_ge hit (DY.prune x y m j (r-l) s B (r+s-l)
      marked large (by omega))
  rw [show max l k = k by omega] at hit
  refine ⟨lt, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=m) (by decide : 0 < 4))
  calc
    _ = 3^(j+B+(s-k))*(4^m*(x+1)^2) := by ac_rfl
    _ ≤ 3^(j+B+(s-k))*(3^(m+r)*(y+1)^2) :=
      Nat.mul_le_mul_left _ (DX.cost front).1
    _ = 3^(j+B+(s-k)+(m+r))*(y+1)^2 := by rw [Nat.pow_add 3 (j+B+(s-k)), Nat.mul_assoc]
    _ ≤ 3^(m+j+B+(r+s-k))*(y+1)^2 := by
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by decide)
      omega
    _ ≤ _ := by rw [← Nat.pow_add 4 m]; rw [show m+(j+B+1) = m+j+B+1 by omega]; exact hit
end DZ
#print axioms DZ.split

namespace DZ
theorem gainP (u v a : Nat) (hu : 3 ≤ u) (hv : 3 ≤ v)
    (ha : 1 ≤ a) (eq : 2^a*v = 3*u+1) (ne : a ≠ 2) :
    9*(4*(v-1)) ≤ 8*(3^(1+(if a = 1 then 1 else 0))*(u-1)) := by
  split
  next h =>
    subst a
    change 2*v = 3*u+1 at eq
    change 9*(4*(v-1)) ≤ 8*(9*(u-1))
    omega
  next h =>
    have t := Nat.mul_le_mul_right v (show 2^3 ≤ 2^a from Nat.pow_le_pow_right (by decide) (by omega))
    change 8*v ≤ 2^a*v at t
    change 9*(4*(v-1)) ≤ 8*(3*(u-1))
    omega

theorem gainS (u v : Nat) (hv : 3 ≤ v) (le : 4*v ≤ 3*u+1) :
    27*(4*(v+1)^2) ≤ 25*(3*(u+1)^2) := by
  have h : 6*(v+1) ≤ 5*(u+1) := by omega
  have t := Nat.mul_le_mul h h
  rw [Nat.mul_mul_mul_comm 6 (v+1) 6 (v+1), Nat.mul_mul_mul_comm 5 (u+1) 5 (u+1)] at t
  rw [Nat.pow_two, Nat.pow_two]
  omega

theorem leaf (m j R X : Nat) (identity : j+R=2*m+X) :
    (27*m ≤ 17*j ↔ 17*R ≤ 7*m+17*X) := by omega
end DZ
#print axioms DZ.gainP
#print axioms DZ.gainS
#print axioms DZ.leaf
