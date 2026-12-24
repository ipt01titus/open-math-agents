import Std
namespace DY

theorem residual (r s l k t : Nat) (hl : l ≤ r) (hk : k ≤ s)
    (ht : t ≤ l+k) : r-l+(s-k) ≤ r+s-t := by omega

theorem prune (x y m j r f B F : Nat)
    (prefixBound : 4^m*(2*(x-1)) < 3^(m+r)*(y+1)^2)
    (gate : 4^(j+B+1) ≤ 2*(x-1)*3^(j+B+f))
    (hf : r+f ≤ F) :
    4^(m+j+B+1) < 3^(m+j+B+F)*(y+1)^2 := by
  calc
    _ = 4^m * 4^(j+B+1) := by rw [← Nat.pow_add]; congr 1; omega
    _ ≤ 4^m * (2*(x-1)*3^(j+B+f)) := Nat.mul_le_mul_left _ gate
    _ = (4^m*(2*(x-1)))*3^(j+B+f) := by ac_rfl
    _ < (3^(m+r)*(y+1)^2)*3^(j+B+f) :=
      Nat.mul_lt_mul_of_pos_right prefixBound (Nat.pow_pos (by decide))
    _ = 3^(m+r+(j+B+f))*(y+1)^2 := by rw [Nat.pow_add 3 (m+r)]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end DY
#print axioms DY.residual
#print axioms DY.prune
