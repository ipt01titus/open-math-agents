import Std
namespace DM
theorem farey (p q r s a b : Nat)
    (det : p*s+1=q*r)
    (lo : p*b < a*q) (hi : a*s < r*b) :
    q+s ≤ b := by
  have x := Nat.mul_le_mul_left s (show p*b+1 ≤ a*q from lo)
  have y := Nat.mul_le_mul_left q (show a*s+1 ≤ r*b from hi)
  have z := congrArg (fun t => t*b) det
  dsimp only at z
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one,
    Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at x y z
  omega
theorem exit (n N v k : Nat) (hv : v ≤ N-k) (hk : k ≤ N)
    (hN : 64*(N*N) < 49*n) : 64*((v+k)*(v+k)) < 49*n := by
  have h : v+k ≤ N := by omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 64 (Nat.mul_le_mul h h)) hN
#print axioms farey
#print axioms exit
end DM
