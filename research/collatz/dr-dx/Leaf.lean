import Std
namespace Leaf
def T (n : Nat) := if n%2=0 then n/2 else (3*n+1)/2
def count : Nat → Nat → Nat
 | 0,_ => 0
 | k+1,n => n%2 + count k (T n)

theorem cylinder (k n q : Nat) : count k (n+2^k*q) = count k n := by
  induction k generalizing n q with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm (2^k) 2 q, count, count]
    have same : (n+2^k*q*2)%2 = n%2 := by omega
    rw [same]
    by_cases h : n%2=0
    · have eq : T (n+2^k*q*2) = T n + 2^k*q := by
        unfold T
        rw [same, if_pos h, if_pos h]
        omega
      rw [eq,ih]
    · have eq : T (n+2^k*q*2) = T n + 2^k*(q*3) := by
        unfold T
        rw [same, if_neg h, if_neg h, ← Nat.mul_assoc]
        omega
      rw [eq,ih]

theorem family (q : Nat) : 27 * count 16 (1535 + 2^16*q) ≤ 17 * 16 := by
  rw [cylinder]
  decide
end Leaf
#print axioms Leaf.family
