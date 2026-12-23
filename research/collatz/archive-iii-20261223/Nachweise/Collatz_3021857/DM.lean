import Std
namespace DM
theorem dmPairs (t d r : Nat) (h : r ≤ t-d+1) (hd : d ≤ t) :
    2*d ≤ t+1+(d-r) := by omega
theorem dmBudget (v n : Nat) (h : 6500000*v ≤ n) (hn : 0<n) :
    6388000*v < n := by omega

-- A witness to the inverse of 190537 modulo 301994.
theorem rearrange (a b c d : Int) (h : a-b = c-d) : a-c = b-d := by omega

theorem small (z w : Int) (lo : z > -301994) (hi : z < 301994)
    (eq : z = 301994*w) : z = 0 := by omega

theorem distinct (t u a b : Int)
    (lo : t-u > -301994) (hi : t-u < 301994)
    (eq : 301994*a-190537*t = 301994*b-190537*u) : t = u := by
  apply Int.sub_eq_zero.mp
  apply small (t-u) (125743*(a-b) - 79335*(t-u)) lo hi
  have e : 301994*(a-b) = 190537*(t-u) := by
    rw [Int.mul_sub, Int.mul_sub]
    exact rearrange _ _ _ _ eq
  rw [Int.mul_sub, Int.mul_left_comm 301994 125743, e,
    ← Int.mul_assoc, ← Int.mul_assoc, ← Int.sub_mul]
  change t-u = (1 : Int) * (t-u)
  rw [Int.one_mul]

theorem quota (n j t d : Nat) (hn : 2^71 ≤ n) (hj : 1 ≤ j)
    (ht : 8192*t ≤ n*j) (hd : 1000*d ≤ 631*t+999) :
    8192000*d ≤ 632*(n*j) := by
  have h := Nat.le_mul_of_pos_right n hj
  omega

theorem phase (n v : Nat) (hn : 2^71 ≤ n)
    (blocks : 8192*301994*v ≤ 347*(n+2*8192*301994)) :
    7100000*v < n := by omega

theorem escape (n H good high : Nat) (hn : 2^71 ≤ n) (hH : H=n/2048)
    (bound : 50*2048*good < 47*n)
    (cover : H+1 ≤ 69+good+70*high) : H < 1200*high := by omega

theorem width (n x : Nat) (hn : 2^71 ≤ n) (hx : n ≤ x) :
    1000000*x > 999999*(x+69*19) := by omega

theorem telescoping (L M s e paid : Nat)
    (hs : s ≤ M*M)
    (h : L+e ≤ M+paid+s) : L ≤ paid+M+M*M := by omega
#print axioms distinct
#print axioms quota
#print axioms phase
#print axioms escape
#print axioms width
#print axioms telescoping
end DM
