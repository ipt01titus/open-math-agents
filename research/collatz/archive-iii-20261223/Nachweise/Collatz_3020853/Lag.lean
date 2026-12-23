import Std
namespace DL
def T (x : Nat) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def state (x : Nat) : Nat → Nat
 | 0 => x
 | k+1 => T (state x k)
def odds (x : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => odds x k + (state x k % 2)

theorem dlBlock (k d : Nat) (h : 2^k ≤ 3^d) : 2^k * 2^d ≤ 6^d := by
  rw [show (6:Nat)=3*2 by decide, Nat.mul_pow]
  exact Nat.mul_le_mul_right _ h
theorem dlMeeting (v c : Nat) (h : c < v) : ¬ v ≤ c := by omega

theorem affine (x k : Nat) :
    2^k * (state x k + 1) ≤ 3^(odds x k) * (x+2^k) := by
  induction k with
  | zero => simp [state,odds]
  | succ k ih =>
    rw [odds, state, Nat.pow_succ, Nat.pow_add]
    by_cases h : state x k % 2 = 0
    · rw [h, Nat.pow_zero, Nat.mul_one, Nat.mul_assoc]
      have h1 : 2 * (T (state x k) + 1) = state x k + 1 + 1 := by
        simp only [T,h,if_true]; omega
      rw [h1, Nat.mul_add, Nat.mul_one, Nat.mul_two, ← Nat.add_assoc, Nat.mul_add (3^_) (x+_)]
      exact Nat.add_le_add ih (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    · have h2 : state x k % 2 = 1 := by omega
      have h1 : 2 * (T (state x k) + 1) = 3 * (state x k + 1) := by
        simp only [T,h,if_false]; omega
      rw [h2, Nat.pow_one, Nat.mul_assoc, h1, Nat.mul_left_comm,
          Nat.mul_comm (3^_) 3, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 3 (Nat.le_trans ih
        (Nat.mul_le_mul_left _ (by omega)))

theorem compress (x k : Nat) (hx : x < 2^(k+1))
    (h : 2*3^(odds x (k+1)) ≤ 2^k) :
    state x (k+1) < 2^k := by
  have b := affine x (k+1)
  have c := Nat.mul_le_mul_left (3^(odds x (k+1)))
    (show x+2^(k+1) ≤ 2*2^(k+1) by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_comm (2*_)] at c
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans b (Nat.le_trans c
    (Nat.mul_le_mul_left _ h))) (Nat.pow_pos (by decide))

-- Crossing an upper boundary and still staying above the lower one.
theorem exception (x k : Nat) (hx : x < 2^(k+1))
    (hy : 2^k ≤ state x (k+1)) : 2^k < 2*3^(odds x (k+1)) := by
  exact Nat.lt_of_not_ge (fun h => Nat.not_lt_of_ge hy (compress x k hx h))
end DL

namespace DL
-- Scale the interval and the period remainder to the same units.
theorem density (v n : Nat) (hn : 2^71 ≤ n)
    (bound : v * (2800 * 162129586585337856) ≤
      65161576508563 * n + 553129428135177633142287559827 * (9*2800)) :
    6388000*v < n := by omega

theorem hits (n H d : Nat) (hn : 2^71 ≤ n) (hH : 2048*H ≤ n)
    (hd : 1000*d ≤ 631*H+999) : 2048000*d ≤ 632*n := by omega

theorem window (n x : Nat)
    (hx : (6144000 - 632) * 4000 * x ≤ 6144000 * 4001 * n)
    (hn : 2^71 ≤ n) : 2800*x < 2801*n := by omega

theorem partner (n x b : Nat) (hn : 2^71 ≤ n)
    (hx : 2800*x < 2801*n) (hb : 2000*b ≤ 1999*(x+56)) :
    b < n := by omega

theorem oddLimit (a j : Nat) (hj : j ≤ 56)
    (ha : 4*3^a < 9*2^j) : a ≤ 36 := by
  apply Nat.le_of_not_gt
  intro h
  have h1 := Nat.pow_le_pow_right (show 3 > 0 by decide) (show 37 ≤ a by omega)
  have h2 := Nat.pow_le_pow_right (show 2 > 0 by decide) hj
  omega
#print axioms affine
#print axioms compress
#print axioms density
#print axioms hits
#print axioms window
#print axioms partner
#print axioms oddLimit
end DL
