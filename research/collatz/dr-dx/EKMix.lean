import EK
namespace EK
open Leaf ED EC
theorem lower (k m : Nat) :
    3^(count k m)*(m+1) ≤ 2^k*(go k m+1) := by
  induction k generalizing m with
  | zero => simp [count,go]
  | succ k ih =>
    have step : 3^(m%2)*(m+1) ≤ 2*(T m+1) := by
      by_cases e : m%2=0
      · rw [e,Nat.pow_zero];unfold T;split <;> omega
      · rw [show m%2=1 by omega,Nat.pow_one];unfold T;split <;> omega
    rw [count,go,Nat.pow_add,Nat.pow_succ']
    calc
      _ = 3^(count k (T m))*(3^(m%2)*(m+1)) := by ac_rfl
      _ ≤ 3^(count k (T m))*(2*(T m+1)) := Nat.mul_le_mul_left _ step
      _ = 2*(3^(count k (T m))*(T m+1)) := by ac_rfl
      _ ≤ 2*(2^k*(go k (T m)+1)) := Nat.mul_le_mul_left _ (ih _)
      _ = _ := by ac_rfl

def Gap (d k b : Nat) := (2^k)^10*3^b < (3^d)^10*2^b

theorem mixed (n i m k b : Nat) (big : 1000≤n) (alive : live i n 0=1)
    (low : 27*count i n ≤ 17*i+b) (credit : 17*k+b≤27*count k m)
    (gap : Gap (count k m) k b) (unit : m%3≠0)
    (path : live k m 0=1) (goal : go k m=go i n) : EJ.Match n m i k := by
  obtain ⟨s,e,f,_⟩ := control n i n 0 big (by simp [G,R]) alive
  have v := (adjust n _ s (b-s) f).1
  rw [show s+(b-s)=b by omega] at v
  have l := Nat.pow_le_pow_left (lower k m) 10
  rw [goal,Nat.mul_pow,Nat.mul_pow] at l
  unfold G R at v
  have p := Nat.mul_lt_mul_of_pos_right gap (Nat.pow_pos (n:=10) (show 0<n+1 by omega))
  refine ⟨?_,unit,path,by omega,goal⟩
  apply Nat.lt_of_not_ge
  intro h
  have j := Nat.pow_le_pow_left (Nat.succ_le_succ h) 10
  apply Nat.not_le_of_lt p
  calc
    _ = 2^b*((3^(count k m))^10*(n+1)^10) := by ac_rfl
    _ ≤ 2^b*((3^(count k m))^10*(m+1)^10) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ j)
    _ ≤ 2^b*((2^k)^10*(go i n+1)^10) := Nat.mul_le_mul_left _ l
    _ = (2^k)^10*(2^b*(go i n+1)^10) := by ac_rfl
    _ ≤ (2^k)^10*(3^b*(n+1)^10) := Nat.mul_le_mul_left _ v
    _ = _ := by ac_rfl

theorem gaps : Gap 3 4 12 ∧ Gap 4 5 22 ∧ Gap 5 6 32 ∧ Gap 5 7 15 := by unfold Gap;decide
end EK
#print axioms EK.mixed
#print axioms EK.gaps
