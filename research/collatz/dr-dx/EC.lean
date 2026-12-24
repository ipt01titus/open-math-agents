import Leaf
namespace EC
open Leaf

-- row k f sums f on 0,...,2^k-1, with even/odd indices split first.
def row : Nat → (Nat → Nat) → Nat
 | 0,f => f 0
 | k+1,f => row k (fun i => f (2*i)) + row k (fun i => f (2*i+1))

def live : Nat → Nat → Nat → Nat
 | 0,_,_ => 1
 | k+1,x,s => if x%2=0 then
    (if 17 < s then live k (T x) (s-17) else 0)
    else live k (T x) (s+10)

def F : Nat → Nat → Nat
 | 0,_ => 1
 | k+1,s => F k (s+10) + (if 17 < s then F k (s-17) else 0)

theorem meaning (k x s : Nat) :
    live k x s = 1 ↔ ∀ j, 1 ≤ j → j ≤ k → 17*j < s+27*count j x := by
  induction k generalizing x s with
  | zero => simp [live]; intro j;omega
  | succ k ih =>
    have step : (∀ j, 1 ≤ j → j ≤ k+1 → 17*j < s+27*count j x) ↔
        (17 < s+27*(x%2) ∧ ∀ j, 1 ≤ j → j ≤ k →
          17*(j+1) < s+27*(x%2+count j (T x))) := by
      constructor
      · intro h
        have h1 := h 1 (by decide) (by omega)
        simp only [count, Nat.add_zero] at h1
        exact ⟨h1, fun j _ b => h (j+1) (by omega) (by omega)⟩
      · rintro ⟨h1,h⟩ j a b
        cases j with
        | zero => omega
        | succ j =>
          rw [count]
          by_cases e : j=0
          · subst j; simpa [count] using h1
          · exact h j (by omega) (by omega)
    rw [step, live]
    by_cases h : x%2=0
    · rw [if_pos h]
      by_cases g : 17 < s
      · rw [if_pos g, ih]
        exact ⟨fun p => ⟨by omega, fun j a b => by have := p j a b; omega⟩,
          fun p j a b => by have := p.2 j a b; omega⟩
      · rw [if_neg g]
        omega
    · rw [if_neg h, ih]
      exact ⟨fun p => ⟨by omega, fun j a b => by have := p j a b; omega⟩,
        fun p j a b => by have := p.2 j a b; omega⟩

theorem zeros (k : Nat) : row k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [row,ih]

theorem shift (x d i : Nat) :
    T (x+d*(2*i)) = T x + (if x%2=0 then d else 3*d)*i := by
  have h : d*(2*i) = 2*(d*i) := by ac_rfl
  rw [h]
  unfold T
  rw [show (x+2*(d*i))%2=x%2 by omega]
  by_cases e : x%2=0
  · rw [if_pos e, if_pos e, if_pos e]; omega
  · rw [if_neg e, if_neg e, if_neg e, Nat.mul_assoc 3 d]; omega

theorem exactRow (k x d s : Nat) (odd : d%2=1) :
    row k (fun i => live k (x+d*i) s) = F k s := by
  induction k generalizing x d s with
  | zero => rfl
  | succ k ih =>
    have half (y : Nat) : row k (fun i => live (k+1) (y+d*(2*i)) s) =
        if y%2=0 then (if 17<s then F k (s-17) else 0) else F k (s+10) := by
      have par (i : Nat) : (y+d*(2*i))%2 = y%2 := by rw [Nat.mul_left_comm d 2]; omega
      simp only [live,par,shift]
      by_cases e : y%2=0
      · simp only [if_pos e]
        by_cases g : 17<s
        · simp only [if_pos g]; exact ih _ _ _ odd
        · simp only [if_neg g]; exact zeros k
      · simp only [if_neg e]; exact ih _ _ _ (by omega)
    have idx (i : Nat) : x+d*(2*i+1) = x+d+d*(2*i) := by
      rw [Nat.mul_add,Nat.mul_one]; omega
    rw [row, F]
    simp only [idx,half]
    by_cases e : x%2=0
    · rw [if_pos e,if_neg (by omega : ¬ (x+d)%2=0),Nat.add_comm]
    · rw [if_neg e,if_pos (by omega : (x+d)%2=0)]

theorem lifted (h k x d s : Nat) (odd : d%2=1) (ok : live h x s = 1) :
    row k (fun i => live (h+k) (x+2^h*(d*i)) s) =
      F k (s+27*count h x-17*h) := by
  induction h generalizing x d s with
  | zero => simpa [count] using exactRow k x d s odd
  | succ h ih =>
    have par (i : Nat) : (x+2^(h+1)*(d*i))%2=x%2 := by
      rw [Nat.pow_succ, Nat.mul_right_comm (2^h) 2];omega
    have tr (i : Nat) : T (x+2^(h+1)*(d*i)) =
        T x + 2^h*((if x%2=0 then d else 3*d)*i) := by
      rw [show 2^(h+1)*(d*i) = d*(2*(2^h*i)) by rw [Nat.pow_succ]; ac_rfl,
        shift, Nat.mul_left_comm _ (2^h)]
    rw [live] at ok
    rw [Nat.succ_add, count]
    simp only [live,par,tr]
    by_cases e : x%2=0
    · rw [if_pos e] at ok
      have g : 17<s := by
        by_cases b : 17<s
        · exact b
        · rw [if_neg b] at ok; omega
      rw [if_pos g] at ok
      simp only [if_pos e,if_pos g]
      rw [ih _ _ _ odd ok]
      congr 1
      omega
    · rw [if_neg e] at ok
      simp only [if_neg e]
      rw [ih _ (3*d) _ (by omega) ok]
      congr 1
      omega

theorem ternary (k x b : Nat) (ok : live 10 x 0 = 1) :
    row k (fun i => live (10+k) (x+1024*(b+27*i)) 0) =
      F k (27*count 10 x-170) := by
  have lp : live 10 (x+2^10*b) 0 = 1 := by
    apply (meaning _ _ _).2
    intro j a h
    have t := (meaning _ _ _).1 ok j a h
    rw [show 2^10*b = 2^j*(2^(10-j)*b) by
           rw [← Nat.mul_assoc, ← Nat.pow_add, show j+(10-j)=10 by omega], cylinder]
    exact t
  have g := lifted 10 k (x+2^10*b) 27 0 (by decide) lp
  rw [cylinder,Nat.zero_add] at g
  simp only [Nat.mul_add 1024 b, ← Nat.add_assoc]
  exact g
end EC
#print axioms EC.meaning
#print axioms EC.ternary

namespace EC
theorem weight (a b k s : Nat) (hab : b ≤ a) :
    F k s * (a^17*b^10)^k * b^s ≤ (a^27+b^27)^k * a^s := by
  induction k generalizing s with
  | zero =>
    simp only [F, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    exact Nat.pow_le_pow_left hab _
  | succ k ih =>
    let D := a^17*b^10
    let A := a^27+b^27
    have up : F k (s+10)*D^(k+1)*b^s ≤ A^k*a^27*a^s := by
      have u := Nat.mul_le_mul_right (a^17) (ih (s+10))
      rw [Nat.pow_add b, Nat.pow_add a s] at u
      rw [Nat.pow_succ D, show a^27=a^10*a^17 from Nat.pow_add a 10 17]
      unfold D A
      apply Nat.le_trans (Nat.le_of_eq _) (Nat.le_trans u (Nat.le_of_eq _)) <;> ac_rfl
    have down : (if 17<s then F k (s-17) else 0)*D^(k+1)*b^s ≤ A^k*b^27*a^s := by
      split
      next h =>
        have v := Nat.mul_le_mul_right (a^17*b^27) (ih (s-17))
        rw [Nat.pow_succ D, show b^s=b^(s-17)*b^17 by rw [← Nat.pow_add]; congr 1; omega,
          show a^s=a^(s-17)*a^17 by rw [← Nat.pow_add]; congr 1; omega]
        rw [show b^27=b^10*b^17 from Nat.pow_add b 10 17] at v
        unfold D A
        rw [show b^27=b^10*b^17 from Nat.pow_add b 10 17]
        apply Nat.le_trans (Nat.le_of_eq _) (Nat.le_trans v (Nat.le_of_eq _)) <;> ac_rfl
      next => simp
    rw [F, Nat.add_mul, Nat.add_mul, Nat.pow_succ (a^27+b^27), Nat.mul_add ((a^27+b^27)^k),
        Nat.add_mul]
    exact Nat.add_le_add up down

theorem rate : 1000*(51^27+50^27) < 967*(2*(51^17*50^10)) := by decide
end EC
#print axioms EC.weight
#print axioms EC.rate

namespace EC
-- Each additional 21 input bits saves at least one bit in this upper bound.
theorem blocks (k x d : Nat) (odd : d%2=1) :
    row (21*k) (fun i => live (21*k) (x+d*i) 0) ≤ 2^(20*k) := by
  rw [exactRow _ _ _ _ odd]
  have h := weight 51 50 (21*k) 0 (by decide)
  simp only [Nat.pow_zero,Nat.mul_one] at h
  have one : (51^27+50^27)^21 ≤ 2^20*(51^17*50^10)^21 := by decide +kernel
  have up := Nat.pow_le_pow_left one k
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at up
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h up)
    (Nat.pow_pos (by decide : 0 < 51^17*50^10))
end EC
#print axioms EC.blocks

namespace EC
open Leaf
def total : Nat → (Nat → Nat) → Nat
 | 0,_ => 0
 | n+1,f => total n f + f n

theorem pair (n : Nat) (f : Nat → Nat) :
    total (2*n) f = total n (fun i => f (2*i)) + total n (fun i => f (2*i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, total, total, ih,
      total, total]
    omega

theorem asTotal (k : Nat) (f : Nat → Nat) : row k f = total (2^k) f := by
  induction k generalizing f with
  | zero => simp [row,total]
  | succ k ih => rw [row, Nat.pow_succ,Nat.mul_comm _ 2,pair,ih,ih]

theorem indicator (k x s : Nat) : live k x s = 0 ∨ live k x s = 1 := by
  induction k generalizing x s with
  | zero => exact Or.inr rfl
  | succ k ih =>
    rw [live]
    split
    · split
      · exact ih _ _
      · exact Or.inl rfl
    · exact ih _ _

theorem uniform (k x d : Nat) (odd : d%2=1) :
    total (2^k) (fun i => live k (x+d*i) 0) = F k 0 := by
  rw [← asTotal,exactRow _ _ _ _ odd]
end EC
#print axioms EC.indicator
#print axioms EC.uniform
