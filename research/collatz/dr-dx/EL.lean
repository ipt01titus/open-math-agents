import EKMix
namespace EL
open Leaf EC ED EK
def Gain (n x s p : Nat) := (40+p)*G s x ≤ 40*R s n

theorem down (n x s p : Nat) (big : 1000≤n) (e : x%2=0)
    (hi : 17<s) (b : Gain n x s p) : Gain n (T x) (s-17) (min 4 (p+1)) := by
  unfold Gain G R at *
  have eq : 2*T x=x := by unfold T;rw [if_pos e];omega
  by_cases a : x<n
  · have u := Nat.pow_le_pow_left (by omega : T x+1≤n+1) 10
    have z := Nat.pow_le_pow_left (by decide : 2≤3) (s-18)
    rw [show s-17=s-18+1 by omega,Nat.pow_succ,Nat.pow_succ 3]
    rw [← Nat.mul_assoc,← Nat.mul_assoc 40]
    exact Nat.mul_le_mul (Nat.le_trans
      (Nat.mul_le_mul_right _ (by omega : 40+min 4 (p+1) ≤ 44)) (by omega)) u
  have v := Nat.pow_le_pow_left (by omega : 2000*(T x+1) ≤ 1001*(x+1)) 10
  rw [Nat.mul_pow,Nat.mul_pow] at v
  have h : (40+min 4 (p+1))*(3^17*1001^10) ≤ (40+p)*(2^17*2000^10) := by
    have g : 41*(3^17*1001^10) ≤ 40*(2^17*2000^10) := by decide
    have k := Nat.mul_le_mul_right (3^17*1001^10)
      (by omega : 40+min 4 (p+1)≤40+p+1)
    rw [Nat.add_mul (40+p),Nat.add_mul 40] at k
    rw [Nat.add_mul 40 p]
    have u := Nat.mul_le_mul_left p (show 3^17*1001^10 ≤ 2^17*2000^10 by decide)
    omega
  rw [show s=s-17+17 by omega,Nat.pow_add,Nat.pow_add 3] at b
  let w := 40+min 4 (p+1)
  apply Nat.le_of_mul_le_mul_left _ (show 0<3^17*2000^10 by decide)
  calc
    _ = (w*2^(s-17)*3^17)*(2000^10*(T x+1)^10) := by unfold w;ac_rfl
    _ ≤ (w*2^(s-17)*3^17)*(1001^10*(x+1)^10) := Nat.mul_le_mul_left _ v
    _ = (w*(3^17*1001^10))*(2^(s-17)*(x+1)^10) := by ac_rfl
    _ ≤ ((40+p)*(2^17*2000^10))*(2^(s-17)*(x+1)^10) := Nat.mul_le_mul_right _ h
    _ = 2000^10*((40+p)*(2^(s-17)*2^17*(x+1)^10)) := by ac_rfl
    _ ≤ 2000^10*(40*(3^(s-17)*3^17*(n+1)^10)) := Nat.mul_le_mul_left _ b
    _ = _ := by ac_rfl

theorem control (n i x s p : Nat) (big : 1000≤n) (b : Gain n x s p)
    (h : live i x s=1) :
    ∃ t, t+17*i=s+27*count i x ∧ Gain n (go i x) t (min 4 (p+(i-count i x))) := by
  induction i generalizing x s p with
  | zero =>
    simp only [count,go,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
    exact ⟨s,rfl,Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 40+min 4 p≤40+p)) b⟩
  | succ i ih =>
    rw [go,count]
    have bd := (EE.bounds i (T x)).2.2.1
    by_cases e : x%2=0
    · rw [live,if_pos e] at h
      by_cases good : 17<s
      · rw [if_pos good] at h
        obtain ⟨t,eq,g⟩ := ih _ _ _ (down n x s p big e good b) h
        refine ⟨t,by omega,?_⟩
        rw [show min 4 (p+(i+1-(x%2+count i (T x))))=min 4 (min 4 (p+1)+(i-count i (T x))) by omega]
        exact g
      · rw [if_neg good] at h
        contradiction
    · rw [live,if_neg e] at h
      have a : 2*(T x+1)=3*(x+1) := by unfold T;rw [if_neg e];omega
      have z : Gain n (T x) (s+10) p := by
        unfold Gain G R at b ⊢
        rw [Nat.pow_add,Nat.mul_assoc (2^s),← Nat.mul_pow,a,Nat.mul_pow,Nat.pow_add 3]
        exact Nat.le_trans (Nat.le_of_eq (show _=3^10*((40+p)*(2^s*(x+1)^10)) by ac_rfl))
          (Nat.le_trans (Nat.mul_le_mul_left _ b) (Nat.le_of_eq (by ac_rfl)))
      obtain ⟨t,eq,g⟩ := ih _ _ _ z h
      refine ⟨t,by omega,?_⟩
      rw [show i+1-(x%2+count i (T x))=i-count i (T x) by omega]
      exact g
end EL
#print axioms EL.control

namespace EL
open Leaf EC ED EK
theorem gap (d k e b : Nat) (len : k=d+e) (num : e=1 ∨ e=2)
    (score : b+17*e=10*d) :
    40*(2^k)^10*3^b < (40+2*e)*(3^d)^10*2^b := by
  have g : 40*2^(27*e) < (40+2*e)*3^(17*e) := by
    rcases num with h|h <;> subst e <;> decide
  rw [← Nat.pow_mul,← Nat.pow_mul,show k*10=b+27*e by omega,
    show d*10=b+17*e by omega,Nat.pow_add,Nat.pow_add 3]
  calc
    _ = (40*2^(27*e))*(2^b*3^b) := by ac_rfl
    _ < ((40+2*e)*3^(17*e))*(2^b*3^b) :=
      Nat.mul_lt_mul_of_pos_right g (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    _ = _ := by ac_rfl

theorem credit (n i m k e : Nat) (big : 1000≤n) (alive : live i n 0=1)
    (num : e=1 ∨ e=2) (many : count i n+2*e≤i)
    (len : k=count k m+e) (low : 27*count i n+17*k ≤ 17*i+27*count k m)
    (unit : m%3≠0) (path : live k m 0=1) (goal : go k m=go i n) : EJ.Match n m i k := by
  obtain ⟨s,a,f⟩ := control n i n 0 0 big (by simp [Gain,G,R]) alive
  let b := 10*count k m-17*e
  have sc : b+17*e=10*count k m := by unfold b;omega
  have v : (40+2*e)*G b (go i n) ≤ 40*R b n := by
    have q := Nat.le_trans (Nat.mul_le_mul_right (G s (go i n))
      (show 40+2*e≤40+min 4 (0+(i-count i n)) by omega)) f
    have t := Nat.le_trans (Nat.mul_le_mul_right ((40+2*e)*G s (go i n))
      (Nat.pow_le_pow_left (by decide : 2≤3) (b-s))) (Nat.mul_le_mul_left _ q)
    unfold G R at *
    rw [show b=s+(b-s) by omega,Nat.pow_add,Nat.pow_add 3]
    exact Nat.le_trans (Nat.le_of_eq (show _=2^(b-s)*((40+2*e)*(2^s*(go i n+1)^10)) by ac_rfl))
      (Nat.le_trans t (Nat.le_of_eq (by ac_rfl)))
  have l := Nat.pow_le_pow_left (lower k m) 10
  rw [goal,Nat.mul_pow,Nat.mul_pow] at l
  unfold G R at v
  have p := Nat.mul_lt_mul_of_pos_right (gap _ _ _ _ len num sc)
    (Nat.pow_pos (n:=10) (show 0<n+1 by omega))
  refine ⟨?_,unit,path,by omega,goal⟩
  apply Nat.lt_of_not_ge
  intro h
  have j := Nat.pow_le_pow_left (Nat.succ_le_succ h) 10
  apply Nat.not_le_of_lt p
  calc
    _ = ((40+2*e)*2^b)*((3^(count k m))^10*(n+1)^10) := by ac_rfl
    _ ≤ ((40+2*e)*2^b)*((3^(count k m))^10*(m+1)^10) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ j)
    _ ≤ ((40+2*e)*2^b)*((2^k)^10*(go i n+1)^10) := Nat.mul_le_mul_left _ l
    _ = (2^k)^10*((40+2*e)*(2^b*(go i n+1)^10)) := by ac_rfl
    _ ≤ (2^k)^10*(40*(3^b*(n+1)^10)) := Nat.mul_le_mul_left _ v
    _ = _ := by ac_rfl
end EL
#print axioms EL.credit
