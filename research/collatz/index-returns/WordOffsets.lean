import UniversalMeeting
namespace WordOffsets
open NinthStep UniversalMeeting

/-- Can c be made from p odd steps in w available positions relative to
the intervening halvings? The parity of c determines its lowest digit. -/
def valid : Nat → Nat → Nat → Bool
  | 0, p, c => decide (p=0 ∧ c=0)
  | w+1,p,c =>
    if c%2=0 then valid w p (c/2)
    else match p with
    | 0 => false
    | q+1 => decide (3^q≤c) && valid w q ((c-3^q)/2)

private theorem odd_pow (q : Nat) : 3^q%2=1 := by rw [Nat.pow_mod]; simp

theorem evenDigit (w p c : Nat) (ok : valid w p c=true) : valid (w+1) p (2*c)=true := by
  simpa [valid] using ok

theorem oddDigit (w p c : Nat) (ok : valid w p c=true) : valid (w+1) (p+1) (3^p+2*c)=true := by
  have od := odd_pow p
  simp [valid,od,ok]

theorem path (t n : Nat) : ∃ e p c, e+p=t ∧ valid (e+1) p c=true ∧
    2^e*F t n=3^p*n+c := by
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih =>
    cases t with
    | zero => exact ⟨0,0,0,rfl,rfl,by simp [F]⟩
    | succ k =>
      by_cases ev : n%2=0
      · obtain ⟨e,p,c,len,ok,eq⟩ := ih k (by omega) (T n)
        have h : 2*T n=n := by simp [T,ev]; omega
        refine ⟨e+1,p,2*c,by omega,evenDigit _ _ _ ok,?_⟩
        rw [show k+1=1+k by omega,compose]
        change 2^(e+1)*F k (T n)=3^p*n+2*c
        rw [Nat.pow_succ,show 2^e*2*F k (T n)=2*(2^e*F k (T n)) by ac_rfl,eq,←h]
        grind only
      · cases k with
        | zero => exact ⟨0,1,1,rfl,rfl,by simp [F,T,ev]⟩
        | succ k =>
          obtain ⟨e,p,c,len,ok,eq⟩ := ih k (by omega) (F 2 n)
          have h : 2*F 2 n=3*n+1 := by simp [F,T,ev,show (3*n+1)%2=0 by omega]; omega
          refine ⟨e+1,p+1,3^p+2*c,by omega,oddDigit _ _ _ ok,?_⟩
          rw [show k+1+1=2+k by omega,compose,Nat.pow_succ 2,
            show 2^e*2*F k (F 2 n)=2*(2^e*F k (F 2 n)) by ac_rfl,eq,Nat.pow_succ 3]
          have scaled := congrArg (fun z=>3^p*z) h
          grind only

def minC : Nat → Nat
  | 0 => 0
  | p+1 => 3^p+2*minC p

def maxC (w p : Nat) := 2^(w-p)*minC p

theorem bounds (w p c : Nat) (ok : valid w p c=true) :
    p≤w ∧ minC p≤c ∧ c≤maxC w p := by
  induction w generalizing p c with
  | zero =>
    simp [valid] at ok; obtain ⟨rfl,rfl⟩ := ok; decide
  | succ w ih =>
    by_cases ev : c%2=0
    · simp [valid,ev] at ok
      obtain ⟨pw,lo,hi⟩ := ih _ _ ok
      have ex : w+1-p=w-p+1 := by omega
      dsimp [maxC] at hi ⊢
      rw [ex,Nat.pow_succ,show 2^(w-p)*2*minC p=2*(2^(w-p)*minC p) by ac_rfl]; omega
    · cases p with
      | zero => simp [valid,ev] at ok
      | succ p =>
        simp only [valid,if_neg ev,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨pw,lo,hi⟩ := ih _ _ ok.2
        have od := odd_pow p
        have de : c=3^p+2*((c-3^p)/2) := by omega
        have one : 1≤2^(w-p) := Nat.pow_pos (by decide)
        have high := Nat.mul_le_mul_right (3^p) one
        simp only [minC,maxC,show w+1-(p+1)=w-p by omega,Nat.mul_add] at *
        rw [show 2^(w-p)*(2*minC p)=2*(2^(w-p)*minC p) by ac_rfl]
        omega

/-- Enumerate valid offsets in a single population-count class. -/
def every : Nat → Nat → (Nat → Bool) → Bool
  | 0,p,f => if p=0 then f 0 else true
  | w+1,p,f =>
    if w+1<p then true else
    every w p (fun c=>f (2*c)) &&
      match p with
      | 0 => true
      | q+1 => every w q (fun c=>f (3^q+2*c))

theorem every_sound (w p c : Nat) (f : Nat→Bool) (ok : valid w p c=true)
    (test : every w p f=true) : f c=true := by
  induction w generalizing p c f with
  | zero =>
    simp [valid] at ok; obtain ⟨rfl,rfl⟩ := ok
    simpa [every] using test
  | succ w ih =>
    have cap := (bounds _ _ _ ok).1
    simp only [every,if_neg (by omega : ¬w+1<p),Bool.and_eq_true] at test
    by_cases ev : c%2=0
    · simp [valid,ev] at ok
      have res := ih p (c/2) (fun d=>f (2*d)) ok test.1
      simpa [show 2*(c/2)=c by omega] using res
    · cases p with
      | zero => simp [valid,ev] at ok
      | succ p =>
        simp only [valid,if_neg ev,Bool.and_eq_true,decide_eq_true_eq] at ok
        have od := odd_pow p
        have res := ih p ((c-3^p)/2) (fun d=>f (3^p+2*d)) ok.2 test.2
        simpa [show 3^p+2*((c-3^p)/2)=c by omega] using res

end WordOffsets
