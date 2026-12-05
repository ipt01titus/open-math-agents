import Std

/-! Ordinary Collatz time. Each odd operation is one tripling and each even
    operation is one halving. The transfer lemma allows arbitrary source times. -/
namespace CollatzGuardedSwitch

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def step (x : Int) : Int := if x % 2 = 0 then x / 2 else 3*x+1

def F : Nat → Int → Int
  | 0, x => x
  | t+1, x => F t (step x)

def P : Nat → Int → Nat
  | 0, _ => 0
  | t+1, x => if x%2=0 then P t (step x) else P t (step x)+1

def E : Nat → Int → Nat
  | 0, _ => 0
  | t+1, x => if x%2=0 then E t (step x)+1 else E t (step x)

theorem time_add (i j : Nat) (x : Int) : F (i+j) x = F j (F i x) := by
  induction i generalizing x with
  | zero => simp [F]
  | succ i ih => simpa [Nat.succ_add,F] using ih (step x)

theorem odds_add (i j : Nat) (x : Int) : P (i+j) x = P i x + P j (F i x) := by
  induction i generalizing x with
  | zero => simp [F,P]
  | succ i ih =>
    by_cases h : x%2=0 <;> simp [Nat.succ_add,P,F,h,ih] <;> omega

theorem halving_count (t : Nat) (x : Int) : P t x + E t x = t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have h := ih (step x)
    by_cases he : x%2=0 <;> simp [P,E,he] <;> omega

theorem pos_step (x : Int) (h : 0 < x) : 0 < step x := by unfold step; split <;> omega

theorem nonpos_iter (x : Int) (h : x ≤ 0) (t : Nat) : F t x ≤ 0 := by
  induction t generalizing x with
  | zero => exact h
  | succ t ih => exact ih _ (by unfold step; split <;> omega)

/-- An even multiple of the word denominator preserves every parity.
    The extra factor two also handles words ending in an unhalved odd step. -/
theorem shift (t : Nat) (x k : Int) :
    F t (x+2*((2:Int)^(E t x))*k) = F t x+2*((3:Int)^(P t x))*k ∧
    P t (x+2*((2:Int)^(E t x))*k) = P t x := by
  induction t generalizing x k with
  | zero => simp [F,P,E]
  | succ t ih =>
    by_cases h : x%2=0
    · let d := (2:Int)^(E t (step x))
      have hc : E (t+1) x = E t (step x)+1 := by simp [E,h]
      have hp : P (t+1) x = P t (step x) := by simp [P,h]
      rw [hc,Int.pow_succ,hp]
      change F (t+1) (x+2*(d*2)*k) = F t (step x)+2*3^(P t (step x))*k ∧ P (t+1) (x+2*(d*2)*k) = P t (step x)
      have par : (x+2*(d*2)*k)%2=0 := by
        have hh : 2*(d*2)*k=2*((d*2)*k) := by grind
        omega
      have st : step (x+2*(d*2)*k) = step x+2*d*k := by
        simp [step,par,h]
        have hh : 2*(d*2)*k=2*(2*d*k) := by grind
        omega
      simpa only [F,P,par,if_pos,st] using ih (step x) k
    · let d := (2:Int)^(E t (step x))
      have hc : E (t+1) x = E t (step x) := by simp [E,h]
      have hp : P (t+1) x = P t (step x)+1 := by simp [P,h]
      rw [hc,hp,Int.pow_succ]
      change F (t+1) (x+2*d*k) = F t (step x)+2*(3^(P t (step x))*3)*k ∧ P (t+1) (x+2*d*k) = P t (step x)+1
      have par : (x+2*d*k)%2≠0 := by
        have hh : 2*d*k=2*(d*k) := by grind
        omega
      have st : step (x+2*d*k) = step x+2*d*(3*k) := by simp [step,par,h]; grind
      have hI := ih (step x) (3*k)
      change F t (step x+2*d*(3*k)) = _ ∧ P t (step x+2*d*(3*k)) = _ at hI
      simp only [F,P,par,st]
      grind

theorem slope_bound (t : Nat) (x : Int) :
    (3:Int)^(P t x)*x ≤ (2:Int)^(E t x)*F t x := by
  induction t generalizing x with
  | zero => simp [F,P,E]
  | succ t ih =>
    have a := ih (step x)
    by_cases he : x%2=0
    · simp [P,E,F,he,Int.pow_succ]
      have h : x = 2*step x := by simp [step,he]; omega
      calc
        _ = 2*((3:Int)^(P t (step x))*step x) := by
          calc
            _ = (3:Int)^(P t (step x))*(2*step x) := congrArg _ h
            _ = _ := by grind only
        _ ≤ 2*((2:Int)^(E t (step x))*F t (step x)) :=
          Int.mul_le_mul_of_nonneg_left a (by decide)
        _ = _ := by grind only
    · simp [P,E,F,he,Int.pow_succ]
      have h : 3*x ≤ step x := by simp [step,he]; omega
      calc
        _ = (3:Int)^(P t (step x))*(3*x) := Int.mul_assoc _ _ _
        _ ≤ (3:Int)^(P t (step x))*step x := Int.mul_le_mul_of_nonneg_left h (Int.pow_nonneg (by decide))
        _ ≤ _ := a

/-- Check each start only until its first decrease. -/
def escapes (forbid floor : Int) : Nat → Int → Bool
  | 0, x => decide (x < floor)
  | fuel+1, x => if x < floor then true else decide (x ≠ forbid) && escapes forbid floor fuel (step x)

theorem escape_sound (y a : Int) (lower : ∀ z, 0 < z → z < a → ∀ t, F t z ≠ y)
    (fuel : Nat) (x : Int) (hx : 0 < x) (good : escapes y a fuel x = true) :
    ∀ t, F t x ≠ y := by
  induction fuel generalizing x with
  | zero =>
    simp [escapes] at good
    exact lower x hx good
  | succ f ih =>
    by_cases lt : x < a
    · exact lower x hx lt
    · simp [escapes,lt] at good
      intro t
      cases t with
      | zero => exact good.1
      | succ t => exact ih _ (pos_step _ hx) good.2 t

/-- A binary tree keeps kernel reduction and the proof of coverage shallow. -/
def checkBlock (bad : Int) (fuel : Nat) : Nat → Nat → Bool
  | 0, a => escapes bad (a:Int) fuel (a:Int)
  | d+1, a => checkBlock bad fuel d a && checkBlock bad fuel d (a+2^d)

theorem checked (bad : Int) (fuel d a n : Nat)
    (valid : checkBlock bad fuel d a = true) (lo : a ≤ n) (hi : n < a+2^d) :
    escapes bad (n:Int) fuel (n:Int) = true := by
  induction d generalizing a with
  | zero =>
    have : n=a := by simp at hi; omega
    simpa [this,checkBlock] using valid
  | succ d ih =>
    simp only [checkBlock,Bool.and_eq_true] at valid
    simp only [Nat.pow_succ] at hi
    by_cases left : n < a+2^d
    · exact ih _ valid.1 lo left
    · exact ih _ valid.2 (by omega) (by omega)


end CollatzGuardedSwitch
