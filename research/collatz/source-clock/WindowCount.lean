import IndexWords

namespace WindowCount
open UniversalMeeting IndexWords

/-- A finite sum over the half-open interval starting at zero. -/
def total : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => total n f+f n

theorem mono {f g : Nat→Nat} (n : Nat) (h : ∀ i, f i≤g i) : total n f≤total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (h n)

theorem same {f g : Nat→Nat} (n : Nat) (h : ∀ i, f i=g i) : total n f=total n g := by
  exact congrArg (total n) (funext h)

theorem scale (c n : Nat) (f : Nat→Nat) : total n (fun i=>c*f i)=c*total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Nat.mul_add]

theorem add (n : Nat) (f g : Nat→Nat) : total n (fun i=>f i+g i)=total n f+total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

theorem lanes (n : Nat) (f : Nat→Nat) :
    total (2*n) f= total n (fun i=>f (2*i))+total n (fun i=>f (2*i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.mul_succ,total,ih]; omega

private theorem step_lane (a b i : Nat) :
    S (a*(2*i)+b) = (if b%2=0 then a else 3*a)*i+S b := by
  have h : a*(2*i)+b=2*(a*i)+b := by ac_rfl
  rw [h]; unfold S
  have q : (2*(a*i)+b)%2=b%2 := Nat.mul_add_mod_self_left _ _ _
  rw [q]; split
  · omega
  · have q' : 3*(2*(a*i)+b)+1=2*((3*a)*i)+(3*b+1) := by grind only
    rw [q']; omega

/-- Exact identity on every odd-stride progression, including arbitrarily
translated intervals of the index. -/
theorem mass (m a b : Nat) (oa : a%2=1) :
    total (2^m) (fun i=>2^(odds m (a*i+b)))=3^m := by
  induction m generalizing a b with
  | zero => simp [total,odds]
  | succ m ih =>
    have lane (d : Nat) :
        total (2^m) (fun i=>2^(odds (m+1) (a*(2*i)+d)))=2^(d%2)*3^m := by
      let slope := if d%2=0 then a else 3*a
      have o : slope%2=1 := by dsimp [slope]; split <;> omega
      have eq (i : Nat) : 2^(odds (m+1) (a*(2*i)+d))=2^(d%2)*2^(odds m (slope*i+S d)) := by
        have mod' : (a*(2*i)+d)%2=d%2 := by
          rw [show a*(2*i)+d=2*(a*i)+d by ac_rfl,Nat.mul_add_mod_self_left]
        rw [odds,mod',step_lane,Nat.pow_add,Nat.mul_comm]
      rw [same _ eq,scale,ih _ _ o]
    rw [show 2^(m+1)=2*2^m by rw [Nat.pow_succ,Nat.mul_comm], lanes,lane]
    have second : (fun i=>2^(odds (m+1) (a*(2*i+1)+b))) =
        (fun i=>2^(odds (m+1) (a*(2*i)+(a+b)))) := by
      funext i; rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    rw [second,lane,Nat.pow_succ]
    by_cases p : b%2=0
    · have q : (a+b)%2=1 := by omega
      rw [q,p]; omega
    · have p' : b%2=1 := by omega
      have q : (a+b)%2=0 := by omega
      rw [p',q]; omega

def flag (p : Prop) [Decidable p] : Nat := if p then 1 else 0

theorem odd_exceptions (j K : Nat) :
    total (2^(80*j)) (fun i=>flag (48*j<odds (80*j) (anchor (K+i))))≤2^(79*j) := by
  let n := 2^(80*j)
  let p := fun i=>odds (80*j) (anchor (K+i))
  have h (i : Nat) : 2^(48*j)*flag (48*j<p i)≤2^(p i) := by
    unfold flag; split
    next z => simp; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt z)
    next => simp
  have sum := mono n h
  rw [scale] at sum
  have mass' : total n (fun i=>2^(p i))=3^(80*j) := by
    have form (i : Nat) : anchor (K+i)=3^116*i+anchor K := by
      unfold anchor; rw [Nat.mul_add]; omega
    simpa only [n,p,form] using mass (80*j) (3^116) (anchor K) (by decide +kernel)
  rw [mass'] at sum
  have estimate : 3^(80*j)≤2^(127*j) := by
    rw [Nat.pow_mul,Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide +kernel) j
  have res := Nat.le_trans sum estimate
  rw [show 127*j=48*j+79*j by omega,Nat.pow_add] at res
  exact Nat.le_of_mul_le_mul_left res (Nat.pow_pos (by decide))

theorem initial (n L : Nat) : total n (fun i=>flag (i<L))=min n L := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; unfold flag; split <;> omega

/-- Count the indices without a halving-only smaller-arm witness within the specified joint clock. -/
noncomputable def missing (B K n : Nat) : Nat := by
  classical
  exact total n (fun i=>flag (¬ halvingMeeting B (K+i)))

/-- Uniform over every starting position K, including K=0. -/
theorem window (j K : Nat) (large : P≤2*j) :
    missing (138+128*j) K (2^(80*j)) ≤ 2*2^(79*j) := by
  classical
  let L := 2^(79*j)
  let n := 2^(80*j)
  let B := 138+128*j
  let high := fun i=>flag (48*j<odds (80*j) (anchor (K+i)))
  have h (i : Nat) : flag (¬halvingMeeting B (K+i)) ≤ flag (i<L)+high i := by
    by_cases short : i<L
    · simp [flag,short]; split <;> omega
    · by_cases oddsHigh : 48*j<odds (80*j) (anchor (K+i))
      · simp [high,flag,oddsHigh,short]; split <;> omega
      · have good : halvingMeeting B (K+i) := tested j _ large (by dsimp [L] at short; omega) (by omega)
        simp [flag,good]
  have som := mono n h
  rw [add,initial] at som
  have cap : total n high≤L := odd_exceptions j K
  change total n (fun i=>flag (¬halvingMeeting B (K+i)))≤2*L
  omega

#print axioms mass
#print axioms window
end WindowCount
