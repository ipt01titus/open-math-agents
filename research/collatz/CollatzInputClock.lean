import CollatzResidualWord
import CollatzSwitchCore

namespace CollatzGuardedSwitch.InputClock
open CollatzResidualWord
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Convert a certified shortcut word to ordinary Collatz time. -/
theorem ordinary_word (w : Word) (x y : Int) (h : goes w x y) :
    F (w.length+w.count true) x=y := by
  induction w generalizing x y with
  | nil => exact h
  | cons b w ih =>
    obtain ⟨par,tail⟩ := h
    have later := ih _ _ tail
    cases b with
    | false =>
      change x%2=0 at par
      have left : F 1 x=T x := by simp [F,step,T,par]
      have len : (false::w).length+(false::w).count true=1+(w.length+w.count true) := by simp; omega
      rw [len,time_add,left]; exact later
    | true =>
      change x%2=1 at par
      have odd : x%2≠0 := by omega
      have ev : (3*x+1)%2=0 := by omega
      have left : F 2 x=T x := by simp [F,step,T,odd,ev]
      have len : (true::w).length+(true::w).count true=2+(w.length+w.count true) := by simp; omega
      rw [len,time_add,left]; exact later

/-- Maximum additive term at a given shortcut length and odd count.
    The arrangement of all even moves followed by all odd moves attains it. -/
theorem offset_by_weight (w : Word) :
    (2:Int)^(w.count true)*D w ≤ B w*(A w-2^(w.count true)) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have vb : (2:Int)^(w.count true)≤B w := by
      rw [B_length]
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (List.count_le_length (a := true) (l := w)))
    have ap := (standard_bounds w).1
    have m := Int.mul_le_mul_of_nonneg_right vb (Int.le_trans (by decide : (0:Int)≤1) ap)
    cases b <;> simp only [List.count_cons,beq_self_eq_true,beq_iff_eq,
      Bool.false_eq_true,ite_true,ite_false,Nat.add_zero,Int.pow_succ,A,B,D,Bool.false_eq_true] <;> grind

/-- A residue calculation, including the exact endpoint and the ordinary clock. -/
theorem input_endpoint (k : Nat) (r q : Int) :
    let w := word k r
    F (k+w.count true) (r+(2:Int)^k*q)=orbit k r+A w*q := by
  let w := word k r
  have len : w.length=k := word_length _ _
  have den : B w=(2:Int)^k := by rw [B_length,len]
  have base := (endpoint w r (orbit k r)).mp (follows k r)
  have path : goes w (r+(2:Int)^k*q) (orbit k r+A w*q) := by
    apply (endpoint ..).2
    rw [den] at base ⊢
    grind only
  simpa only [len] using ordinary_word _ _ _ path

/-- Exact cutoff for all lifts of a prescribed low-bit residue. -/
theorem input_cutoff (k : Nat) (r q : Int) :
    let w := word k r
    let x := r+(2:Int)^k*q
    F (k+w.count true) x<x ↔ orbit k r-r < ((2:Int)^k-A w)*q := by
  dsimp only
  rw [input_endpoint]
  grind only

/-- A sufficient inequality on only the length k and the weight p.
    There is no assumption concerning future states or their heights. -/
theorem fixed_weight_descent (k : Nat) (r q : Int)
    (large : (2:Int)^k≤r+2^k*q)
    (test : (3:Int)^((word k r).count true)*((2:Int)^((word k r).count true)+1)
         < 2^((word k r).count true)*((2:Int)^k+1)) :
    F (k+(word k r).count true) (r+2^k*q) < r+2^k*q := by
  let w := word k r
  let x := r+(2:Int)^k*q
  let a := A w
  let v := (2:Int)^(w.count true)
  let d := B w
  have dl : d=(2:Int)^k := by dsimp [d]; rw [B_length,word_length]
  have va : v≤a := by
    dsimp [v,a]; rw [slope_power]; exact_mod_cast (Nat.pow_le_pow_left (by decide : 2≤3) (w.count true))
  have vp : 0<v := Int.pow_pos (by decide)
  have dp : 0<d := by rw [dl]; exact Int.pow_pos (by decide)
  have test' : a*(v+1)<v*(d+1) := by simpa only [a,v,dl,slope_power,w] using test
  have ad : a<d := by
    apply Int.lt_of_mul_lt_mul_left (show v*a<v*d by grind only) (Int.le_of_lt vp)
  have dx : d≤x := by simpa only [dl,x] using large
  let y := orbit k r+a*q
  have path := (endpoint w r (orbit k r)).mp (follows k r)
  have eq : d*y=a*x+D w := by dsimp [x,y]; change a*r+D w=d*orbit k r at path; rw [←dl]; grind only
  have off : v*D w≤d*(a-v) := offset_by_weight w
  have gap := Int.mul_lt_mul_of_pos_left test' dp
  have permit := Int.mul_le_mul_of_nonneg_right dx (Int.mul_nonneg (Int.le_of_lt vp) (Int.sub_nonneg_of_le (Int.le_of_lt ad)))
  have scaled := congrArg (v * ·) eq
  have mult : v*d*y<v*d*x := by
    clear_value a v d x y w
    clear large test path eq dx ad test' vp dp va dl
    grind only
  have yx := Int.lt_of_mul_lt_mul_left mult (Int.mul_nonneg (Int.le_of_lt vp) (Int.le_of_lt dp))
  rw [input_endpoint]
  exact yx

/-- A positive state can decrease at most by a factor two per ordinary step. -/
theorem backward_size (x : Int) (hp : 0<x) (h : Nat) :
    x≤(2:Int)^h*F h x := by
  induction h generalizing x with
  | zero => simp [F]
  | succ h ih =>
    have one : x≤2*step x := by unfold step; split <;> omega
    have tail := ih (step x) (pos_step x hp)
    rw [Int.pow_succ]
    change x≤(2:Int)^h*2*F h (step x)
    grind only

/-- Turn any certified first-arrival upper bound into an earlier descent. -/
theorem backshift_descent (n : Int) (hn : 0<n) (t h : Nat)
    (last : F (t+h) n=1) (small : (2:Int)^h<n) : F t n<n := by
  have pos : 0<F t n := by
    clear last small
    induction t generalizing n with
    | zero => exact hn
    | succ t ih => exact ih _ (pos_step n hn)
  have result := backward_size (F t n) pos h
  rw [←time_add,last,Int.mul_one] at result
  omega

/-- The same deadline applies to every nonnegative high-bit completion. -/
theorem progression_729 (q : Int) (hq : 0≤q) :
    let n := 2788008987+(2:Int)^447*q
    F 729 n=2710690535+(3:Int)^282*q ∧ F 729 n<n := by
  dsimp only
  have count : (word 447 2788008987).count true=282 := by decide +kernel
  have state : orbit 447 2788008987=2710690535 := by decide +kernel
  have atTime := input_endpoint 447 2788008987 q
  dsimp only at atTime
  rw [slope_power,count,state] at atTime
  have le : (3:Int)^282≤(2:Int)^447 := by decide +kernel
  have bound := Int.mul_le_mul_of_nonneg_right le hq
  change F 729 _=_ at atTime
  exact ⟨atTime,by rw [atTime]; omega⟩

/-- Test the low and high coefficients of every affine state before time t. -/
private def safePrefix (n v : Int) : Nat → Int → Int → Bool
  | 0, _, _ => true
  | t+1, x, b => decide (n≤x ∧ v≤b ∧ b%2=0) &&
      safePrefix n v t (step x) (if x%2=0 then b/2 else 3*b)

private theorem safePrefix_sound (n v : Int) (t : Nat) (x b q : Int) (hq : 0≤q)
    (ok : safePrefix n v t x b=true) (i : Nat) (hi : i<t) :
    n+v*q≤F i (x+b*q) := by
  induction t generalizing x b i with
  | zero => omega
  | succ t ih =>
    simp only [safePrefix,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨nx,vb,be⟩,rest⟩ := ok
    cases i with
    | zero =>
      have bound := Int.mul_le_mul_of_nonneg_right vb hq
      change n+v*q≤x+b*q
      omega
    | succ i =>
      have decomp : b=2*(b/2) := by omega
      have splitProd : b*q=2*((b/2)*q) := by
        calc
          b*q=(2*(b/2))*q := congrArg (·*q) decomp
          _=_ := by grind only
      have next : step (x+b*q)=step x+(if x%2=0 then b/2 else 3*b)*q := by
        by_cases even : x%2=0
        · have par : (x+b*q)%2=0 := by omega
          simp [step,even,par]; omega
        · have par : (x+b*q)%2≠0 := by omega
          simp [step,even,par]; grind only
      change n+v*q≤F i (step (x+b*q))
      rw [next]
      exact ih _ _ rest _ (by omega)

theorem progression_first_729 (q : Int) (hq : 0≤q) :
    let n := 2788008987+(2:Int)^447*q
    F 729 n<n ∧ ∀ i<729, n≤F i n := by
  refine ⟨(progression_729 q hq).2,?_⟩
  have ok : safePrefix 2788008987 ((2:Int)^447) 729 2788008987 ((2:Int)^447)=true :=
    by decide +kernel
  exact safePrefix_sound _ _ _ _ _ q hq ok

private theorem return_one (j : Nat) : F (3*j) 1=1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,time_add,ih]; decide

/-- An unrestricted meeting deadline for every n is equivalent to convergence.
    A meeting can occur after the smaller orbit has already passed through 1. -/
theorem universal_meeting_clock_iff :
    (∃ d : Nat → Nat, ∀ n : Nat, 1<n → ∃ m : Nat, 0<m ∧ m<n ∧
      ∃ i j : Nat, i≤d n ∧ F i n=F j m) ↔
    (∀ n : Nat, 0<n → ∃ t : Nat, F t n=1) := by
  constructor
  · rintro ⟨d,meet⟩ n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pos
      by_cases large : 1<n
      · obtain ⟨m,mp,mn,i,j,_,atMeet⟩ := meet n large
        obtain ⟨t,mt⟩ := ih m mn mp
        have inex : F (t+3*j) m=1 := by rw [time_add,mt,return_one]
        have splitTime : j+(t+3*j-j)=t+3*j := by omega
        refine ⟨i+(t+3*j-j), ?_⟩
        rw [time_add,atMeet,←time_add,splitTime,inex]
      · have : n=1 := by omega
        subst n; exact ⟨0,rfl⟩
  · intro reach
    classical
    let d (n : Nat) := if hp : 0<n then Classical.choose (reach n hp) else 0
    refine ⟨d, ?_⟩
    intro n large
    have pos : 0<n := by omega
    refine ⟨1,by decide,large,d n,0,Nat.le_refl _, ?_⟩
    simpa [d,pos,F] using Classical.choose_spec (reach n pos)

#print axioms universal_meeting_clock_iff
#print axioms progression_first_729
#print axioms backshift_descent
#print axioms fixed_weight_descent
#print axioms input_cutoff
end CollatzGuardedSwitch.InputClock
