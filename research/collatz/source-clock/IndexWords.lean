import UniversalMeeting

namespace IndexWords
open NinthStep UniversalMeeting

/-- One shortcut step, with its mandatory halving included for odd input. -/
def S (x : Nat) := if x%2=0 then x/2 else (3*x+1)/2
def walk : Nat → Nat → Nat
  | 0,x => x
  | m+1,x => walk m (S x)
def odds : Nat → Nat → Nat
  | 0,_ => 0
  | m+1,x => odds m (S x)+x%2

theorem twice (x : Nat) : 2*S x = if x%2=0 then x else 3*x+1 := by
  unfold S; split <;> omega

theorem ordinary (m x : Nat) : F (m+odds m x) x=walk m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have step : F (1+x%2) x=S x := by
      by_cases p : x%2=0
      · simp [p,S,F,T]
      · have q : x%2=1 := by omega
        simp [q,S,F,T,show (3*x+1)%2=0 by omega]
    rw [odds,show m+1+(odds m (S x)+x%2)=(1+x%2)+(m+odds m (S x)) by omega,
      compose,step,ih,walk]

theorem preserves (m x : Nat) (u : x%3≠0) : walk m x%3≠0 := by
  induction m generalizing x with
  | zero => exact u
  | succ m ih =>
    apply ih
    intro h
    have z : (2*S x)%3=0 := by rw [Nat.mul_mod,h]
    rw [twice] at z
    split at z
    · exact u z
    · omega

/-- Bound valid for every individual word, including its additive error. -/
theorem affine_bound (m x : Nat) :
    2^m*walk m x < 3^(odds m x)*(x+2^m) := by
  induction m generalizing x with
  | zero => simp [walk,odds]
  | succ m ih =>
    let y := S x
    let w := 3^(odds m y)
    have h := Nat.mul_lt_mul_of_pos_left (ih y) (by decide : 0<2)
    have h' : 2^(m+1)*walk m y < w*(2*y+2^(m+1)) := by
      dsimp [w]; rw [Nat.pow_succ]; grind only
    change 2^(m+1)*walk m y < 3^(odds m y+x%2)*(x+2^(m+1))
    have t := twice x
    change 2*y=_ at t
    by_cases p : x%2=0
    · simpa [p,t,w] using h'
    · have q : x%2=1 := by omega
      rw [if_neg p] at t; rw [t] at h'
      rw [q,Nat.pow_succ]
      change _ < w*3*(x+2^(m+1))
      have pos : 0<2^(m+1) := Nat.pow_pos (by decide)
      have cap : 3*x+1+2^(m+1)≤3*(x+2^(m+1)) := by omega
      exact Nat.lt_of_lt_of_le h' (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left w cap)

def P := period 115

theorem canonical (y : Nat) (u : y%3≠0) :
    ∃ e l, e<P ∧ anchor l=2^e*y := by
  obtain ⟨e,cap,eq⟩ := powers_cover 115 y 25463 u (by decide)
  have rem : (2^e*y)%(3^116)=25463 := eq
  refine ⟨e,(2^e*y)/(3^116),cap,?_⟩
  unfold anchor; rw [Nat.add_comm,←rem,Nat.div_add_mod]

def meeting (B k : Nat) : Prop :=
  ∃ l t s, l<k ∧ t≤B ∧ s≤B ∧ F t (family k)=F s (family l)

theorem anchor_unit (k : Nat) : anchor k%3≠0 := by
  unfold anchor; rw [Nat.add_mod,Nat.mul_mod]; simp

/-- The smaller arm runs from its anchor to the meeting by halvings alone. -/
def halvingMeeting (B k : Nat) : Prop :=
  ∃ l m e, l<k ∧ 138+(m+odds m (anchor k))≤B ∧ 138+e≤B ∧
    anchor l=2^e*walk m (anchor k)

theorem halving_implies {B k : Nat} (h : halvingMeeting B k) : meeting B k := by
  obtain ⟨l,m,e,lk,tc,sc,eq⟩ := h
  refine ⟨l,_,_,lk,tc,sc,?_⟩
  rw [compose,affine,ordinary,compose,affine,eq,halves]

theorem meet_of_shrink (m k B : Nat) (tcap : 138+m+odds m (anchor k)≤B)
    (scap : 138+P≤B) (shrink : ∀ e, e<P → 2^e*walk m (anchor k)<anchor k) : halvingMeeting B k := by
  obtain ⟨e,l,ce,h⟩ := canonical _ (preserves m _ (anchor_unit k))
  have sm := shrink e ce
  rw [←h] at sm
  have lk : l<k := by
    by_cases yes : l<k
    · exact yes
    have d := Nat.mul_le_mul_left (3^116) (show k≤l by omega)
    unfold anchor at sm; omega
  exact ⟨l,m,e,lk,by omega,by omega,h⟩

/-- Space for up to e further powers of two after a typical prefix. -/
theorem room (j k e : Nat) (large : 2^(79*j)≤k)
    (few : odds (80*j) (anchor k)≤48*j) (space : e+1≤2*j) :
    2^e*walk (80*j) (anchor k)<anchor k := by
  let x := anchor k
  let y := walk (80*j) x
  let m := 80*j
  have xx : 2^(79*j)≤x := by
    exact Nat.le_trans large (Nat.le_trans
      (Nat.le_mul_of_pos_left k (Nat.pow_pos (by decide : 0<3))) (Nat.le_add_left _ _))
  have dy : 2^m≤2^j*x := calc
    _ = 2^j*2^(79*j) := by rw [←Nat.pow_add]; congr 1; dsimp [m]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ xx
  have xle : x≤2^j*x := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide))
  have sum : x+2^m≤2^(j+1)*x := by rw [Nat.pow_succ]; grind only
  have r : 3^(odds m x)≤2^(77*j) := calc
    _ ≤ 3^(48*j) := Nat.pow_le_pow_right (by decide) few
    _ ≤ 2^(77*j) := by rw [Nat.pow_mul,Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide +kernel) j
  have af : 2^m*y < 3^(odds m x)*(x+2^m) := affine_bound _ _
  have a := Nat.lt_of_lt_of_le af (Nat.mul_le_mul r sum)
  have mult := Nat.mul_lt_mul_of_pos_left a (Nat.pow_pos (by decide : 0<2) : 0<2^e)
  have upper : 2^e*(2^(77*j)*(2^(j+1)*x))≤2^m*x := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add]
    exact Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega))
  have rhs := Nat.lt_of_lt_of_le mult upper
  apply Nat.lt_of_mul_lt_mul_left (a:=2^m)
  exact (show 2^m*(2^e*y)=2^e*(2^m*y) by ac_rfl) ▸ rhs

/-- Test one index in a window. All clocks here are ordinary Collatz steps. -/
theorem tested (j k : Nat) (hperiod : P≤2*j) (large : 2^(79*j)≤k)
    (few : odds (80*j) (anchor k)≤48*j) : halvingMeeting (138+128*j) k := by
  apply meet_of_shrink (80*j) k _ (by omega) (by omega)
  intro e ce
  exact room j k e large few (by omega)

#print axioms tested
end IndexWords
