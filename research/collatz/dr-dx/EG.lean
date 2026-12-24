import EE
namespace EG
open Leaf ED EE

-- A scaled window, also allowing a ternary factor in the scale.
theorem scaled (n N A m j k h : Nat) (small : m<n)
    (left : A*n ≤ N) (right : N < A*(n+1)) (div : 3^h ∣ A*(n-1))
    (full : count j N=j) (meet : go k m=go j N) :
    h+j < count k m := by
  have ap : 0 < A := by
    apply Nat.lt_of_not_ge
    intro e
    have : A=0 := by omega
    simp [this] at right
  have sm : m<N := by
    have d := Nat.mul_le_mul_right n (show 1≤A by omega)
    rw [Nat.one_mul] at d
    omega
  have lt := noEarly N m j k sm full meet
  let l := k-j
  have step : l+j=k := by unfold l;omega
  rw [← step] at meet ⊢
  obtain ⟨step',counts⟩ := EE.add l j m
  rw [step'] at meet
  obtain ⟨lo,hi⟩ := window N (go l m) j full meet
  let M := 3^(j-count j (go l m))
  have p : 0<M := Nat.pow_pos (by decide)
  have mp : 0<M*A := Nat.mul_pos p ap
  have low := Nat.mul_le_mul_left M left
  have high := Nat.mul_lt_mul_of_pos_left right p
  rw [← Nat.mul_assoc] at low high
  rw [Nat.mul_succ] at high
  change M*N ≤ go l m at lo
  change go l m < M*N+M at hi
  have u : M*N+M ≤ M*A*n+M*A := by
    rw [← Nat.mul_succ,← Nat.mul_succ,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ right
  apply Nat.lt_of_not_ge
  intro b
  have dv : 3^(count l m) ∣ M*A*(n-1) := by
    rw [Nat.mul_assoc]
    apply Nat.dvd_trans _ (Nat.mul_dvd_mul_left M div)
    unfold M
    rw [← Nat.pow_add]
    apply Nat.pow_dvd_pow
    omega
  obtain ⟨t,eq⟩ := dv
  have id : M*A*n = 3^(count l m)*t+M*A := by
    rw [← eq, ← Nat.mul_succ, show (n-1).succ=n by omega]
  have le := compare m l (M*A) t (by omega) (by omega)
  obtain ⟨a,pa,ma,_⟩ := pull l m t (by omega)
  have f := Nat.mul_le_mul_right t le
  rw [Nat.mul_right_comm (2^l) (M*A),← eq,Nat.mul_comm (M*A)] at f
  have q := Nat.le_of_mul_le_mul_right f mp
  omega

theorem rise (r n : Nat) (full : count r n=r) :
    n ≤ go r n ∧ count (r+1) (2*n+1)=r+1 ∧ go (r+1) (2*n+1)=3*go r n+2 := by
  have pair (j x : Nat) (h : count j x=j) :
      x ≤ go j x ∧ count j (3*x+2)=j ∧ go j (3*x+2)=3*go j x+2 := by
    induction j generalizing x with
    | zero => simp [count,go]
    | succ j ih =>
      rw [count] at h
      have b := (bounds j (T x)).2.2.1
      have a : T (3*x+2)=3*T x+2 := by unfold T;split <;> split <;> omega
      obtain ⟨l,c,e⟩ := ih (T x) (by omega)
      have v : x ≤ T x := by unfold T;split <;> omega
      rw [go,count,go,a,c,e]
      omega
  have q : T (2*n+1)=3*n+2 := by unfold T;split <;> omega
  rw [count,go,q]
  obtain ⟨l,c,e⟩ := pair r n full
  omega

theorem height (r n : Nat) (len : 2 ≤ r) (full : count r n=r) :
    2*n ≤ go r n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le len
  obtain ⟨a,b⟩ := EE.add 2 j n
  have c := (bounds j (go 2 n)).2.2.1
  have d := (bounds 2 n).2.2.1
  have e := (rise j (go 2 n) (by omega)).1
  have t := (bounds 2 n).2.2.2 (by omega)
  simp only [show (2:Nat)^2=4 by decide, show (3:Nat)^2=9 by decide] at t
  omega

theorem splitTwo (v a : Nat) (eq : go 2 v=9*a+2) :
    (v=12*a+2 ∧ count 2 v=1) ∨ (v=36*a+8 ∧ count 2 v=0) := by
  simp only [go,count] at *
  unfold T at *
  by_cases e : v%2=0 <;> simp only [e,if_true,if_false] at eq ⊢ <;> split at eq <;> omega

theorem after01 (n m r k h a : Nat) (small : m<n) (div : 3^h ∣ n-1)
    (len : 2≤r) (full : count r n=r) (endpt : go r n=12*a+2)
    (meet : go k m=9*a+2) :
    h+r+2 ≤ count k m ∧ h+r+3 ≤ k := by
  have lower := height r n len full
  have kl : 2≤k := by
    cases k with
    | zero => rw [go] at meet;omega
    | succ k =>
      cases k with
      | zero => simp only [go,T] at meet;split at meet <;> omega
      | succ k => omega
  let l := k-2
  obtain ⟨step,counts⟩ := EE.add l 2 m
  rw [show l+2=k by unfold l;omega] at step counts
  rw [step] at meet
  have cap := (bounds l m).2.2.1
  rcases splitTwo _ _ meet with ⟨e,c⟩ | ⟨e,c⟩
  · have u := (obstruction n m r l h small div full (e.trans endpt.symm)).1
    omega
  · obtain ⟨_,f,g⟩ := rise r n full
    have d := Nat.mul_dvd_mul_left 2 div
    have u := scaled n (2*n+1) 2 m (r+1) l h small (by omega) (by omega)
      (Nat.dvd_trans (Nat.dvd_mul_left _ _) d) f (by omega)
    omega

theorem terminal (n m r k h a : Nat) (small : m<n) (div : 3^h ∣ n-1)
    (len : 2≤r) (full : count r n=r) (endpt : go r n=12*a+2)
    (meet : go k m=go (r+2) n) :
    h + count (r+2) n < count k m ∧ h+(r+2)<k ∧
    2*h+(r+2)+count (r+2) n+2 ≤ k+count k m := by
  obtain ⟨e,c⟩ := EE.add r 2 n
  have q : go 2 (12*a+2)=9*a+2 ∧ count 2 (12*a+2)=1 := by
    simp only [go,count,T]
    split <;> split <;> omega
  rw [endpt,q.1] at e
  rw [endpt,q.2] at c
  have u := after01 n m r k h a small div len full endpt (meet.trans e)
  omega
end EG
#print axioms EG.scaled
#print axioms EG.terminal

namespace EG
open Leaf ED EE

theorem last (i m : Nat) :
    go (i+1) m = T (go i m) ∧ count (i+1) m = count i m + go i m%2 := by
  simpa [go,count] using EE.add i 1 m

theorem pure (k m : Nat) (full : count k m=k) (len : 2≤k) :
    go k m % 9=8 := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨e,c⟩ := last (k+1) m
      obtain ⟨f,d⟩ := last k m
      have b := (bounds k m).2.2.1
      have a : 2*go (k+1) m=3*go k m+1 := by unfold T at f;split at f <;> omega
      have t : 2*go (k+1+1) m=3*go (k+1) m+1 := by unfold T at e;split at e <;> omega
      omega

theorem cop (m k : Nat) (co : m%3 ≠ 0) : go k m % 3 ≠ 0 := by
  induction k with
  | zero => exact co
  | succ k ih =>
    rw [(last k m).1]
    unfold T
    split <;> omega

theorem evenEnd (m k z : Nat) (target : go k m=2*z) (two : 2≤count k m) :
    (z%3=2 ∨ z%9=1 → count k m+1≤k) ∧
    (z%9=5 ∨ z%9=8 → count k m+2≤k) := by
  have cap := (bounds k m).2.2.1
  have p := pure k m
  constructor
  · intro test
    by_cases h : count k m=k
    · have a := p h (by omega)
      omega
    omega
  · intro test
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨u,v⟩ := last k m
      unfold T at u
      split at u
      · have d := (bounds k m).2.2.1
        by_cases f : count k m=k
        · have g := pure k m f (by omega)
          omega
        omega
      · omega

theorem zeros (N m j k : Nat) (co : m%3≠0)
    (base : N%3=0 ∨ N%9=1) (full : count j N=j)
    (extra : j+2 ≤ count k m) (eq : go k m=go j N) :
    count k m+2 ≤ k ∧ (N%3=0 → count k m+3 ≤ k) := by
  induction j generalizing k with
  | zero =>
    rw [go] at eq
    have pos := cop m k co
    have cap := (bounds k m).2.2.1
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨u,v⟩ := last k m
      unfold T at u
      split at u
      · have g := (evenEnd m k N (by omega) (by omega)).1 (by omega)
        omega
      · omega
  | succ j ih =>
    have cap := (bounds k m).2.2.1
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨u,v⟩ := last k m
      obtain ⟨w,d⟩ := last j N
      have b := (bounds j N).2.2.1
      have e : 2*go (j+1) N=3*go j N+1 := by unfold T at w;split at w <;> omega
      unfold T at u
      split at u
      · obtain ⟨g,f⟩ := evenEnd m k (go (j+1) N) (by omega) (by omega)
        have g' := g (by omega)
        refine ⟨by omega,?_⟩
        intro div
        have md : go (j+1) N%9=5 ∨ go (j+1) N%9=8 := by
          by_cases h : j=0
          · subst j;rw [go] at e;omega
          · exact Or.inr (pure _ _ full (by omega))
        have f' := f md
        omega
      · obtain ⟨g,f⟩ := ih k (by omega) (by omega) (by omega)
        omega
end EG

namespace EG
open Leaf ED EE

theorem sharp (n m r k h a : Nat) (small : m<n) (div : 3^h ∣ n-1)
    (len : 2≤r) (full : count r n=r) (endpt : go r n=12*a+2)
    (meet : go k m=9*a+2) (high : 2≤h) (co : m%3 ≠ 0) :
    h+r+2 ≤ count k m ∧ count k m+3 ≤ k ∧
    (go (k-2) m ≠ go r n → count k m+5 ≤ k) := by
  obtain ⟨low,kl⟩ := after01 n m r k h a small div len full endpt meet
  have dv : 9 ∣ n-1 := Nat.dvd_trans (Nat.pow_dvd_pow 3 high) div
  let l := k-2
  obtain ⟨step,counts⟩ := EE.add l 2 m
  rw [show l+2=k by unfold l;omega] at step counts
  rw [step] at meet
  refine ⟨low,?_⟩
  change _ ∧ (go l m ≠ go r n → _)
  rcases splitTwo _ _ meet with ⟨e,c⟩ | ⟨e,c⟩
  · have u := (zeros n m r l co (by omega) full (by omega) (by omega)).1
    unfold l at *
    omega
  · obtain ⟨_,f,g⟩ := rise r n full
    have u := (zeros (2*n+1) m (r+1) l co (by omega) f (by omega) (by omega)).2 (by omega)
    unfold l at *
    omega
end EG
#print axioms EG.sharp
