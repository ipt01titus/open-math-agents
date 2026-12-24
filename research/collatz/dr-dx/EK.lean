import EJ
namespace EK
open Leaf EC ED

def G (s x : Nat) := 2^s * (x+1)^10
def R (s n : Nat) := 3^s * (n+1)^10

theorem down (n s x : Nat) (big : 1000≤n) (p : 17<s) (e : x%2=0)
    (b : G s x ≤ R s n) : G (s-17) (T x) < R (s-17) n := by
  unfold G R at *
  have eq : 2*T x=x := by unfold T;rw [if_pos e];omega
  by_cases a : x<n
  · have u := Nat.pow_lt_pow_left (by omega : T x+1<n+1) (by decide : 10≠0)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left u (Nat.pow_pos (by decide : 0<2)))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _))
  have g : 2000*(T x+1) ≤ 1001*(x+1) := by omega
  have v := Nat.pow_le_pow_left g 10
  rw [Nat.mul_pow,Nat.mul_pow] at v
  have h : 3^17*1001^10 < 2^17*2000^10 := by decide
  rw [show s=s-17+17 by omega,Nat.pow_add,Nat.pow_add 3] at b
  apply Nat.lt_of_mul_lt_mul_left (a:=3^17*2000^10)
  calc
    _ = (2^(s-17)*3^17)*(2000^10*(T x+1)^10) := by ac_rfl
    _ ≤ (2^(s-17)*3^17)*(1001^10*(x+1)^10) := Nat.mul_le_mul_left _ v
    _ = (3^17*1001^10)*(2^(s-17)*(x+1)^10) := by ac_rfl
    _ < (2^17*2000^10)*(2^(s-17)*(x+1)^10) :=
      Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega)))
    _ = 2000^10*(2^(s-17)*2^17*(x+1)^10) := by ac_rfl
    _ ≤ 2000^10*(3^(s-17)*3^17*(n+1)^10) := Nat.mul_le_mul_left _ b
    _ = _ := by ac_rfl

theorem control (n i x s : Nat) (big : 1000≤n) (b : G s x ≤ R s n)
    (h : live i x s=1) :
    ∃ t, t+17*i=s+27*count i x ∧ G t (go i x) ≤ R t n ∧
      (G t (go i x)=R t n → count i x=i ∧ G s x=R s n) := by
  induction i generalizing x s with
  | zero => exact ⟨s,by simp [count],b,fun e => ⟨rfl,e⟩⟩
  | succ i ih =>
    rw [go,count]
    by_cases e : x%2=0
    · rw [live,if_pos e] at h
      by_cases good : 17<s
      · rw [if_pos good] at h
        have z := down n s x big good e b
        obtain ⟨t,eq,g,f⟩ := ih _ _ (Nat.le_of_lt z) h
        exact ⟨t,by omega,g,fun a => False.elim ((Nat.ne_of_lt z) (f a).2)⟩
      · rw [if_neg good] at h
        contradiction
    · rw [live,if_neg e] at h
      have a : 2*(T x+1)=3*(x+1) := by unfold T;rw [if_neg e];omega
      have l : G (s+10) (T x)=3^10*G s x := by
        unfold G
        rw [Nat.pow_add,Nat.mul_assoc,← Nat.mul_pow,a,Nat.mul_pow]
        ac_rfl
      have r : R (s+10) n=3^10*R s n := by unfold R;rw [Nat.pow_add];ac_rfl
      have z : G (s+10) (T x) ≤ R (s+10) n := by rw [l,r];exact Nat.mul_le_mul_left _ b
      obtain ⟨t,eq,g,f⟩ := ih _ _ z h
      refine ⟨t,by omega,g,?_⟩
      intro c
      obtain ⟨u,v⟩ := f c
      rw [l,r] at v
      exact ⟨by omega,Nat.eq_of_mul_eq_mul_left (by decide : 0<3^10) v⟩
end EK
#print axioms EK.control

namespace EK
open Leaf EC ED

theorem block (k t m : Nat) (e : m+1=2^k*t) :
    go k m+1=3^k*t ∧ count k m=k ∧ ∀ s, live k m s=1 := by
  induction k generalizing m t with
  | zero => simpa [go,count,live] using e
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at e
    have a : m%2=1 := by omega
    have b : T m+1=2^k*(3*t) := by
      rw [Nat.mul_left_comm,show T m=(3*m+1)/2 by unfold T;split <;> omega]
      omega
    obtain ⟨p,q,r⟩ := ih _ _ b
    rw [go,count,p,q,a,Nat.pow_succ,Nat.mul_assoc]
    exact ⟨rfl,by omega,by intro s;rw [live,if_neg (by omega : ¬m%2=0)];apply r⟩

theorem adjust (n x s j : Nat) (b : G s x ≤ R s n) :
    G (s+j) x ≤ R (s+j) n ∧ (G (s+j) x=R (s+j) n → j=0 ∧ G s x=R s n) := by
  have l : G (s+j) x=2^j*G s x := by unfold G;rw [Nat.pow_add];ac_rfl
  have r : R (s+j) n=3^j*R s n := by unfold R;rw [Nat.pow_add];ac_rfl
  rw [l,r]
  by_cases a : j=0
  · simpa [a] using b
  have p := Nat.pow_lt_pow_left (by decide : 2<3) a
  have u : 0<R s n := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  have v := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ b) (Nat.mul_lt_mul_of_pos_right p u)
  exact ⟨Nat.le_of_lt v,fun h => False.elim ((Nat.ne_of_lt v) h)⟩

theorem pureMatch (n i k t m : Nat) (big : 1000≤n) (alive : live i n 0=1)
    (low : 27*count i n ≤ 17*i+10*k)
    (distinct : i≠k ∨ count i n<i)
    (endpt : go i n+1=3^k*t) (start : m+1=2^k*t) (unit : m%3≠0) :
    EJ.Match n m i k := by
  obtain ⟨a,c,h⟩ := block k t m start
  obtain ⟨s,e,b,f⟩ := control n i n 0 big (by simp [G,R]) alive
  obtain ⟨u,v⟩ := adjust n _ s (10*k-s) b
  rw [show s+(10*k-s)=10*k by omega] at u v
  have lt : G (10*k) (go i n) < R (10*k) n := by
    apply Nat.lt_of_le_of_ne u
    intro eq
    obtain ⟨j,w⟩ := v eq
    have y := (f w).1
    omega
  have eq : G (10*k) (go i n) = R (10*k) m := by
    unfold G R
    rw [endpt,start,Nat.mul_pow,Nat.mul_pow (2^k),Nat.mul_comm 10 k,Nat.pow_mul 2,Nat.pow_mul 3]
    ac_rfl
  rw [eq] at lt
  have small : m<n := by
    apply Nat.lt_of_not_ge
    intro ge
    exact (Nat.not_le_of_lt lt) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega : n+1≤m+1) _))
  exact ⟨small,unit,h 0,by omega,by omega⟩
end EK
#print axioms EK.pureMatch

namespace EK
open Leaf ED EC
theorem cancelThree (j t : Nat) (p : (2^j*t)%3=0) : t%3=0 := by
  induction j with
  | zero => simpa using p
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at p
    apply ih
    omega

theorem factor (k m : Nat) (full : count k m=k) :
    ∃ t, go k m+1=3^k*t ∧ m+1=2^k*t := by
  induction k generalizing m with
  | zero => exact ⟨m+1,by simp [go]⟩
  | succ k ih =>
    rw [count] at full
    have d := (EE.bounds k (T m)).2.2.1
    obtain ⟨u,h,v⟩ := ih (T m) (by omega)
    have a : 2*(T m+1)=3*(m+1) := by unfold T;split <;> omega
    have p : u%3=0 := cancelThree k u (by omega)
    obtain ⟨t,eq⟩ := Nat.dvd_of_mod_eq_zero p
    subst u
    rw [Nat.mul_left_comm] at v
    refine ⟨t,?_,?_⟩
    · rw [go,h,Nat.pow_succ,Nat.mul_assoc]
    · rw [Nat.pow_succ',Nat.mul_assoc];omega

def Pure (n i k : Nat) := ∃ m, EJ.Match n m i k ∧ count k m=k

theorem criterion (n i r : Nat) (big : 1000≤n) (alive : live i n 0=1)
    (mixed : count i n<i) (low : 27*count i n ≤ 17*i+10*r)
    (minimal : 17*i+10*r < 27*count i n+10) :
    (∃ k, Pure n i k) ↔
      ∃ t, go i n+1=3^r*t ∧ (2^r*t-1)%3≠0 := by
  constructor
  · rintro ⟨k,m,h,c⟩
    have a := h.credit
    have b : r ≤ k := by omega
    obtain ⟨t,p,q⟩ := factor k m c
    rw [h.goal] at p
    by_cases e : r=k
    · subst k
      exact ⟨t,p,by rw [← q,Nat.add_sub_cancel];exact h.unit⟩
    obtain ⟨l,g⟩ : ∃ l, k=r+(1+l) := ⟨k-r-1,by omega⟩
    rw [g,Nat.pow_add,Nat.pow_add 3 1,Nat.pow_one,Nat.mul_assoc] at p
    refine ⟨3*3^l*t,p,?_⟩
    rw [Nat.mul_assoc 3,Nat.mul_left_comm]
    have pt : 0<t := by
      by_cases z : t=0
      · rw [z,Nat.mul_zero] at q;omega
      · omega
    have pos : 0<2^r*(3^l*t) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) pt)
    omega
  · rintro ⟨t,p,u⟩
    have q : 0<t := by
      by_cases a : t=0
      · rw [a,Nat.mul_zero] at p;omega
      · omega
    have a : 0<2^r*t := Nat.mul_pos (Nat.pow_pos (by decide)) q
    have v : 2^r*t-1+1=2^r*t := by omega
    exact ⟨r,_,pureMatch n i r t _ big alive low (Or.inr mixed) p v u,(block _ _ _ v).2.1⟩
end EK
#print axioms EK.criterion

namespace EK
open Leaf ED EC
theorem trim (n i k : Nat) (o : go i n % 2=1)
    (p : Pure n (i+1) (k+1)) : Pure n i k := by
  obtain ⟨m,h,c⟩ := p
  obtain ⟨a,b⟩ := EG.last k m
  obtain ⟨u,v⟩ := EG.last i n
  have bound := (EE.bounds k m).2.2.1
  have z := h.goal
  rw [a,u] at z
  have g : go k m=go i n := by
    unfold T at z
    split at z <;> split at z <;> omega
  have f := h.credit
  have l : live k m 0=1 := (meaning _ _ _).2 fun j hj t =>
    (meaning _ _ _).1 h.alive j hj (by omega)
  exact ⟨m,⟨h.small,h.unit,l,by omega,g⟩,by omega⟩

theorem noStart (n k : Nat) (a : A n) (p : Pure n 0 k) : False := by
  obtain ⟨m,h,c⟩ := p
  have g : go k m=n := h.goal
  have u := h.unit
  have f := h.small
  unfold A at a
  by_cases t : 2≤k
  · have r := EG.pure k m c t
    omega
  have splitk : k=0 ∨ k=1 := by omega
  rcases splitk with e|e
  · subst k;rw [go] at g;omega
  · subst k;rw [count,count] at c;rw [go,go] at g;unfold T at g;split at g <;> omega

theorem cancel110 (n i m : Nat) (a : A n) (h : EJ.Match n m i 3)
    (two : count 3 m=2) : ∃ j, i=j+1 ∧ Pure n j 2 := by
  have first := (meaning _ _ _).1 h.alive 2 (by decide) (by decide)
  have f := (EE.bounds 2 m).2.2.1
  have c : count 2 m=2 := by omega
  obtain ⟨e,b⟩ := EG.last 2 m
  have q := EG.pure 2 m c (by decide)
  have x : 2*go i n=go 2 m := by
    rw [← h.goal,e]
    rw [two,c] at b
    unfold T;rw [if_pos (by omega : go 2 m%2=0)];omega
  cases i with
  | zero =>
    rw [go] at x
    have eq := (EE.bounds 2 m).2.2.2 c
    have u := h.unit
    unfold A at a
    rw [show (2:Nat)^2=4 by decide,show (3:Nat)^2=9 by decide] at eq
    omega
  | succ j =>
    obtain ⟨l,r⟩ := EG.last j n
    rw [l] at x
    have z : go j n=go 2 m ∧ go j n%2=0 := by
      unfold T at x
      split at x <;> omega
    have p := h.credit
    have t : live 2 m 0=1 := (meaning _ _ _).2 fun v hv w =>
      (meaning _ _ _).1 h.alive v hv (by omega)
    exact ⟨j,rfl,m,⟨h.small,h.unit,t,by omega,z.1.symm⟩,c⟩
end EK
#print axioms EK.trim
#print axioms EK.noStart
#print axioms EK.cancel110

namespace EK
open Leaf ED EC
def Signal (n i : Nat) :=
  live i n 0=1 ∧ count i n<i ∧ ∃ r t,
    27*count i n ≤ 17*i+10*r ∧ 17*i+10*r < 27*count i n+10 ∧
    go i n+1=3^r*t ∧ (2^r*t-1)%3≠0

theorem first (n i k : Nat) (a : Target n) (liveN : live i n 0=1)
    (p : Pure n i k) : ∃ j, j+1≤i ∧ go j n%2=0 ∧ Signal n (j+1) := by
  induction i generalizing k with
  | zero => exact False.elim (noStart n k a.2.2 p)
  | succ i ih =>
    by_cases o : go i n%2=1
    · cases k with
      | zero =>
        obtain ⟨m,h,_⟩ := p
        have v := h.credit
        rw [count] at v
        have t := (meaning _ _ _).1 liveN (i+1) (by omega) (by omega)
        omega
      | succ k =>
        have l : live i n 0=1 := (meaning _ _ _).2 fun j hj t =>
          (meaning _ _ _).1 liveN j hj (by omega)
        obtain ⟨j,u,v,w⟩ := ih k l (trim _ _ _ o p)
        exact ⟨j,by omega,v,w⟩
    · have mixed : count (i+1) n<i+1 := by
        rw [(EG.last i n).2]
        have b := (EE.bounds i n).2.2.1
        omega
      let r := (27*count (i+1) n-17*(i+1)+9)/10
      have lo : 27*count (i+1) n ≤ 17*(i+1)+10*r := by unfold r;omega
      have u := (meaning _ _ _).1 liveN (i+1) (by omega) (by omega)
      have hi : 17*(i+1)+10*r<27*count (i+1) n+10 := by unfold r;omega
      obtain ⟨t,z,g⟩ := (criterion n (i+1) r a.1 liveN mixed lo hi).1 ⟨k,p⟩
      exact ⟨i,by omega,by omega,liveN,mixed,r,t,lo,hi,z,g⟩

theorem frontier (D : Nat) :
    (∀ n, Target n → Wins n) ↔
    (∀ n, Spare D n → EF.Avoid n → (∀ m k, ¬ EH.Route n m k) →
      (∀ j, go j n%2=0 → ¬ Signal n (j+1)) → Wins n) := by
  constructor
  · exact fun g n c _ _ _ => g n c.1.1
  · intro g
    apply (EJ.reduce D).2
    intro n a b c e
    apply g n a b c
    rintro j _ ⟨h,mixed,r,t,lo,hi,z,u⟩
    obtain ⟨k,m,v,_⟩ := (criterion _ _ _ a.1.1.1 h mixed lo hi).2 ⟨t,z,u⟩
    exact e m _ k v
end EK
#print axioms EK.first
#print axioms EK.frontier
