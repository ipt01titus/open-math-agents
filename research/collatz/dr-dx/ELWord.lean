import EL
namespace EL
open Leaf ED EC EK

theorem strictGap (d k b : Nat) (len : k=d+1) (score : b+18=10*d) :
    Gap d k b := by
  unfold Gap
  rw [← Nat.pow_mul,← Nat.pow_mul,show k*10=b+28 by omega,
    show d*10=b+18 by omega,Nat.pow_add,Nat.pow_add 3]
  calc
    _ = 2^28*(2^b*3^b) := by ac_rfl
    _ < 3^18*(2^b*3^b) := Nat.mul_lt_mul_of_pos_right (by decide)
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    _ = _ := by ac_rfl

theorem appendLive (a j m : Nat) (two : 2≤a) (c : count a m=a)
    (l : live a m 0=1) (q : ∀ s, live (1+j) (go a m) (18+s)=1) :
    live (a+(1+j)) m 0=1 := by
  apply (meaning _ _ _).2
  intro v hv u
  by_cases z : v≤a
  · exact (meaning _ _ _).1 l v hv z
  have g := (meaning _ _ _).1 (q 0) (v-a) (by omega) (by omega)
  have f := (EE.add a (v-a) m).2
  rw [show a+(v-a)=v by omega] at f
  omega

def Route (n i j a δ : Nat) :=
    ∃ m y, EJ.Match n m i (a+(1+j)) ∧ count a m=a ∧ go a m=2*y ∧
      count j y=j ∧ 2≤a ∧ 27*count i n+17+δ ≤ 17*i+10*(a+j)

def Test (x j a : Nat) :=
    ∃ t u, x+1=3^j*t ∧ 2*(2^j*t)=3^a*u+1 ∧ (2^a*u-1)%3≠0

theorem realize (n i j a δ : Nat) (big : 1000≤n) (alive : live i n 0=1)
    (ok : 0<δ ∨ count i n+2≤i)
    (two : 2≤a) (s : 27*count i n+17+δ ≤ 17*i+10*(a+j))
    (p : Test (go i n) j a) : Route n i j a δ := by
  obtain ⟨t,u,h,b,z⟩ := p
  have tpos : 0<t := by
    by_cases g : t=0
    · rw [g,Nat.mul_zero] at h;omega
    · omega
  have upos : 0<u := by
    by_cases g : u=0
    · rw [g,Nat.mul_zero] at b;omega
    · omega
  have w := Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n:=j)) tpos
  have v := Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n:=a)) upos
  let m := 2^a*u-1
  let y := 2^j*t-1
  obtain ⟨l,c,f⟩ := block a u m (by unfold m;omega)
  obtain ⟨r,d,g⟩ := block j t y (by unfold y;omega)
  have eq : go a m=2*y := by unfold y;omega
  have step : T (2*y)=y := by unfold T;split <;> omega
  have goal : go (a+(1+j)) m=go i n := by
    rw [(EE.add _ _ _).1,eq,Nat.add_comm 1,go,step];omega
  have ct : count (a+(1+j)) m=a+j := by
    rw [(EE.add _ _ _).2,c,eq,Nat.add_comm 1,count,step,d];omega
  have liveM := appendLive a j m two c (f 0) (by
    intro x
    rw [eq,Nat.add_comm 1,live,if_pos (by omega : 2*y%2=0),
      if_pos (by omega : 17<18+x),step];exact g _)
  refine ⟨m,y,?_,c,eq,d,two,s⟩
  rcases ok with pos|many
  · apply EK.mixed n i m _ (10*(a+j)-18) big alive (by omega) (by omega)
      (strictGap _ _ _ (by omega) (by omega)) z liveM goal
  · exact credit n i m _ 1 big alive (by omega) many (by omega) (by omega) z liveM goal
end EL
#print axioms EL.realize

namespace EL
open Leaf ED EC EK

def need (n i j δ : Nat) := max 2 ((27*count i n+26+δ-17*i)/10-j)

theorem criterion (n i j δ : Nat) (big : 1000≤n) (alive : live i n 0=1)
    (ok : 0<δ ∨ count i n+2≤i) :
    (∃ a, Route n i j a δ) ↔ Test (go i n) j (need n i j δ) := by
  constructor
  · rintro ⟨a,m,y,h,c,g,d,two,s⟩
    obtain ⟨u,p,q⟩ := factor a m c
    obtain ⟨t,r,w⟩ := factor j y d
    have e := h.goal
    have v : T (2*y)=y := by unfold T;split <;> omega
    rw [(EE.add _ _ _).1,g,Nat.add_comm 1,go,v] at e
    have b : 2*(2^j*t)=3^a*u+1 := by omega
    let A := need n i j δ
    have le : A≤a := by unfold A need;omega
    by_cases same : A=a
    · change Test _ _ A
      rw [same]
      exact ⟨t,u,by omega,b,by rw [← q,Nat.add_sub_cancel];exact h.unit⟩
    obtain ⟨l,z⟩ : ∃ l, a=A+(1+l) := ⟨a-A-1,by omega⟩
    rw [z,Nat.pow_add,Nat.pow_add 3 1,Nat.pow_one,Nat.mul_assoc] at b
    refine ⟨t,3*3^l*u,by omega,b,?_⟩
    have pos : 0<u := by
      by_cases zero : u=0
      · rw [zero,Nat.mul_zero] at q;omega
      · omega
    change (2^A*(3*3^l*u)-1)%3≠0
    rw [Nat.mul_assoc 3,Nat.mul_left_comm]
    have gt : 0<2^A*(3^l*u) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) pos)
    omega
  · intro test
    exact ⟨_,realize _ _ _ _ δ big alive ok (by unfold need;omega)
      (by unfold need;omega) test⟩

theorem unitTail {x j a : Nat} (two : 2≤a) (test : Test x j a) :
    ∃ t, x+1=3^j*t ∧ t%3≠0 := by
  obtain ⟨t,u,g,b,_⟩ := test
  obtain ⟨l,z⟩ : ∃ l, a=1+l := ⟨a-1,by omega⟩
  rw [z,Nat.pow_add,Nat.pow_one,Nat.mul_assoc 3] at b
  refine ⟨t,g,?_⟩
  intro e
  obtain ⟨w,r⟩ := Nat.dvd_of_mod_eq_zero e
  rw [r,Nat.mul_left_comm (2^j)] at b
  omega

theorem unique {x j k a b : Nat} (ha : 2≤a) (hb : 2≤b)
    (p : Test x j a) (q : Test x k b) : j=k := by
  have cmp (i l t u : Nat) (e : 3^i*t=3^l*u) (v : t%3≠0) : l≤i := by
    by_cases h : l≤i
    · exact h
    obtain ⟨r,z⟩ : ∃ r, l=i+(1+r) := ⟨l-i-1,by omega⟩
    rw [z,Nat.pow_add,Nat.mul_assoc] at e
    have w := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) e
    rw [Nat.pow_add,Nat.pow_one,Nat.mul_assoc] at w
    omega
  obtain ⟨t,g,v⟩ := unitTail ha p
  obtain ⟨u,h,w⟩ := unitTail hb q
  exact Nat.le_antisymm (cmp k j u t (h.symm.trans g) w) (cmp j k t u (g.symm.trans h) v)
end EL
#print axioms EL.criterion
#print axioms EL.unique
