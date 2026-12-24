import ELTwo
namespace EM
open Leaf ED EC EK EL

def len (a b j : Nat) := a+((b+(j+1))+1)

def Path (n i j b a : Nat) :=
  ∃ m y z, EJ.Match n m i (len a b j) ∧ count a m=a ∧ go a m=2*y ∧
    count b y=b ∧ go b y=2*z ∧ count j z=j

def Test2 (x j b a : Nat) :=
  ∃ t u v, x+1=3^j*t ∧ 2*(2^j*t)=3^b*u+1 ∧ 2*(2^b*u)=3^a*v+1 ∧ (2^a*v-1)%3≠0

theorem join (a m y k : Nat) (c : count a m=a) (g : go a m=2*y) :
    go (a+(k+1)) m=go k y ∧ count (a+(k+1)) m=a+count k y := by
  have step : T (2*y)=y := by unfold T;split <;> omega
  rw [(EE.add _ _ _).1,(EE.add _ _ _).2,c,g,go,count,step]
  exact ⟨rfl,by omega⟩

theorem joinLive (a m y k s : Nat) (c : count a m=a) (g : go a m=2*y)
    (lt : 17<s+10*a) (r : live k y (s+10*a-17)=1) :
    live (a+(k+1)) m s=1 := by
  obtain ⟨t,_,e⟩ := factor a m c
  have h := (block _ _ _ e).2.2 s
  apply (meaning _ _ _).2
  intro q pos top
  by_cases small : q≤a
  · exact (meaning _ _ _).1 h q pos small
  have z := (join a m y (q-a-1) c g).2
  rw [show a+(q-a-1+1)=q by omega] at z
  by_cases eq : q=a+1
  · rw [show q-a-1=0 by omega,count] at z;omega
  have w := (meaning _ _ _).1 r (q-a-1) (by omega) (by omega)
  omega

theorem extract (n i j b a : Nat) (p : Path n i j b a) :
    Test2 (go i n) j b a ∧ needTwo n i j b≤a := by
  obtain ⟨m,y,z,h,c,g,d,f,l⟩ := p
  obtain ⟨v,hv,mv⟩ := factor _ _ c
  obtain ⟨u,hu,yu⟩ := factor _ _ d
  obtain ⟨t,ht,zt⟩ := factor _ _ l
  have goal := h.goal
  have low := h.credit
  unfold len at goal low
  rw [(join _ _ _ _ c g).1,(join _ _ _ _ d f).1] at goal
  rw [(join _ _ _ _ c g).2,(join _ _ _ _ d f).2,l] at low
  refine ⟨⟨t,u,v,by omega,by omega,by omega,by rw [← mv,Nat.add_sub_cancel];exact h.unit⟩,?_⟩
  have first := (meaning _ _ _).1 h.alive (a+(0+1)) (by omega) (by unfold len;omega)
  have both := (meaning _ _ _).1 h.alive (a+((b+(0+1))+1)) (by omega) (by unfold len;omega)
  rw [(join _ _ _ _ c g).2,count] at first
  rw [(join _ _ _ _ c g).2,(join _ _ _ _ d f).2,count] at both
  unfold needTwo
  omega
end EM
