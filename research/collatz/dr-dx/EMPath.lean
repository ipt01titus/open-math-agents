import EM
namespace EM
open Leaf ED EC EK EL

theorem realizeTwo (n i j b a : Nat) (big : 1000≤n) (alive : live i n 0=1)
    (many : count i n+4≤i) (enough : needTwo n i j b≤a)
    (test : Test2 (go i n) j b a) : Path n i j b a := by
  obtain ⟨t,u,v,x,q,r,unit⟩ := test
  have pos : 0<v := by
    by_cases h : v=0
    · rw [h,Nat.mul_zero] at r;omega
    · omega
  have w := Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n:=a)) pos
  let m := 2^a*v-1
  let y := 2^b*u-1
  let z := 2^j*t-1
  obtain ⟨hm,c,_⟩ := block a v m (by unfold m;omega)
  obtain ⟨hy,d,_⟩ := block b u y (by unfold y;omega)
  obtain ⟨hz,l,h⟩ := block j t z (by unfold z;omega)
  have g : go a m=2*y := by unfold y;omega
  have f : go b y=2*z := by unfold z;omega
  unfold needTwo at enough
  have liveM : live (len a b j) m 0=1 := by
    apply joinLive _ _ _ _ _ c g (by omega)
    apply joinLive _ _ _ _ _ d f (by omega)
    exact h _
  have final : go (len a b j) m=go i n := by
    unfold len
    rw [(join _ _ _ _ c g).1,(join _ _ _ _ d f).1];omega
  have cnt : count (len a b j) m=a+(b+j) := by
    unfold len
    rw [(join _ _ _ _ c g).2,(join _ _ _ _ d f).2,l]
  have size : len a b j=a+b+j+2 := by unfold len;omega
  exact ⟨m,y,z,credit n i m _ 2 big alive (by decide) many (by omega)
    (by omega) unit liveM final,c,g,d,f,l⟩

theorem trim (x j b a A : Nat) (p : Test2 x j b a) (le : A≤a) : Test2 x j b A := by
  by_cases same : A=a
  · exact same.symm ▸ p
  obtain ⟨t,u,v,e,g,r,_⟩ := p
  obtain ⟨l,z⟩ : ∃ l, a=A+(1+l) := ⟨a-A-1,by omega⟩
  rw [z,Nat.pow_add,Nat.pow_add 3 1,Nat.pow_one,Nat.mul_assoc] at r
  refine ⟨t,u,3*3^l*v,e,g,r,?_⟩
  have pos : 0<v := by
    by_cases h : v=0
    · rw [h,Nat.mul_zero,Nat.mul_zero] at r;omega
    · omega
  rw [Nat.mul_assoc 3,Nat.mul_left_comm]
  have gt : 0<2^A*(3^l*v) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) pos)
  omega

theorem criterion (n i j b : Nat) (big : 1000≤n) (alive : live i n 0=1)
    (many : count i n+4≤i) :
    (∃ a, Path n i j b a) ↔ Test2 (go i n) j b (needTwo n i j b) := by
  constructor
  · rintro ⟨a,h⟩
    exact trim _ _ _ _ _ (extract _ _ _ _ _ h).1 (extract _ _ _ _ _ h).2
  · exact fun h => ⟨_,realizeTwo _ _ _ _ _ big alive many (Nat.le_refl _) h⟩
end EM
#print axioms EM.criterion
