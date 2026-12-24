import ELWord
namespace EL
open Leaf ED EC EK

theorem overlap (n i j a : Nat) (big : 1000≤n) (alive : live i n 0=1)
    (many : count i n+2≤i) (p : Test (go i n) j a) (two : 2≤a)
    (high : 27*count i n ≤ 17*i+10*j) : Pure n i j := by
  obtain ⟨t,u,e,g,v⟩ := p
  have pos : 0<2^j*t := by omega
  have start : 2^j*t-1+1=2^j*t := by omega
  have unit : (2^j*t-1)%3≠0 := by
    obtain ⟨r,z⟩ : ∃ r, a=1+r := ⟨a-1,by omega⟩
    rw [z,Nat.pow_add,Nat.pow_one,Nat.mul_assoc 3] at g
    omega
  exact ⟨_,pureMatch _ _ _ _ _ big alive high (Or.inr (by omega)) e start unit,
    (block _ _ _ start).2.1⟩

theorem short (n i j : Nat) (big : 1000≤n) (alive : live i n 0=1)
    (many : count i n+2≤i) (avoid : ¬ Pure n i j)
    (p : Test (go i n) j (need n i j 0)) :
    need n i j 0+j = (27*count i n+26-17*i)/10 ∧ need n i j 0+j < count i n := by
  have h : ¬ 27*count i n ≤ 17*i+10*j := by
    intro low
    exact avoid (overlap _ _ _ _ big alive many p (by unfold need;omega) low)
  unfold need
  omega

def Trigger (n i : Nat) :=
    live i n 0=1 ∧ count i n+2≤i ∧ ∃ j, 1≤j ∧
    need n i j 0+j < count i n ∧ Test (go i n) j (need n i j 0)

theorem frontier (D : Nat) :
    (∀ n, Target n → Wins n) ↔
    (∀ n, Spare D n → EF.Avoid n → (∀ m k, ¬ EH.Route n m k) →
      (∀ j, go j n%2=0 → ¬ Signal n (j+1)) →
      (∀ j, go j n%2=0 → ¬ Trigger n (j+1)) → Wins n) := by
  constructor
  · exact fun g n c _ _ _ _ => g n c.1.1
  · intro g
    apply (EJ.reduce D).2
    intro n a b c e
    apply g n a b c
    · rintro j _ ⟨h,mixed,r,t,lo,hi,z,u⟩
      obtain ⟨k,m,v,_⟩ := (EK.criterion _ _ _ a.1.1.1 h mixed lo hi).2 ⟨t,z,u⟩
      exact e m _ k v
    · rintro j _ ⟨h,many,l,_,_,p⟩
      obtain ⟨r,m,y,v,_⟩ := (criterion _ _ _ _ a.1.1.1 h (Or.inr many)).2 p
      exact e m _ _ v
end EL
#print axioms EL.short
#print axioms EL.frontier
