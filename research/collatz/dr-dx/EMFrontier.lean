import EMGap
namespace EM
open Leaf ED EC EK EL

def Two (n i : Nat) :=
  live i n 0=1 ∧ count i n+4≤i ∧ ∃ j b, 1≤j ∧
    Test2 (go i n) j b (needTwo n i j b)

theorem frontier (D : Nat) :
    (∀ n, Target n → Wins n) ↔
    (∀ n, Spare D n → EF.Avoid n → (∀ m k, ¬ EH.Route n m k) →
      (∀ j, go j n%2=0 → ¬ Signal n (j+1)) →
      (∀ j, go j n%2=0 → ¬ Trigger n (j+1)) →
      (∀ i, ¬ Two n i) → (∀ i m k z, ¬ Raw n i m k z) → Wins n) := by
  constructor
  · exact fun g n c _ _ _ _ _ _ => g n c.1.1
  · intro g
    apply (EJ.reduce D).2
    intro n a b c e
    apply g n a b c
    · rintro j _ ⟨h,mixed,r,t,lo,hi,z,u⟩
      obtain ⟨k,m,v,_⟩ := (EK.criterion _ _ _ a.1.1.1 h mixed lo hi).2 ⟨t,z,u⟩
      exact e m _ k v
    · rintro j _ ⟨h,many,l,_,_,p⟩
      obtain ⟨r,m,y,v,_⟩ := (EL.criterion _ _ _ _ a.1.1.1 h (Or.inr many)).2 p
      exact e m _ _ v
    · rintro i ⟨h,many,j,q,_,test⟩
      obtain ⟨r,m,y,z,v,_⟩ := (EM.criterion _ _ _ _ a.1.1.1 h many).2 test
      exact e m _ _ v
    · intro i m k z raw
      obtain ⟨y,l,v,_⟩ := compress _ _ _ _ _ a.1.1.1 raw
      exact e y _ l v

theorem limit1135 (i m k z : Nat) : ¬ Raw 1135 i m k z := by
  intro raw
  obtain ⟨y,l,v,_⟩ := compress _ _ _ _ _ (by decide : 1000≤1135) raw
  exact (EH.example1135 y l v.small v.alive).2 i raw.1 v.goal
end EM
#print axioms EM.frontier
#print axioms EM.limit1135
