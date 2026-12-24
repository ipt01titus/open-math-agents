import EMBranches
namespace EM
open Leaf ED EC EK EL

theorem normal (x : Nat) (pos : 0<x) : ∃ J t, x=3^J*t ∧ t%3≠0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x%3=0
    · obtain ⟨y,e⟩ := Nat.dvd_of_mod_eq_zero h
      obtain ⟨j,t,r,q⟩ := ih y (by omega) (by omega)
      exact ⟨j+1,t,by rw [Nat.pow_succ',Nat.mul_assoc,← r,e],q⟩
    · exact ⟨0,x,by simp,h⟩

def Last (w a : Nat) := ∃ v, w=3^a*v+1 ∧ (2^a*v-1)%3≠0

theorem table (n i J r B w : Nat) (big : 1000≤n) (alive : live i n 0=1)
    (many : count i n+4≤i)
    (e : go i n+1=3^J*r) (ru : r%3≠0)
    (f : 2*(2^J*r)=3^B*w+1) (wu : w%3≠0) :
    (∃ j b a, 1≤j ∧ Path n i j b a) ↔
    (1≤J ∧ 1≤B ∧ Last (2*(2^B*w)) (needTwo n i J B)) ∨
    (2≤J ∧ Last (3*(3^B*w)+1) (needTwo n i (J-1) 0)) := by
  constructor
  · rintro ⟨j,b,a,h,p⟩
    obtain ⟨t,u,v,x,y,z,unit⟩ := (criterion n i j b big alive many).1 ⟨a,p⟩
    have two : 2≤needTwo n i j b := by unfold needTwo;omega
    by_cases zero : b=0
    · subst b
      obtain ⟨q,g,l,k⟩ := adj _ _ _ _ _ two y z
      rw [g,← Nat.mul_assoc,← Nat.pow_succ] at x
      obtain ⟨d,o⟩ := ord _ _ _ _ (e.symm.trans x) ru l
      subst J
      subst r
      right
      rw [show j.succ-1=j by omega]
      rw [show j.succ=j+1 by rfl] at f
      refine ⟨by omega,v,?_,unit⟩
      rw [g,Nat.mul_left_comm (2^j)] at y
      rw [Nat.pow_succ',Nat.mul_assoc] at f
      simp only [Nat.pow_zero,Nat.one_mul] at y z
      omega
    · obtain ⟨d,o⟩ := ord _ _ _ _ (e.symm.trans x) ru (tailUnit _ _ _ _ (by omega) y)
      subst J
      subst r
      have same : 3^B*w=3^b*u := by omega
      obtain ⟨d',o'⟩ := ord _ _ _ _ same wu (tailUnit _ _ _ _ (by omega) z)
      subst B
      subst w
      exact Or.inl ⟨h,by omega,v,z,unit⟩
  · rintro (⟨h,_,v,z,unit⟩|⟨h,v,z,unit⟩)
    · obtain ⟨a,p⟩ := (criterion n i J B big alive many).2 ⟨r,w,v,e,f,z,unit⟩
      exact ⟨J,B,a,h,p⟩
    · obtain ⟨j,s⟩ : ∃ j, J=j+1 := ⟨J-1,by omega⟩
      subst J
      rw [Nat.add_sub_cancel] at z unit
      rw [Nat.pow_succ,Nat.mul_assoc] at e
      rw [Nat.pow_succ',Nat.mul_assoc] at f
      obtain ⟨a,p⟩ := (criterion n i j 0 big alive many).2 (by
        refine ⟨3*r,2*(2^j*(3*r))-1,v,e,?_,?_,unit⟩ <;>
          simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_left_comm (2^j) 3 r] <;> omega)
      exact ⟨j,0,a,by omega,p⟩
end EM
#print axioms EM.normal
#print axioms EM.table
