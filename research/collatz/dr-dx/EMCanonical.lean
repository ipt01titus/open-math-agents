import EMUniform
namespace EM
open Leaf ED EC EK EL

def cost (e : Nat) := max 1 ((e+9)/10)
def oddLen (n i e : Nat) := (27*count i n+cost e+17*e+9-17*i)/10

theorem minimal (n i E : Nat) (big : 1000≤n) (m k z : Nat)
    (raw : Raw n i m k z) (num : k-count k m=E) :
    ∃ e y l, e≤E ∧ l=count l y+e ∧ count l y=oddLen n i e ∧
      EJ.Match n y i l ∧ Raw n i y l (cost e) := by
  induction E using Nat.strongRecOn generalizing m k z with
  | ind E ih =>
    obtain ⟨alive,u,g,pos,cap,paid⟩ := raw
    have low : Raw n i m k (cost E) := by
      refine ⟨alive,u,g,?_,?_,?_⟩ <;> unfold cost <;> omega
    obtain ⟨y,l,h,le,eq⟩ := compress _ _ _ _ _ big low
    have bd := (EE.bounds l y).2.2.1
    have r : Raw n i y l (cost E) := by
      refine ⟨alive,h.unit,h.goal,low.2.2.2.1,?_,?_⟩
      · exact Nat.le_trans le low.2.2.2.2.1
      · omega
    by_cases sm : l-count l y<E
    · obtain ⟨e,w,j,a,b,c,d,f⟩ := ih _ sm y l _ r rfl
      exact ⟨e,w,j,by omega,b,c,d,f⟩
    · exact ⟨E,y,l,Nat.le_refl _,by omega,by unfold oddLen;omega,h,r⟩

theorem canonical (n i : Nat) (big : 1000≤n) (alive : live i n 0=1) :
    (∃ m k z, Raw n i m k z) ↔
    (∃ e y, 2^e≤(n+1)^3600 ∧ y<n ∧ y%3≠0 ∧
      go (oddLen n i e+e) y=go i n ∧ count (oddLen n i e+e) y=oddLen n i e) := by
  constructor
  · rintro ⟨m,k,z,p⟩
    obtain ⟨e,y,l,le,b,c,d,f⟩ := minimal n i _ big m k z p rfl
    have a := uniform _ _ _ _ _ big f
    rw [show l-count l y=e by omega] at a
    refine ⟨e,y,a,d.small,d.unit,?_⟩
    rw [show oddLen n i e+e=l by omega]
    exact ⟨d.goal,c⟩
  · rintro ⟨e,y,_,_,u,g,c⟩
    refine ⟨y,oddLen n i e+e,cost e,alive,u,g,by unfold cost;omega,?_,?_⟩
    · rw [c];unfold cost;omega
    · rw [c];unfold oddLen;omega
end EM
#print axioms EM.canonical
