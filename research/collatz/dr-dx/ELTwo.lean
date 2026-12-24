import ELRest
namespace EL
open Leaf ED EC EK

def needTwo (n i j b : Nat) :=
  max (max 2 (4-b)) ((27*count i n+43-17*i)/10-j-b)

theorem shortTwo (n i j b a t u v : Nat) (big : 1000≤n)
    (alive : live i n 0=1) (many : count i n+4≤i)
    (minimal : a=needTwo n i j b)
    (endpt : go i n+1=3^j*t)
    (tail : 2*(2^j*t)=3^b*u+1)
    (head : 2*(2^b*u)=3^a*v+1)
    (noPure : ¬ Pure n i j) (noOne : ¬ Route n i j b 0) :
    a+b+j=(27*count i n+43-17*i)/10 ∧ a+b+j<count i n := by
  obtain ⟨l,z⟩ : ∃ l, a=1+l := ⟨a-1,by unfold needTwo at minimal;omega⟩
  rw [z,Nat.pow_add,Nat.pow_one,Nat.mul_assoc 3] at head
  have unit : (2^j*t-1)%3≠0 := by
    by_cases zero : b=0
    · simp [zero] at head tail
      omega
    obtain ⟨r,h⟩ : ∃ r, b=1+r := ⟨b-1,by omega⟩
    rw [h,Nat.pow_add,Nat.pow_one,Nat.mul_assoc 3] at tail
    omega
  have low : 17*i+10*j < 27*count i n := by
    apply Nat.lt_of_not_ge
    intro high
    have start : 2^j*t-1+1=2^j*t := by omega
    exact noPure ⟨_,pureMatch _ _ _ _ _ big alive high (Or.inr (by omega))
      endpt start unit,(block _ _ _ start).2.1⟩
  have mid : 17*i+10*(b+j) < 27*count i n+17 := by
    apply Nat.lt_of_not_ge
    intro high
    exact noOne (realize _ _ _ _ _ big alive (Or.inr (by omega))
      (by omega) (by omega) ⟨t,u,endpt,tail,by omega⟩)
  unfold needTwo at minimal
  omega
end EL
#print axioms EL.shortTwo
