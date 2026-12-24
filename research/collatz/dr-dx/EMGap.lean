import EMSuffix
namespace EM
open Leaf ED EC EK EL

theorem ratio (e z : Nat) (p : 0<z) (cap : e≤10*z) : 2^(27*e+z)<3^(17*e+z) := by
  let l := 10*z-e
  have up : 2^(271*z)<3^(171*z) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have dn : 3^(17*l)≤2^(27*l) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(27*l))
  calc
    _ = 2^(271*z) := by rw [← Nat.pow_add];congr 1;unfold l;omega
    _ < 3^(171*z) := up
    _ = 3^(17*l)*3^(17*e+z) := by rw [← Nat.pow_add];congr 1;unfold l;omega
    _ ≤ _ := Nat.mul_le_mul_right _ dn

theorem gap (d k s : Nat) (len : d≤k) (pos : 17*k+s<27*d)
    (cap : k-d≤10*(27*d-(17*k+s))) : Gap d k s := by
  let e := k-d
  let z := 27*d-(17*k+s)
  have h := ratio e z (by unfold z;omega) cap
  unfold Gap
  rw [← Nat.pow_mul,← Nat.pow_mul,show k*10=s+(27*e+z) by unfold e z;omega,
    show d*10=s+(17*e+z) by unfold e z;omega,Nat.pow_add,Nat.pow_add 3]
  calc
    _ = 2^(27*e+z)*(2^s*3^s) := by ac_rfl
    _ < 3^(17*e+z)*(2^s*3^s) := Nat.mul_lt_mul_of_pos_right h
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    _ = _ := by ac_rfl

def Raw (n i m k z : Nat) :=
  live i n 0=1 ∧ m%3≠0 ∧ go k m=go i n ∧ 0<z ∧ k-count k m≤10*z ∧
  27*count i n+17*k+z≤17*i+27*count k m

theorem compress (n i m k z : Nat) (big : 1000≤n) (raw : Raw n i m k z) :
    ∃ y l, EJ.Match n y i l ∧ l-count l y≤k-count k m ∧
      count l y=(27*count i n+z+17*(l-count l y)+9-17*i)/10 := by
  obtain ⟨alive,unit,goal,pos,cap,paid⟩ := raw
  obtain ⟨s,a,_,_⟩ := EK.control n i n 0 big (by simp [G,R]) alive
  obtain ⟨r,h,path,u,g,num,lo,hi⟩ := suffix k m (s+z) (by omega) unit (by omega)
  have le := (EE.bounds (k-r) (go r m)).2.2.1
  refine ⟨go r m,k-r,?_,num,by omega⟩
  exact EK.mixed _ _ _ _ s big alive (by omega) (by omega)
    (EM.gap _ _ _ le (by omega) (by omega)) u path (g.trans goal)
end EM
#print axioms EM.compress
