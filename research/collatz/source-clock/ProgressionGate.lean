import IndexWords

namespace ProgressionGate
open IndexWords UniversalMeeting NinthStep

theorem add_even_lane (x w : Nat) : S (x+2*w)=S x+3^(x%2)*w := by
  have mod' : (x+2*w)%2=x%2 := by omega
  by_cases ev : x%2=0
  · simp only [S,mod',ev,if_true,Nat.pow_zero,Nat.one_mul]; omega
  · have odd : x%2=1 := by omega
    simp [S,mod',odd]; omega

theorem lift (a x z : Nat) :
    odds a (x+2^a*z)=odds a x ∧
    walk a (x+2^a*z)=walk a x+3^(odds a x)*z := by
  induction a generalizing x z with
  | zero => simp [odds,walk]
  | succ a ih =>
    have eq : x+2^(a+1)*z=x+2*(2^a*z) := by rw [Nat.pow_succ]; ac_rfl
    have parity : (x+2*(2^a*z))%2=x%2 := by omega
    have assoc : 3^(x%2)*(2^a*z)=2^a*(3^(x%2)*z) := by ac_rfl
    obtain ⟨h1,h2⟩ := ih (S x) (3^(x%2)*z)
    rw [eq]; simp only [odds,walk,parity,add_even_lane,assoc,h1,h2]
    rw [Nat.pow_add,Nat.mul_assoc]; simp

theorem divisibility_lane (h b a : Nat) (oa : a%2=1) :
    ∃ q u, q<2^h ∧ b+a*q=2^h*u := by
  induction h with
  | zero => exact ⟨0,b,by decide,by simp⟩
  | succ h ih =>
    obtain ⟨q,u,cap,eq⟩ := ih
    by_cases ev : u%2=0
    · refine ⟨q,u/2,by rw [Nat.pow_succ]; omega,?_⟩
      rw [eq,Nat.pow_succ,Nat.mul_assoc,show 2*(u/2)=u by omega]
    · refine ⟨q+2^h,(u+a)/2,by rw [Nat.pow_succ]; omega,?_⟩
      rw [Nat.mul_add,←Nat.add_assoc,eq,Nat.mul_comm a (2^h),←Nat.mul_add,
        Nat.pow_succ,Nat.mul_assoc,show 2*((u+a)/2)=u+a by omega]

theorem double_bound (a x : Nat) : walk a x≤2^a*x := by
  induction a generalizing x with
  | zero => simp [walk]
  | succ a ih =>
    have step : S x≤2*x := by unfold S; split <;> omega
    exact Nat.le_trans (ih (S x)) (by simpa [Nat.pow_succ,Nat.mul_assoc] using Nat.mul_le_mul_left (2^a) step)

def M := 3^116
def v := 25463

private theorem power_unit (h : Nat) : 2^h%3≠0 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ,Nat.mul_mod]; omega

private theorem same_mod {a b : Nat} (eq : a%M=b%M) (w : Nat) :
    (w*a)%M=(w*b)%M := by rw [Nat.mul_mod,eq,←Nat.mul_mod]

private theorem cancel_two (h a b : Nat) (eq : (2^h*a)%M=(2^h*b)%M) : a%M=b%M := by
  obtain ⟨e,_,inv⟩ := powers_cover 115 (2^h) 1 (power_unit h) (by decide)
  have inv' : (2^e*2^h)%M=1 := inv
  have big := same_mod eq (2^e)
  have cancel (w : Nat) : ((2^e*2^h)*w)%M=w%M := by
    rw [Nat.mul_mod,inv',Nat.one_mul,Nat.mod_mod]
  simpa only [←Nat.mul_assoc,cancel] using big

/-- In every prescribed class r modulo 2^a*d (d odd), further explicit
binary digits force arrival at the 138th value of a smaller family member.
The same two ordinary clocks work on the entire resulting progression. -/
theorem gate (a r d : Nat) (odd : d%2=1) :
    let p := odds a (anchor r)
    ∃ h q l0, a<h ∧ h<a+1+P ∧ q<2^h ∧ ∀ z : Nat,
      let k := r+2^a*d*(q+2^h*z)
      let l := l0+3^p*d*z
      l<k ∧ F (138+(a+p)+h) (family k)=F 138 (family l) := by
  let p := odds a (anchor r)
  let b := walk a (anchor r)
  let c := 3^p*d
  have u : (2^(a+1)*v)%3≠0 := by
    rw [Nat.mul_mod]; have z := power_unit (a+1); change _*(25463%3)%3≠0; omega
  obtain ⟨e,ec,res⟩ := powers_cover 115 (2^(a+1)*v) b u (preserves a _ (anchor_unit r))
  let h := e+(a+1)
  have phase : (2^h*v)%M=b%M := by
    change (2^e*(2^(a+1)*v))%M=b%M at res
    rw [show 2^h*v=2^e*(2^(a+1)*v) by dsimp [h]; rw [Nat.pow_add,Nat.mul_assoc]]; exact res
  have oc : (M*c)%2=1 := by simp [M,c,Nat.mul_mod,Nat.pow_mod,odd]
  obtain ⟨q,y,cq,eq⟩ := divisibility_lane h b (M*c) oc
  have nominal : (2^h*y)%M=b%M := by
    rw [←eq,show b+M*c*q=M*(c*q)+b by ac_rfl,Nat.mul_add_mod_self_left]
  have rem : y%M=v := cancel_two h y v (nominal.trans phase.symm)
  let l0 := y/M
  have val : anchor l0=y := by
    change v+M*(y/M)=y; rw [Nat.add_comm,←rem,Nat.div_add_mod]
  refine ⟨h,q,l0,by dsimp [h]; omega,by dsimp [h,P] at *; omega,cq,?_⟩
  intro z
  let k := r+2^a*d*(q+2^h*z)
  let l := l0+c*z
  have xx : anchor k=anchor r+2^a*(M*(d*(q+2^h*z))) := by
    change v+M*(r+2^a*d*(q+2^h*z))=v+M*r+2^a*(M*(d*(q+2^h*z)))
    grind only
  obtain ⟨op,ep⟩ := lift a (anchor r) (M*(d*(q+2^h*z)))
  rw [←xx] at op ep
  have path : walk a (anchor k)=2^h*anchor l := calc
    _ = b+3^p*(M*(d*(q+2^h*z))) := ep
    _ = (b+M*c*q)+2^h*(M*(c*z)) := by dsimp [c]; grind only
    _ = 2^h*(y+M*(c*z)) := by rw [eq]; grind only
    _ = _ := by rw [←val]; unfold anchor; dsimp only [l,M]; grind only
  have lk : l<k := by
    by_cases yes : l<k
    · exact yes
    have monot := Nat.mul_le_mul_left M (show k≤l by omega)
    have big : anchor k≤anchor l := Nat.add_le_add_left monot v
    have pos : 0<anchor k := by unfold anchor; omega
    have higher := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1<2) (by dsimp [h]; omega : a<h)) pos
    have low := double_bound a (anchor k)
    rw [path] at low
    have larger := Nat.mul_le_mul_left (2^h) big
    omega
  refine ⟨lk,?_⟩
  change F (138+(a+p)+h) (family k)=F 138 (family l)
  change odds a (anchor k)=p at op
  rw [compose (138+(a+p)) h,compose 138 (a+p),affine,←op,ordinary,path,halves,affine]

#print axioms gate
end ProgressionGate
