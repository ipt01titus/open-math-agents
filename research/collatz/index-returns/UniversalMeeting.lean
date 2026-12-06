import Std

namespace NinthStep

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else 3*x+1
def F : Nat → Nat → Nat
  | 0, x => x
  | s+1, x => T (F s x)

theorem compose (a b x : Nat) : F (a+b) x=F b (F a x) := by
  induction b with
  | zero => rfl
  | succ b ih => change T (F (a+b) x)=T (F b (F a x)); rw [ih]

def Meets (K n : Nat) : Prop := ∃ x t s, 0<x ∧ x<n ∧ t≤K ∧ s≤K ∧ F s x=F t n
end NinthStep

namespace EveryCell
open NinthStep

-- A whole family of paths: T^s(A*z+B) has the returned coefficient and constant.
def pair (s A B : Nat) : Option (Nat × Nat) :=
  match s with
  | 0 => some (A,B)
  | j+1 => do
    let (a,b) ← pair j A B
    if a%2≠0 then none
    else if b%2=0 then some (a/2,b/2) else some (3*a,3*b+1)

theorem sound (s A B a b z : Nat) (eq : pair s A B=some (a,b)) :
    F s (A*z+B)=a*z+b := by
  induction s generalizing a b with
  | zero => simp [pair] at eq; obtain ⟨rfl,rfl⟩ := eq; rfl
  | succ t ih =>
    cases prev : pair t A B with
    | none => simp [pair,prev] at eq
    | some p =>
      obtain ⟨u,v⟩ := p
      by_cases ue : u%2=0
      · by_cases ve : v%2=0
        · simp [pair,prev,ue,ve] at eq
          obtain ⟨rfl,rfl⟩ := eq
          have ud : u=2*(u/2) := by omega
          have vd : v=2*(v/2) := by omega
          have e : u*z+v=2*((u/2)*z+v/2) := calc
            _ = (2*(u/2))*z+2*(v/2) := by rw [←ud,←vd]
            _ = _ := by grind only
          simp [F,ih _ _ prev,e,T]
        · simp [pair,prev,ue,ve] at eq
          obtain ⟨rfl,rfl⟩ := eq
          have m : (u*z+v)%2≠0 := by rw [Nat.add_mod,Nat.mul_mod,ue]; simpa using ve
          simp [F,ih _ _ prev,T,m]; grind only
      · simp [pair,prev,ue] at eq

end EveryCell

namespace UniversalMeeting
open NinthStep

def family (k : Nat) := 50815+2^85*3^63*k
def anchor (k : Nat) := 25463+3^116*k
def source (k : Nat) := 47687+(2^12*3^109)*k
def period (h : Nat) := 2*3^h

theorem affine (k : Nat) : F 138 (family k)=anchor k := by
  have b := EveryCell.sound 138 (2^85) 50815 (3^53) 25463 (3^63*k) (by decide +kernel)
  change F 138 (50815+(2^85*3^63)*k)=25463+3^116*k
  rw [Nat.mul_assoc,Nat.add_comm 50815,b,Nat.add_comm 25463]
  rw [←Nat.mul_assoc,←Nat.pow_add]

theorem sizes (k : Nat) : anchor k<source k ∧ source k<family k ∧ family k<2*anchor k := by
  have a := Nat.mul_le_mul_right k (by decide +kernel : 3^116≤2^12*3^109)
  have b := Nat.mul_le_mul_right k (by decide +kernel : 2^12*3^109≤2^85*3^63)
  have c := Nat.mul_le_mul_right k (by decide +kernel : 2^85*3^63≤2*3^116)
  dsimp [family,anchor,source]; rw [Nat.mul_add,←Nat.mul_assoc]; omega

/-- 2^(2*3^h) is 1+3^(h+1)*c, where c is 1 modulo 3. -/
theorem period_digit (h : Nat) : ∃ c, c%3=1 ∧ 2^(period h)=1+3^(h+1)*c := by
  induction h with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ h ih =>
    obtain ⟨c,unit,old⟩ := ih
    let d := 3^h*c
    have old' : 2^(period h)=1+3*d := by
      rw [old,Nat.pow_succ]; dsimp [d]; grind only
    have ex : period (h+1)=period h*3 := by simp [period,Nat.pow_succ,Nat.mul_assoc]
    refine ⟨c*(1+3*d+3*d*d),?_,?_⟩
    · have a : 1+3*d+3*d*d=3*(d+d*d)+1 := by grind only
      rw [a,Nat.mul_mod,unit,Nat.mul_add_mod_self_left]
    · rw [ex,Nat.pow_mul,old',Nat.pow_succ 3 (h+1),Nat.pow_succ 3 h]
      dsimp [d]; grind only [Nat.pow_succ]

private theorem turn (m c x : Nat) (mp : 0<m) (mc : m%3=0) (unit : c%3=1) :
    let y := (1+m*c)*x
    y%m=x%m ∧ y%3=x%3 ∧ y/m%3=(x/m+x)%3 := by
  have eq : (1+m*c)*x=m*(c*x)+x := by grind only
  simp only [eq,Nat.mul_add_mod_self_left,Nat.mul_add_div mp]
  refine ⟨trivial,?_,?_⟩
  · rw [Nat.add_mod,Nat.mul_mod,mc]; simp
  · rw [Nat.add_mod,Nat.mul_mod,unit,Nat.add_mod (x/m) x]; simp [Nat.add_comm]

/-- At each ternary digit exactly one of three candidate lifts works. -/
theorem powers_cover (h x y : Nat) (xu : x%3≠0) (yu : y%3≠0) :
    ∃ e, e<period h ∧ (2^e*x)%(3^(h+1))=y%(3^(h+1)) := by
  induction h with
  | zero =>
    by_cases same : x%3=y%3
    · exact ⟨0,by decide,by simpa using same⟩
    · exact ⟨1,by decide,by simp; omega⟩
  | succ h ih =>
    obtain ⟨e,cap,base⟩ := ih
    obtain ⟨c,cu,pow⟩ := period_digit h
    let m := 3^(h+1)
    let L := period h
    let a := 2^e*x
    let b := (1+m*c)*a
    let f := (1+m*c)*b
    have mp : 0<m := Nat.pow_pos (by decide)
    have mc : m%3=0 := by dsimp [m]; rw [Nat.pow_succ,Nat.mul_mod]; simp
    have au : a%3≠0 := by
      have three : 3∣m := Nat.dvd_iff_mod_eq_zero.mpr mc
      change a%m=y%m at base
      have eq := congrArg (fun z=>z%3) base
      simpa [Nat.mod_mod_of_dvd _ three,yu] using (show (a%m)%3≠0 by rw [eq,Nat.mod_mod_of_dvd _ three]; exact yu)
    have tb := turn m c a mp mc cu
    have tf := turn m c b mp mc cu
    change b%m=a%m ∧ b%3=a%3 ∧ b/m%3=(a/m+a)%3 at tb
    change f%m=b%m ∧ f%3=b%3 ∧ f/m%3=(b/m+b)%3 at tf
    have d1 : b/m%3=(a/m%3+a%3)%3 := by rw [tb.2.2,Nat.add_mod]
    have d2 : f/m%3=(b/m%3+a%3)%3 := by rw [tf.2.2,Nat.add_mod,tb.2.1]
    have pigeon (i j k v d : Nat) (ai : i<3) (vi : v<3) (di : d=1 ∨ d=2)
        (eq1 : j=(i+d)%3) (eq2 : k=(j+d)%3) : i=v ∨ j=v ∨ k=v := by
      have ii : i=0 ∨ i=1 ∨ i=2 := by omega
      have vv : v=0 ∨ v=1 ∨ v=2 := by omega
      rcases di with h|h <;> rcases ii with he|he|he <;> rcases vv with hv|hv|hv <;>
        simp_all
    have digits := pigeon (a/m%3) (b/m%3) (f/m%3) (y/m%3) (a%3)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega) d1 d2
    have ext (z : Nat) (mod0 : z%m=y%m) (mod1 : z/m%3=y/m%3) : z%(m*3)=y%(m*3) := by
      rw [Nat.mod_mul,Nat.mod_mul,mod0,mod1]
    have cap' : period (h+1)=L*3 := by dsimp [L,period]; rw [Nat.pow_succ]; omega
    change e<L at cap
    have eb : 2^(L+e)*x=b := by dsimp [b,a,L,m]; rw [Nat.pow_add,pow,Nat.mul_assoc]
    have ef : 2^(L+(L+e))*x=f := by dsimp [f]; rw [Nat.pow_add,Nat.mul_assoc,eb]; exact congrArg (·*b) pow
    rw [cap',Nat.pow_succ 3 (h+1)]
    rcases digits with p|p|p
    · exact ⟨e,by omega,ext a base p⟩
    · exact ⟨L+e,by omega,eb ▸ ext b (tb.1.trans base) p⟩
    · exact ⟨L+(L+e),by omega,ef ▸ ext f (tf.1.trans (tb.1.trans base)) p⟩

theorem halves (e y : Nat) : F e (2^e*y)=y := by
  induction e with
  | zero => simp [F]
  | succ e ih =>
    rw [show e+1=1+e by omega,compose,show 2^(1+e)*y=2*(2^e*y) by rw [Nat.pow_add]; simp [Nat.mul_assoc]]
    simpa [F,T] using ih

/-- From every positive 3-adic unit a member of the 127-step family reaches
the given value itself. The starting index generally increases. -/
theorem unit_cover (y : Nat) (unit : y%3≠0) : ∃ k e,
    e<period 115+15 ∧ anchor k=2^e*y ∧ F (138+e) (family k)=y ∧ y<source k := by
  have yp : 0<y := by omega
  have uu : (2^15*y)%3≠0 := by rw [Nat.mul_mod]; omega
  obtain ⟨e,cap,eq⟩ := powers_cover 115 (2^15*y) 25463 uu (by decide)
  let v := 2^(e+15)*y
  have vm : v%(3^116)=25463 := by
    change (2^(e+15)*y)%(3^116)=25463
    rw [Nat.pow_add,Nat.mul_assoc]; exact eq
  let k := v/(3^116)
  have de : anchor k=v := by
    dsimp [anchor,k]; rw [Nat.add_comm,←vm,Nat.div_add_mod]
  have low := Nat.le_trans (show y≤1*y by simp)
    (Nat.mul_le_mul_right y (show 1≤2^(e+15) by exact Nat.pow_pos (by decide)))
  have ht : F (138+(e+15)) (family k)=y := by rw [compose,affine,de]; exact halves _ _
  exact ⟨k,e+15,by omega,de,ht,Nat.lt_of_le_of_lt (by rwa [de]) (sizes k).1⟩

theorem decomposition (n : Nat) (np : 0<n) : ∃ d u, n=2^d*u ∧ u%2=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases odd : n%2=1
    · exact ⟨0,n,by simp,odd⟩
    · have h : n/2<n := by omega
      obtain ⟨d,u,rep,uo⟩ := ih (n/2) h (by omega)
      have half : n=2*(n/2) := by omega
      exact ⟨d+1,u,by rw [half,rep,Nat.pow_succ]; ac_rfl,uo⟩

private theorem unit_invariant {n : Nat} (nu : n%3≠0) (t : Nat) : F t n%3≠0 := by
  induction t with
  | zero => exact nu
  | succ t ih =>
    by_cases ev : F t n%2=0
    · have div : F t n=2*(F t n/2) := by omega
      simp only [F,T,if_pos ev]
      intro h; apply ih
      conv => lhs; rw [div,Nat.mul_mod,h]
    · simp [F,T,ev]

def firstUnit (n d : Nat) := if n%3=0 then d+1 else 0

/-- Optimal target time for every given n, with an explicit uniform bound on
the family member's time. The comparison is with the family as a whole. -/
theorem first_contact (n d u : Nat) (rep : n=2^d*u) (odd : u%2=1) :
    let t := firstUnit n d
    (∃ k s, s<period 115+153 ∧ F s (family k)=F t n) ∧
    (∀ i, i<t → ∀ k s, F i n≠F s (family k)) := by
  dsimp only
  by_cases tr : n%3=0
  · have ou : u%3=0 := by
      by_cases good : u%3=0
      · exact good
      · have all (i : Nat) : 2^i%3=1 ∨ 2^i%3=2 := by
          induction i with
          | zero => simp
          | succ i ih => rw [Nat.pow_succ,Nat.mul_mod]; rcases ih with g|g <;> simp [g]
        have h := all d
        rw [rep,Nat.mul_mod] at tr
        rcases h with g|g <;> rw [g] at tr <;> omega
    have step : F (d+1) n=3*u+1 := by rw [F,rep,halves]; simp [T,odd]
    rw [firstUnit,if_pos tr,step]
    obtain ⟨k,e,cap,_,hit,_⟩ := unit_cover (3*u+1) (by omega)
    refine ⟨⟨k,138+e,by omega,hit⟩,?_⟩
    intro i hi k s eq
    have same : F i n=2^(d-i)*u := by
      have form : n=2^i*(2^(d-i)*u) := by rw [rep,←Nat.mul_assoc,←Nat.pow_add,show i+(d-i)=d by omega]
      rw [form,halves]
    have no : F i n%3=0 := by rw [same,Nat.mul_mod,ou]; simp
    have yes : family k%3≠0 := by
      change (50815+(2^85*3^63)*k)%3≠0; rw [Nat.add_mod,Nat.mul_mod]; simp
    exact unit_invariant yes s (eq ▸ no)
  · rw [firstUnit,if_neg tr]
    obtain ⟨k,e,cap,_,hit,_⟩ := unit_cover n tr
    exact ⟨⟨k,138+e,by omega,hit⟩,by intro i hi; omega⟩

def IndexDrops (k : Nat) := ∃ j t s, j<k ∧ F t (family k)=F s (family j)

set_option maxRecDepth 8192 in
theorem seed_finishes : F 277 (family 0)=1 := by decide +kernel

/-- An exact sufficient-and-necessary reduction to *smaller family indices*. -/
theorem characterization :
    (∀ n, 0<n → ∃ t, F t n=1) ↔ (∀ k, 0<k → IndexDrops k) := by
  constructor
  · intro all k kp
    obtain ⟨t,hit⟩ := all (family k) (by dsimp [family]; omega)
    exact ⟨0,t,277,kp,hit.trans seed_finishes.symm⟩
  · intro down
    have reach (k : Nat) : ∃ t, F t (family k)=1 := by
      induction k using Nat.strongRecOn with
      | ind k ih =>
        by_cases z : k=0
        · exact ⟨277,z ▸ seed_finishes⟩
        · obtain ⟨j,t,s,jk,hit⟩ := down k (by omega)
          obtain ⟨a,one⟩ := ih j jk
          by_cases sa : s≤a
          · refine ⟨t+(a-s),?_⟩
            rw [compose,hit,←compose,show s+(a-s)=a by omega,one]
          · have cyc : ∀ b : Nat, ∃ d, F (b+d) 1=1 := by
              intro b
              have per : ∀ c : Nat, F (3*c) 1=1 := by
                intro c; induction c with
                | zero => rfl
                | succ c ih => rw [Nat.mul_succ,compose,ih]; decide
              exact ⟨3*b-b,by rw [show b+(3*b-b)=3*b by omega,per]⟩
            obtain ⟨d,q⟩ := cyc (s-a)
            refine ⟨t+d,?_⟩
            rw [compose,hit,show s=a+(s-a) by omega,compose,one,←compose,q]
    intro n np
    obtain ⟨d,u,rep,od⟩ := decomposition n np
    obtain ⟨k,s,_,mt⟩ := (first_contact n d u rep od).1
    obtain ⟨c,hit⟩ := reach k
    -- Choose a visit to 1 after the known time s on this family orbit.
    have per (i : Nat) : F (3*i) 1=1 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Nat.mul_succ,compose,ih]; decide
    have more : F (c+3*s) (family k)=1 := by rw [compose,hit,per]
    refine ⟨firstUnit n d+(c+3*s-s),?_⟩
    rw [compose,←mt,←compose,show s+(c+3*s-s)=c+3*s by omega,more]

#print axioms first_contact
#print axioms characterization
end UniversalMeeting
