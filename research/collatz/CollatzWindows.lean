import CollatzTargets
import CollatzScaleMesh

/-! Scale-localized, synchronous first visits for paired Collatz blocks. -/
namespace CollatzWindows
open CollatzClockObstruction CollatzRefinement CollatzTargets

private theorem unit_pow_mul {y : ℕ} (hy : y%3≠0) (e : ℕ) : (2^e*y)%3≠0 := by
  intro h
  rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with h | h
  · exact (by decide : ¬3∣(2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow h)
  · exact hy (Nat.mod_eq_zero_of_dvd h)

/-- One reverse odd step with a fixed budget of halvings and any required
terminal residue. The affine error is at most 2^G, uniformly in y. -/
theorem inverse_digit (p v : ℕ) : let G := 2*3^(p+1)+v+4; ∀ y : ℕ, 0<y → y%3≠0 →
    ∃ d : ℕ, let z := 2^v+3^(p+1)*d
    ordinary^[G+1] z=y ∧ 3*z≤2^G*y ∧ 2^G*y≤3*z+2^G := by
  let P := 2*3^(p+1)
  let G := P+v+4
  change ∀ y : ℕ, 0<y → y%3≠0 → ∃ d : ℕ, let z := 2^v+3^(p+1)*d;
    ordinary^[G+1] z=y ∧ 3*z≤2^G*y ∧ 2^G*y≤3*z+2^G
  intro y hy hy3
  have hP : 0<P := by dsimp [P]; positivity
  have hlge : (2:ℕ)^P+3*2^v ≤ 2^G*y := by
    have hu : 2^G ≤ 2^G*y := by simpa using Nat.mul_le_mul_left (2^G) hy
    have h1 : (2:ℕ)^P≤2^(P+v) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (2:ℕ)^v≤2^(P+v) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      2^P+3*2^v ≤ 2^(P+v)+3*2^(P+v) := Nat.add_le_add h1 (Nat.mul_le_mul_left 3 h2)
      _ ≤ 2^G := by dsimp [G]; rw [pow_add (2:ℕ) (P+v) 4]; omega
      _ ≤ 2^G*y := hu
  let T := 2^G*y-3*2^v
  have ht : T+3*2^v=2^G*y := Nat.sub_add_cancel ((Nat.le_add_left _ _).trans hlge)
  have ht3 : T%3≠0 := by have := unit_pow_mul hy3 G; omega
  obtain ⟨e,_,w,hw⟩ := ternary_lift (p+1) 0 (T:ℤ) (by exact_mod_cast ht3)
  have hez : (2:ℤ)^e ≡ (T:ℤ) [ZMOD 3^(p+1+1)] := (Int.modEq_iff_add_fac.mpr ⟨w,hw⟩).symm
  have hen : (2:ℕ)^e ≡ T [MOD 3^(p+1+1)] := by
    unfold Int.ModEq at hez; unfold Nat.ModEq; exact_mod_cast hez
  let l := e%P
  have hl : l<P := Nat.mod_lt _ hP
  have hlg : l<G := by dsimp [G]; omega
  have hle : (2:ℕ)^l≤2^P := Nat.pow_le_pow_right (by decide) hl.le
  have hmod : 2^l ≡ T [MOD 3^(p+1+1)] := ((reduce_exp (p+1) e).symm).trans hen
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' (show 2^l≤T by omega)).mp hmod
  let z := 2^v+3^(p+1)*d
  have heq : 2^G*y=3*z+2^l := by
    have hs : T=2^l+3^(p+1+1)*d := by omega
    dsimp [z]; rw [←ht,hs,pow_succ (3:ℕ) (p+1)]; ring
  have splitpow : 2^G*y=2^l*(2^(G-l)*y) := by
    rw [←Nat.mul_assoc,←pow_add,show l+(G-l)=G by omega]
  have dvd : 2^l ∣ 3*z := by
    have HH : 2^l ∣ 3*z+2^l := by rw [←heq,splitpow]; exact dvd_mul_right _ _
    simpa using HH
  have hc : Nat.Coprime (2^l) 3 := (by decide : Nat.Coprime 2 3).pow_left l
  obtain ⟨s,hs⟩ := hc.dvd_of_dvd_mul_left dvd
  have eqs : 2^l*(3*s+1)=2^l*(2^(G-l)*y) := by rw [←splitpow,heq,hs]; ring
  have qs := Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^l) eqs
  obtain ⟨t,htt⟩ : ∃ t, G-l=t+1 := ⟨G-l-1,by omega⟩
  have h_even : 3*s+1=2*(2^t*y) := by rw [qs,htt,pow_succ]; ring
  have hodd : ¬Even s := by rintro ⟨i,hi⟩; omega
  have os : ordinary s=2^(G-l)*y := by simpa [ordinary,hodd] using qs
  refine ⟨d,?_,by change 3*z≤_; omega,?_⟩
  · change ordinary^[G+1] z=y
    rw [show G+1=(G-l)+(1+l) by omega,Function.iterate_add_apply,Function.iterate_add_apply,hs,
      target_down _ _ _ le_rfl]
    simp only [Nat.sub_self,pow_zero,one_mul,Function.iterate_one,os]
    simpa using target_down (G-l) (G-l) y le_rfl
  · change 2^G*y≤3*z+2^G
    have := Nat.pow_le_pow_right (n:=2) (by decide) hlg.le
    omega

private def Reaches (y b : ℕ) := ∃ t : ℕ, ordinary^[t] y=b

private theorem templates (j : ℕ) : ∀ b : ℕ, 0<b → b%3≠0 →
    ∃ y : ℕ, 0<y ∧ y%3≠0 ∧ ordinary^[10*j+j] y=b ∧
      3^j*y≤2^(10*j)*b ∧ 2^(10*j)*b≤3^j*y+2048^j := by
  induction j with
  | zero => exact fun b hb hu => ⟨b,hb,hu,rfl,by simp,by simp⟩
  | succ j ih =>
    intro b hb hu
    obtain ⟨y,hy,hyu,reach,lo,hi⟩ := ih b hb hu
    obtain ⟨d,hit,l,h⟩ := inverse_digit 0 0 y hy hyu
    change ordinary^[11] (1+3*d)=y at hit
    change 3*(1+3*d)≤2^10*y at l
    change 2^10*y≤3*(1+3*d)+2^10 at h
    refine ⟨1+3*d,by omega,by omega,?_,?_,?_⟩
    · rw [show 10*(j+1)+(j+1)=(10*j+j)+11 by omega,Function.iterate_add_apply,hit,reach]
    · rw [pow_succ,show 10*(j+1)=10+10*j by omega,pow_add]
      nlinarith only [Nat.mul_le_mul_left (3^j) l,Nat.mul_le_mul_left (2^10) lo]
    · rw [pow_succ,show 10*(j+1)=10+10*j by omega,pow_add,pow_succ (2048:ℕ)]
      have hp := Nat.pow_le_pow_left (by decide : 3≤2048) j
      nlinarith only [Nat.mul_le_mul_left (3^j) h,Nat.mul_le_mul_left (2^10) hi,hp]

private def digitBudget (p v : ℕ) := 2*3^(p+1)+v+4

private theorem terminal_template (p v j : ℕ) : ∀ A ≥ digitBudget p v+10*j, ∀ b : ℕ,
    0<b → b%3≠0 → ∃ d : ℕ, let z := 2^v+3^(p+1)*d
    ordinary^[A+(j+1)] z=b ∧ 3^(j+1)*z≤2^A*b ∧
    2^A*b≤3^(j+1)*z+2^(digitBudget p v)*2048^j+3^j*2^(digitBudget p v) := by
  let G := digitBudget p v
  let S := 10*j
  intro A hA b hb hu
  change G+S≤A at hA
  let c := 2^(A-(G+S))*b
  have hcb : ordinary^[A-(G+S)] c=b := by simpa [c] using target_down (A-(G+S)) (A-(G+S)) b le_rfl
  obtain ⟨y,hy,hyu,ht,lo,hi⟩ := templates j c (by dsimp [c]; positivity) (unit_pow_mul hu _)
  obtain ⟨d,hit,l,h⟩ := inverse_digit p v y hy hyu
  change ordinary^[G+1] (2^v+3^(p+1)*d)=y at hit
  change ordinary^[S+j] y=c at ht
  change 2^G*y≤3*(2^v+3^(p+1)*d)+2^G at h
  change 3*(2^v+3^(p+1)*d)≤2^G*y at l
  change 3^j*y≤2^S*c at lo
  change 2^S*c≤3^j*y+2048^j at hi
  have ha : 2^G*(2^S*c)=2^A*b := by
    dsimp [c]; rw [←Nat.mul_assoc,←Nat.mul_assoc,←pow_add,←pow_add,show G+S+(A-(G+S))=A by omega]
  refine ⟨d,?_,?_,?_⟩
  · rw [show A+(j+1)=(A-(G+S))+((S+j)+(G+1)) by omega,Function.iterate_add_apply,Function.iterate_add_apply,hit,ht,hcb]
  all_goals rw [←ha,pow_succ]
  · nlinarith only [Nat.mul_le_mul_left (3^j) l,Nat.mul_le_mul_left (2^G) lo]
  · nlinarith only [Nat.mul_le_mul_left (3^j) h,Nat.mul_le_mul_left (2^G) hi]


private theorem first_after_merge {n J z b : ℕ} (gt : 2^J*b<n)
    (hit : ordinary^[J] n=z) (reach : Reaches z b) :
    FirstAt b (J+Nat.find reach) n := by
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,hit]; exact Nat.find_spec reach
  · intro j hj he
    by_cases h : j≤J
    · have hsmall := before_lower j n
      rw [he] at hsmall
      have hh := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (n:=2) (by decide) h)
      omega
    · rw [show j=(j-J)+J by omega,Function.iterate_add_apply,hit] at he
      have hn := Nat.find_min' reach he
      omega

private def Block (k h a b n budget : ℕ) : Prop :=
  n ≡ a [MOD 2^h] ∧ n%3=2 ∧ ∃ t ≤ budget, ∀ i<k,
    FirstAt b t (n+i) ∧ FirstAt b t (6*(n+i)+1)

private def errorBudget (c j : ℕ) := c+c*(2^c*(2048^j+3^j)+c)

private theorem error_mono {c j J : ℕ} (hj : j≤J) : errorBudget c j≤errorBudget c J := by
  unfold errorBudget
  gcongr <;> decide

private theorem origin_templates (k h a : ℕ) :
    ∃ F : ℚ, 0<F ∧ ∃ H c : ℕ, F≤c ∧ H≤c ∧ ∀ j : ℕ, ∀ A ≥ c+10*j, ∀ b : ℕ,
    0<b → b%3≠0 → ∃ n : ℕ,
    (H*b<n → Block k h a b n (H+A+j+1)) ∧
    |(n:ℚ)-F*b*(2^A/3^j)|≤errorBudget c j := by
  obtain ⟨B,p,u,v,hB,hu,hu3,hclass,line⟩ := block_line k h a
  let R : ℚ := 2^B/3^p
  have hR : 0<R := by dsimp [R]; positivity
  have hR2 : R≤2^B := (div_le_iff₀ (by positivity : (0:ℚ)<3^p)).mpr (by
    simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℚ)≤3) (n:=p)) (show (0:ℚ)≤2^B by positivity))
  obtain ⟨f,hf⟩ := exists_nat_ge (R/3)
  let G := digitBudget p v
  let c := max f (max (2^(B+p)) (max G (max u (max (2^B) (2^v)))))
  have gf : G≤c := by simp [c]
  have uc : u≤c := by simp [c]
  have bc : 2^B≤c := by simp [c]
  have vc : 2^v≤c := by simp [c]
  refine ⟨R/3,by positivity,2^(B+p),c,hf.trans (by exact_mod_cast (show f≤c by simp [c])),
    by simp [c],fun j A hA b hb hbu => ?_⟩
  obtain ⟨d,clock,lo,hi⟩ := terminal_template p v j A (show G+10*j≤A by omega) b hb hbu
  rw [Nat.add_assoc] at hi
  let E := 2^G*2048^j+3^j*2^G
  have ec : u+2^B*(E+2^v)≤errorBudget c j := by
    have ecap : E≤2^c*(2048^j+3^j) := by
      dsimp [E]; rw [Nat.mul_add,Nat.mul_comm (3^j)]; gcongr <;> decide
    exact Nat.add_le_add uc (Nat.mul_le_mul bc (Nat.add_le_add ecap vc))
  let z := 2^v+3^(p+1)*d
  have reach : Reaches z b := ⟨_,clock⟩
  let n := u+2^B*(3*d)
  refine ⟨n,fun gt => ?_,?_⟩
  · have eq : n=u+2^h*(2^(B-h)*(3*d)) := by
      change u+2^B*(3*d)=_
      rw [← Nat.mul_assoc (2^h) (2^(B-h)) _,←pow_add,show h+(B-h)=B by omega]
    refine ⟨by rw [eq]; exact (by simp [Nat.ModEq] : u+2^h*(2^(B-h)*(3*d)) ≡ u [MOD 2^h]).trans hclass,
      ?_,B+p+Nat.find reach,?_,fun i hi => ?_⟩
    · have eq' : n=u+3*(2^B*d) := by dsimp [n]; ring
      rw [eq']; omega
    · have hmin := Nat.find_min' reach clock
      have hh := Nat.lt_two_pow_self (n:=B+p)
      omega
    · obtain ⟨l,r⟩ := line (3*d) i hi
      have eq' : 2^v+3^p*(3*d)=z := by dsimp [z]; ring
      rw [eq'] at l r
      exact ⟨first_after_merge (by omega) l reach,first_after_merge (by omega) r reach⟩
  · apply le_trans _ (show ((u+2^B*(E+2^v):ℕ):ℚ)≤errorBudget c j by exact_mod_cast ec)
    let W : ℚ := (2^A*b)/3^(j+1)
    have hden : 1≤(3:ℚ)^(j+1) := one_le_pow₀ (by norm_num)
    have zl : (z:ℚ)≤W := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [mul_comm]; exact_mod_cast lo
    have zh : W≤(z:ℚ)+E := by
      apply (div_le_iff₀ (by positivity)).mpr
      have H : (2:ℚ)^A*b≤3^(j+1)*(z:ℚ)+E := by exact_mod_cast hi
      nlinarith only [H,mul_le_mul_of_nonneg_right hden (Nat.cast_nonneg (α:=ℚ) E)]
    have nr : (n:ℚ)=(u:ℚ)+R*((z:ℚ)-2^v) := by
      dsimp [n,R,z]; push_cast; field_simp; ring
    have ideal : R/3*b*(2^A/3^j)=R*W := by dsimp [W]; rw [pow_succ]; ring
    rw [ideal,nr,abs_le]; push_cast
    have H := mul_le_mul_of_nonneg_right hR2 (show (0:ℚ)≤(E:ℚ)+2^v by positivity)
    constructor
    · nlinarith only [H,mul_le_mul_of_nonneg_left zh hR.le,Nat.cast_nonneg (α:=ℚ) u]
    · nlinarith only [mul_le_mul_of_nonneg_left zl hR.le,
        show (0:ℚ)≤R*2^v by positivity,show (0:ℚ)≤2^B*((E:ℚ)+2^v) by positivity]

/-- An explicit onset as a function of precision d. The shape constant c
depends only on the block length and the prescribed dyadic class. -/
def onset (c d : ℕ) : ℕ :=
  let N := 4*d+1
  let L := 2*3^N+1
  let J := 2*N*L
  c*(2^L+2^(c+10*J))+(4*d+1)*errorBudget c J+c+1

private theorem place (k h a d J S C L H : ℕ) (F Y₀ : ℚ) (hd : 0<d) (hF : 0<F)
    (hY₀ : 1≤Y₀) (hL : F*(Y₀+2^S)≤L)
    (mesh : ∀ Y : ℚ, Y₀≤Y → ∃ A j : ℕ, j≤J ∧ Y≤2^A/3^j ∧ ((2*d:ℕ):ℚ)*(2^A/3^j-Y)≤Y)
    (sample : ∀ j ≤ J, ∀ A ≥ S, ∀ b : ℕ, 0<b → b%3≠0 → ∃ n : ℕ,
      (H*b<n → Block k h a b n (H+A+j+1)) ∧ |(n:ℚ)-F*b*(2^A/3^j)|≤C) :
    ∃ D : ℕ, ∀ b : ℕ, 0<b → b%3≠0 → ∀ X : ℕ, (L+(4*d+1)*C+H+1)*b≤X →
    ∃ n t : ℕ, 0<n ∧ X≤n ∧ d*(n-X)≤X ∧ 2^t*b≤D*X ∧ n ≡ a [MOD 2^h] ∧ n%3=2 ∧
      ∀ i<k, FirstAt b t (n+i) ∧ FirstAt b t (6*(n+i)+1) := by
  let K := L+(4*d+1)*C+H+1
  obtain ⟨D,hD⟩ := exists_nat_ge ((2:ℚ)^(H+J+1)*3^J*4/F)
  refine ⟨D,fun b hb hu X hX => ?_⟩
  change K*b≤X at hX
  have xL : L*b≤X := (Nat.mul_le_mul_right b (show L≤K by dsimp [K]; omega)).trans hX
  have xC : (4*d+1)*C≤X := by
    have hh := Nat.mul_le_mul_left K (show 1≤b by omega)
    dsimp [K] at *; nlinarith only [hh,hX,Nat.zero_le L,Nat.zero_le H]
  have xH : H*b<X := (Nat.mul_lt_mul_of_pos_right (show H<K by dsimp [K]; omega) hb).trans_le hX
  let Y : ℚ := ((X:ℚ)+C)/(F*b)
  have fpos : 0<F*(b:ℚ) := mul_pos hF (by exact_mod_cast hb)
  have ylarge : Y₀+2^S≤Y := by
    apply (le_div_iff₀ fpos).mpr
    have hh := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℚ) b)
    have xx : (L:ℚ)*b≤X := by exact_mod_cast xL
    nlinarith only [hh,xx,Nat.cast_nonneg (α:=ℚ) C]
  obtain ⟨A,j,hj,low,high⟩ := mesh Y (by linarith [show (0:ℚ)≤2^S by positivity])
  have largeA : S≤A := by
    apply (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).le_iff_le.mp
    have hh := (le_div_iff₀ (by positivity : (0:ℚ)<3^j)).mp low
    have hh' := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℚ)≤3) (n:=j))
      (show 0≤Y by linarith [show (0:ℚ)≤2^S by positivity])
    linarith
  obtain ⟨n,ok,err⟩ := sample j hj A largeA b hb hu
  obtain ⟨el,eu⟩ := abs_le.mp err
  have eqY : F*b*Y=(X:ℚ)+C := by dsimp [Y]; field_simp
  have lower := mul_le_mul_of_nonneg_left low fpos.le
  rw [eqY] at lower
  have xn : X≤n := by exact_mod_cast (show (X:ℚ)≤n by linarith)
  have upper := mul_le_mul_of_nonneg_left high fpos.le
  push_cast at upper
  have upper' : (2*(d:ℚ))*(F*b*(2^A/3^j)-((X:ℚ)+C))≤(X:ℚ)+C := by
    rw [←eqY]; linarith only [upper]
  have xc : (4*(d:ℚ)+1)*C≤X := by exact_mod_cast xC
  have dn : (d:ℚ)*n≤d*X+X := by
    nlinarith only [upper',xc,mul_le_mul_of_nonneg_left eu (Nat.cast_nonneg (α:=ℚ) d)]
  have dn' : d*n≤d*X+X := by exact_mod_cast dn
  have gap : d*(n-X)≤X := by
    rw [← Nat.sub_add_cancel xn] at dn'; rw [Nat.mul_add] at dn'; omega
  obtain ⟨res,hu3,t,ht,all⟩ := ok (xH.trans_le xn)
  refine ⟨n,t,by omega,xn,gap,?_,res,hu3,all⟩
  let V : ℚ := F*b*(2^A/3^j)
  have cX : (C:ℚ)≤X := by
    nlinarith only [xc,show (0:ℚ)≤d*(C:ℚ) by positivity]
  have vX : V≤4*X := by
    have d1 : (1:ℚ)≤d := by exact_mod_cast hd
    by_contra! h
    have pos : 0≤V-((X:ℚ)+C) := by linarith
    have hh := mul_le_mul_of_nonneg_right d1 pos
    change 2*(d:ℚ)*(V-((X:ℚ)+C))≤(X:ℚ)+C at upper'
    nlinarith only [upper',hh,h,cX]
  have eql : F*((2:ℚ)^A*b)=V*3^j := by dsimp [V]; field_simp
  have vpos : 0≤V := by dsimp [V]; positivity
  have pow3 : (3:ℚ)^j≤3^J := pow_le_pow_right₀ (by norm_num) hj
  have cap : F*((2:ℚ)^A*b)≤4*X*3^J := by
    rw [eql]; exact mul_le_mul vX pow3 (by positivity) (by positivity)
  have pt : (2:ℚ)^t≤2^(H+J+1)*2^A := by
    rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have DD := (div_le_iff₀ hF).mp hD
  have lb := mul_le_mul_of_nonneg_right pt (show (0:ℚ)≤F*b by positivity)
  have ub := mul_le_mul_of_nonneg_left cap (show (0:ℚ)≤2^(H+J+1) by positivity)
  have top := mul_le_mul_of_nonneg_right DD (Nat.cast_nonneg (α:=ℚ) X)
  have Htime : F*((2:ℚ)^t*b)≤F*((D:ℚ)*X) := by linarith only [lb,ub,top]
  exact_mod_cast (le_of_mul_le_mul_left Htime hF)

/-- For every precision and dyadic origin class, every large enough scale X
contains a paired block with one common first visit to the prescribed target.
The onset is linear in the target, uniformly over positive targets prime to 3. -/
theorem effective_windows (k h a : ℕ) :
    ∃ c : ℕ, ∀ d : ℕ, 0<d → ∃ D : ℕ, ∀ b : ℕ, 0<b → b%3≠0 → ∀ X : ℕ, onset c d*b≤X →
    ∃ n t : ℕ, 0<n ∧ X≤n ∧ d*(n-X)≤X ∧ 2^t*b≤D*X ∧ n ≡ a [MOD 2^h] ∧ n%3=2 ∧
      ∀ i<k, FirstAt b t (n+i) ∧ FirstAt b t (6*(n+i)+1) := by
  obtain ⟨F,hF,H,c,hFc,hH,templates⟩ := origin_templates k h a
  refine ⟨c,fun d hd => ?_⟩
  let N := 4*d+1
  let W := 2*3^N+1
  let J := 2*N*W
  let Y₀ : ℚ := 2^W
  have hY₀ : 1≤Y₀ := one_le_pow₀ (by norm_num)
  have mesh : ∀ Y : ℚ, Y₀≤Y → ∃ A j : ℕ, j≤J ∧ Y≤2^A/3^j ∧ ((2*d:ℕ):ℚ)*(2^A/3^j-Y)≤Y := by
    simpa only [show 2*(2*d)+1=N by dsimp [N]; omega] using CollatzScaleMesh.explicit_mesh (2*d) (by omega)
  let S := c+10*J
  let C := errorBudget c J
  let L := c*(2^W+2^S)
  have hL : F*(Y₀+2^S)≤L := by
    dsimp [Y₀,L]; push_cast
    exact mul_le_mul_of_nonneg_right hFc (by positivity)
  obtain ⟨D,res⟩ := place k h a d J S C L H F Y₀ hd hF hY₀ hL mesh (by
    intro j hj A hA b hb hu
    obtain ⟨n,ok,err⟩ := templates j A (show c+10*j≤A by dsimp [S] at hA; omega) b hb hu
    exact ⟨n,ok,err.trans (by exact_mod_cast (error_mono (c:=c) hj))⟩)
  refine ⟨D,fun b hb hu X hx => res b hb hu X ((Nat.mul_le_mul_right b ?_).trans hx)⟩
  change L+(4*d+1)*C+H+1≤L+(4*d+1)*C+c+1
  gcongr

theorem relative_windows (k h a d : ℕ) (hd : 0<d) :
    ∃ K D : ℕ, ∀ b : ℕ, 0<b → b%3≠0 → ∀ X : ℕ, K*b≤X →
    ∃ n t : ℕ, 0<n ∧ X≤n ∧ d*(n-X)≤X ∧ 2^t*b≤D*X ∧ n ≡ a [MOD 2^h] ∧ n%3=2 ∧
      ∀ i<k, FirstAt b t (n+i) ∧ FirstAt b t (6*(n+i)+1) := by
  obtain ⟨c,all⟩ := effective_windows k h a
  obtain ⟨D,ok⟩ := all d hd
  exact ⟨onset c d,D,ok⟩

end CollatzWindows

#print axioms CollatzWindows.relative_windows

#print axioms CollatzWindows.effective_windows
