import CollatzSecondClimb

/-! Uniform bounded gaps in the EXPONENT along every odd cofactor, for
arbitrarily long blocks admitting a much smaller common source. -/
namespace CollatzLeastClimb
open CollatzClockObstruction CollatzRefinement CollatzTargets

def seed (k : ℕ) (m : ℤ) := 2^k*m-1

/-- An odd coefficient moves through every binary lift when its exponent
is varied in steps 6*2^g. At precision t, less than 2^t steps suffice. -/
private theorem fill (g t : ℕ) (b w : ℤ) (odd : b%2=1) :
    ∃ z : ℕ, z<2^t ∧ ∃ v : ℤ,
      b*729^(2^g*z)=b+2^(g+3)*w+2^(g+3+t)*v := by
  induction t with
  | zero => exact ⟨0,by decide,-w,by simp⟩
  | succ t ih =>
    obtain ⟨z,hz,v,hv⟩ := ih
    by_cases h : v%2=0
    · refine ⟨z,by rw [pow_succ]; omega,v/2,?_⟩
      rw [hv,show g+3+(t+1)=(g+3+t)+1 by omega,pow_succ (2:ℤ) (g+3+t),mul_assoc _ 2 (v/2),show 2*(v/2)=v by omega]
    · obtain ⟨a,ha,hh⟩ := full_period (g+t)
      let y := b*729^(2^g*z)
      have unit : y%2=1 := by
        dsimp [y]; rw [Int.mul_emod,odd]
        have e : (729:ℤ)^(2^g*z)%2=1 := by
          have eq := (show (729:ℤ)≡1 [ZMOD 2] by decide).pow (2^g*z)
          simpa [Int.ModEq] using eq
        rw [e]; decide
      have ya : (y*a)%2=1 := by rw [Int.mul_emod,unit,ha]; decide
      have even : 2*((v+y*a)/2)=v+y*a := by omega
      refine ⟨z+2^t,by rw [pow_succ]; omega,(v+y*a)/2,?_⟩
      rw [Nat.mul_add,pow_add,←pow_add (2:ℕ),hh,show g+t+3=g+3+t by omega]
      have hy : y=b+2^(g+3)*w+2^(g+3+t)*v := hv
      calc
        _ = y+(2:ℤ)^(g+3+t)*(y*a) := by dsimp [y]; ring
        _ = b+2^(g+3)*w+2^(g+3+t)*(v+y*a) := by linarith only [hy]
        _ = _ := by rw [show g+3+(t+1)=(g+3+t)+1 by omega,pow_succ (2:ℤ) (g+3+t),mul_assoc _ 2 _,even]

private theorem peak_bound (B k : ℕ) (m : ℤ) (hm : 1≤m) (hk : 2*B+2≤k) :
    2^B*seed k m≤3^k*m-1 := by
  have kk : 2^B*(2:ℤ)^k≤3^k := by
    obtain ⟨s,hs⟩ : ∃s : ℕ, k=2*B+s := ⟨k-2*B,by omega⟩
    rw [hs,pow_add,pow_add (3:ℤ),pow_mul,pow_mul]
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℤ)≤8) (by norm_num : (8:ℤ)≤9) B
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℤ)≤2) (by norm_num : (2:ℤ)≤3) s
    have hh := mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [show (8:ℤ)^B=2^B*(2^2)^B by rw [←mul_pow]; norm_num] at hh
    simpa only [show (9:ℤ)=3^2 by decide,mul_assoc] using hh
  have h := mul_le_mul_of_nonneg_right kk (by omega : 0≤m)
  have hp : (1:ℤ)≤2^B := one_le_pow₀ (by norm_num)
  dsimp [seed]; linarith only [h,hp]

private theorem half_bound (j : ℕ) (x : ℤ) (hx : 0≤x) : x≤2^j*orbit j x := by
  induction j generalizing x with
  | zero => simp [orbit]
  | succ j ih =>
    have h : x≤2*step x := by unfold step; split <;> omega
    have nh : 0≤step x := by unfold step; split <;> omega
    have hh := ih (step x) nh
    rw [orbit,pow_succ]; linarith only [h,hh]

/-- At every time through the post-climb meeting, the original trajectory
is still at least as large as its starting value. -/
theorem before_descent (k B i : ℕ) (m : ℤ) (hm : 1≤m) (hk : 2*B+2≤k)
    (hi : i≤k+B) : seed k m≤orbit i (seed k m) := by
  by_cases hy : i≤k
  · have eq : seed k m=2^i*(2^(k-i)*m)-1 := by
      dsimp [seed]; rw [←mul_assoc,←pow_add,show i+(k-i)=k by omega]
    rw [eq,odd_run]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℤ)≤2) (by norm_num : (2:ℤ)≤3) i
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right h (by positivity)) _
  · let j := i-k
    have hJ : j≤B := by dsimp [j]; omega
    rw [show i=k+j by dsimp [j]; omega,orbit_add]
    change _≤orbit j (orbit k (2^k*m-1))
    rw [odd_run]
    have hb := peak_bound B k m hm hk
    have hp : (0:ℤ)≤3^k*m-1 := by
      have h := one_le_pow₀ (by norm_num : (1:ℤ)≤3) (n:=k)
      nlinarith only [mul_le_mul h hm (by norm_num) (by positivity)]
    have hf := half_bound j _ hp
    have pp := pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) hJ
    have sn : 0≤seed k m := by
      dsimp [seed]; have H := mul_le_mul (one_le_pow₀ (by norm_num : (1:ℤ)≤2) (n:=k)) hm (by norm_num) (by positivity); linarith
    have H := mul_le_mul_of_nonneg_right pp sn
    exact le_of_mul_le_mul_left ((H.trans hb).trans hf) (show (0:ℤ)<2^j by positivity)

/-- P is uniform in the cofactor and the position F. In each such
exponent interval, a whole consecutive run has a common forward point.
Each ray stays at or above its own start up to that point. -/
theorem exponent_blocks (R g : ℕ) : ∃ P : ℕ, ∀ m : ℕ, m%2=1 → ∀ F : ℕ,
    ∃ K B : ℕ, F≤K ∧ K≤F+P ∧ K≡F [MOD 2^g] ∧ B≤P ∧ 2*B+2≤K ∧
      ∀ s≤R, orbit (K+s+B) (seed (K+s) m)=orbit (K+B) (seed K m) ∧
        ∀ i≤K+s+B, seed (K+s) m≤orbit i (seed (K+s) m) := by
  classical
  let h := g+3
  let fs : List (ℕ × ℤ) := (List.range (R+1)).map (fun s => (s,(3:ℤ)^s-1))
  let M := (2:ℕ)^h
  have cyl (u : Fin M) := finite_affine_prefix fs h (u.val:ℤ)
  choose depth residue fits using cyl
  let T := Finset.univ.sup depth
  let Bmax := h+T
  let shift := 2^g*(2*Bmax+2)
  let P := shift+6*2^g*2^T+Bmax
  refine ⟨P,fun m hm F => ?_⟩
  let f := F+shift
  let b : ℤ := 3^f*(m:ℤ)
  have odd : b%2=1 := by
    have e := (show (3:ℤ)≡1 [ZMOD 2] by decide).pow f
    have e' : (3:ℤ)^f%2=1 := by simpa [Int.ModEq] using e
    dsimp [b]; rw [Int.mul_emod,e',show (m:ℤ)%2=1 by exact_mod_cast hm]; decide
  have hM : (0:ℤ)<2^h := by positivity
  let a := (b-1)%2^h
  let u : Fin M := ⟨a.toNat,by
    have ha := Int.emod_lt_of_pos (b-1) hM
    have ap := Int.emod_nonneg (b-1) hM.ne'
    change a.toNat<2^h
    have ac : (a.toNat:ℤ)=a := Int.toNat_of_nonneg ap
    exact_mod_cast (show (a.toNat:ℤ)<(2:ℤ)^h by rw [ac]; exact ha)⟩
  have ua : (u.val:ℤ)=a := Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')
  let t := depth u
  let B := h+t
  have tT : t≤T := Finset.le_sup (f:=depth) (Finset.mem_univ u)
  have eqb : b-1=(u.val:ℤ)+2^h*((b-1)/2^h) := by rw [ua]; exact (Int.emod_add_mul_ediv _ _).symm
  obtain ⟨z,hz,v,hv⟩ := fill g t b (residue u-(b-1)/2^h) odd
  let K := f+6*2^g*z
  have kfac : (3:ℤ)^K*(m:ℤ)=b*729^(2^g*z) := by
    dsimp [K,b]; rw [pow_add,show 6*2^g*z=6*(2^g*z) by ring,pow_mul]; norm_num; ring
  have bk : 2*B+2≤K := by
    have hh := Nat.mul_le_mul_right (2*Bmax+2) (show 1≤2^g by exact Nat.one_le_two_pow)
    dsimp [K,f,shift,B,Bmax] at *; omega
  have eqseed : (3:ℤ)^K*(m:ℤ)-1=(u.val:ℤ)+2^h*(residue u+2^t*v) := by
    rw [kfac,hv]
    change b+2^h*(residue u-(b-1)/2^h)+2^(h+t)*v-1=_
    rw [pow_add (2:ℤ) h t]; linarith only [eqb]
  have zT : z≤2^T := hz.le.trans (Nat.pow_le_pow_right (by decide) tT)
  refine ⟨K,B,by dsimp [K,f]; omega,?_,?_,by dsimp [B,P,Bmax]; omega,bk,fun s hs => ?_⟩
  · have hh := Nat.mul_le_mul_left (6*2^g) zT
    dsimp [K,P,f]; omega
  · have eq : K=F+2^g*((2*Bmax+2)+6*z) := by dsimp [K,f,shift]; ring
    rw [eq]; simp [Nat.ModEq]
  · have mem : (s,(3:ℤ)^s-1)∈fs := List.mem_map.mpr ⟨s,List.mem_range.mpr (by omega),rfl⟩
    have e := (fits u v _ mem).symm
    rw [←eqseed] at e
    refine ⟨?_,fun i hi => before_descent (K+s) B i m (by exact_mod_cast (show 1≤m by omega)) (by omega) hi⟩
    dsimp [seed]; rw [orbit_add (K+s) B,orbit_add K B,odd_run,odd_run]
    have alg : (3:ℤ)^(K+s)*(m:ℤ)-1=3^s*(3^K*(m:ℤ)-1)+(3^s-1) := by rw [pow_add]; ring
    rw [alg]; exact e

def IsLeastFailure (n : ℕ) : Prop :=
  0<n ∧ ¬Good n ∧ ∀ x : ℕ, 0<x → x<n → Good x

theorem smaller_meeting {n x i j : ℕ} (hx : 0<x) (hn : x<n)
    (meet : orbit i (n:ℤ)=orbit j (x:ℤ)) : ¬IsLeastFailure n := by
  rintro ⟨_,bad,minimal⟩
  have eq : ordinary^[i+odds i n] n=ordinary^[j+odds j x] x := by
    exact_mod_cast ((ordinary_clock i n).trans meet).trans (ordinary_clock j x).symm
  obtain ⟨s,hs⟩ := good_after (j+odds j x) rfl (minimal x hx hn)
  exact bad ⟨s+(i+odds i n),by rw [Function.iterate_add_apply,eq,hs]⟩

def start (k m : ℕ) := 2^k*m-1

theorem start_cast {k m : ℕ} (hm : 0<m) : (start k m:ℤ)=seed k m := by
  dsimp [start,seed]
  have h : 0<(2:ℕ)^k*m := by positivity
  rw [Nat.cast_sub h]; push_cast; rfl

theorem strict_seed {k r m : ℕ} (hr : 0<r) (hm : 0<m) :
    start k m < start (k+r) m := by
  have h := Nat.mul_lt_mul_of_pos_right (show (2:ℕ)^k<2^(k+r) from
    pow_lt_pow_right₀ (by decide) (by omega)) hm
  have pos : 0<(2:ℕ)^k*m := by positivity
  dsimp [start]; omega

/-- Each of the R higher exponents is ruled out as the least positive
counterexample, using the same smaller starting number for all of them. -/
theorem excluded_exponent_runs (R g : ℕ) : ∃ P : ℕ, ∀ m : ℕ, m%2=1 → ∀ F : ℕ,
    ∃ K : ℕ, F≤K ∧ K≤F+P ∧ K≡F [MOD 2^g] ∧
      ∀ s : ℕ, 0<s → s≤R → ¬IsLeastFailure (start (K+s) m) := by
  obtain ⟨P,all⟩ := exponent_blocks R g
  refine ⟨P,fun m hm F => ?_⟩
  obtain ⟨K,B,lo,hi,mod,_,bk,terms⟩ := all m hm F
  refine ⟨K,lo,hi,mod,fun s hs hr => ?_⟩
  have mp : 0<m := by omega
  have pos : 0<start K m := by
    have H := Nat.mul_le_mul_left ((2:ℕ)^K) (show 1≤m by omega)
    have KK := one_lt_pow₀ (by decide : (1:ℕ)<2) (show K≠0 by omega)
    dsimp [start]; omega
  apply smaller_meeting pos (strict_seed hs mp) (i:=K+s+B) (j:=K+B)
  rw [start_cast mp,start_cast mp]; exact (terms s hr).1

end CollatzLeastClimb
#print axioms CollatzLeastClimb.exponent_blocks
