import CollatzTargets

/-! Explicit smaller sources for the 6z+1 family from the project notes. -/
namespace CollatzTargets
open CollatzClockObstruction CollatzRefinement

private theorem ev (u : ℤ) : step (2*u)=u := by simp [step]
private theorem od (u : ℤ) : step (2*u+1)=3*u+2 := by unfold step; split <;> omega

/-- Two odd shortcuts and one even shortcut give an affine backward rule. -/
private theorem triple (q : ℤ) : orbit 3 (8*q-5)=9*q-5 := by
  change step (step (step (8*q-5)))=9*q-5
  rw [show 8*q-5=2*(4*q-3)+1 by ring,od,
      show 3*(4*q-3)+2=2*(6*q-4)+1 by ring,od,
      show 3*(6*q-4)+2=2*(9*q-5) by ring,ev]

theorem repeated_source (j : ℕ) (q : ℤ) :
    orbit (3*j) (8^j*q-5)=9^j*q-5 := by
  induction j generalizing q with
  | zero => simp [orbit]
  | succ j ih =>
    rw [show 3*(j+1)=3*j+3 by omega,orbit_add,
      show (8:ℤ)^(j+1)*q-5=8^j*(8*q)-5 by ring,ih,
      show (9:ℤ)^j*(8*q)-5=8*(9^j*q)-5 by ring,triple]; ring

/-- Every natural origin z in this ternary class has a positive ancestor
strictly below z for the upper target 6z+1, in exactly 48 shortcuts. -/
theorem below_origin (z : ℕ) (hz : z%3^31=3^31-1) :
    ∃ n : ℕ, 0<n ∧ n<z ∧ orbit 48 (n:ℤ)=(6*z+1:ℕ) := by
  let d := z/3^31+1
  have he : z+1=3^31*d := by dsimp [d]; omega
  let n := 2*8^16*d-5
  have hd : 0<d := by dsimp [d]; omega
  have hn : n+5=2*8^16*d := by dsimp [n]; omega
  refine ⟨n,by omega,by omega,?_⟩
  have hzi : (z:ℤ)+1=3^31*(d:ℤ) := by exact_mod_cast he
  have hni : (n:ℤ)+5=2*8^16*(d:ℤ) := by exact_mod_cast hn
  rw [show (n:ℤ)=8^16*(2*(d:ℤ))-5 by linear_combination hni]
  change orbit (3*16) _=_
  rw [repeated_source]
  push_cast
  linear_combination -6*hzi

/-- Each upper Mersenne input has an explicit smaller positive source.
For a stronger ternary congruence on k-2,
the 48-step rule goes below the associated lower starter. -/
theorem mersenne_smaller (r : ℕ) :
    ∃ n : ℕ, 0<n ∧ n<2^(6*r+5)-1 ∧ orbit 3 (n:ℤ)=((2:ℕ)^(6*r+5)-1:ℕ) := by
  let M := (2:ℕ)^(6*r+5)-1
  have h : (2:ℕ)^6 ≡ 1 [MOD 9] := by decide
  have hh : (2:ℕ)^(6*r+5) ≡ 5 [MOD 9] := by
    rw [pow_add,pow_mul]
    exact (by simpa only [one_pow,one_mul] using (h.pow r).mul_right (2^5) :
      (2^6)^r*2^5 ≡ 2^5 [MOD 9]).trans (by decide)
  change 2^(6*r+5)%9=5%9 at hh
  have pos : (0:ℕ)<2^(6*r+5) := by positivity
  have hm : M%9=4 := by dsimp [M]; omega
  let d := M/9+1
  have hd : M+5=9*d := by dsimp [d]; omega
  let n := 8*d-5
  have hdp : 0<d := by dsimp [d]; omega
  have hn : n+5=8*d := by dsimp [n]; omega
  refine ⟨n,by omega,by change n<M; omega,?_⟩
  change orbit 3 (n:ℤ)=(M:ℤ)
  have he : (n:ℤ)+5=8*(d:ℤ) := by exact_mod_cast hn
  have hf : (M:ℤ)+5=9*(d:ℤ) := by exact_mod_cast hd
  rw [show (n:ℤ)=8*(d:ℤ)-5 by omega,triple]; omega

/-- Infinitely many of the original Mersenne family have the stronger
conclusion: the upper trajectory has a source below the lower starter. -/
theorem mersenne_below_starter (t : ℕ) :
    let k := 2+3^31*(2*t+1)
    let z := (2^(k-1)-1)/3
    ∃ n : ℕ, 0<n ∧ n<z ∧ orbit 48 (n:ℤ)=((2:ℕ)^k-1:ℕ) := by
  let k := 2+3^31*(2*t+1)
  let z := ((2:ℕ)^(k-1)-1)/3
  have ht (i : ℕ) : (2:ℤ)^(3^i) ≡ -1 [ZMOD 3^(i+1)] := by
    induction i with
    | zero => decide
    | succ i ih =>
      obtain ⟨v,hv⟩ := Int.modEq_iff_add_fac.mp ih.symm
      rw [pow_succ 3 i,pow_mul,hv]
      apply Int.modEq_iff_add_fac.mpr
      refine ⟨-(v-3^(i+1)*v^2+3^i*3^(i+1)*v^3),?_⟩
      ring
  have h := (ht 31).pow (2*t+1)
  rw [← pow_mul,show (-1:ℤ)^(2*t+1) = -1 by rw [pow_succ,pow_mul]; simp] at h
  obtain ⟨w,hw⟩ := Int.modEq_iff_add_fac.mp h.symm
  have hk : k-1=3^31*(2*t+1)+1 := by dsimp [k]; omega
  have hx : (2:ℤ)^(k-1)=(-1+3^32*w)*2 := by rw [hk,pow_succ,hw]
  have hc : ((2:ℕ)^(k-1):ℤ)=((2:ℤ)^(k-1)) := by push_cast; rfl
  have hp : (0:ℕ)<2^(k-1) := by positivity
  have hz : z%3^31=3^31-1 := by dsimp [z]; omega
  obtain ⟨n,hn,hnz,H⟩ := below_origin z hz
  change ∃ n : ℕ, 0<n ∧ n<z ∧ orbit 48 (n:ℤ)=((2:ℕ)^k-1:ℕ)
  refine ⟨n,hn,hnz,?_⟩
  have hk2 : k=(k-1)+1 := by dsimp [k]; omega
  have ha : 6*z+1=2^k-1 := by
    rw [hk2,pow_succ]; dsimp [z]; omega
  exact H.trans (congrArg (fun m : ℕ => (m:ℤ)) ha)

private def avoid31 : List ℤ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 32, 35, 38, 40, 44, 46, 47, 53, 61, 71, 80, 91, 92, 103, 107, 121, 122, 137, 155, 161, 167, 175, 182, 206, 233, 242, 244, 251, 263, 283, 319, 325, 334, 350, 377, 395, 425, 433, 445, 479, 488, 566, 577, 593, 638, 650, 668, 719, 866, 890, 911, 1079, 1154, 1367, 1619, 1822, 2051, 2308, 2429, 3077, 3644, 4616]

private theorem stays31 (t : ℕ) {x : ℤ} (hx : x∈avoid31) : orbit t x≠31 := by
  have closed : ∀ a ∈ avoid31, step a∈avoid31 := by decide +kernel
  have stable : ∀ j : ℕ, ∀ a ∈ avoid31, orbit j a∈avoid31 := by
    intro j
    induction j with
    | zero => exact fun _ h => h
    | succ j ih => exact fun a h => ih (step a) (closed _ h)
  have no : (31:ℤ)∉avoid31 := by decide +kernel
  intro eq; exact no (eq ▸ stable t x hx)

private theorem reference_min {t : ℕ} {x : ℤ} (hx : orbit t x=31) :
    27≤x ∧ (x=27 → t=3) := by
  have nonpos (j : ℕ) (z : ℤ) (hz : z≤0) : orbit j z≤0 := by
    induction j generalizing z with
    | zero => exact hz
    | succ j ih => apply ih; unfold step; split <;> omega
  have hp : 0<x := by by_contra! h; have := nonpos t x h; omega
  constructor
  · by_contra! h
    have chk : ∀ n : Fin 26, ((n.val:ℤ)+1)∈avoid31 := by decide +kernel
    let i : Fin 26 := ⟨(x-1).toNat,by omega⟩
    have hi : (i.val:ℤ)+1=x := by dsimp [i]; omega
    exact stays31 t (hi ▸ chk i) hx
  · rintro rfl
    by_cases h : 4≤t
    · have he : t=4+(t-4) := by omega
      rw [he,orbit_add,show orbit 4 27=47 by decide] at hx
      exact False.elim (stays31 (t-4) (by decide +kernel : (47:ℤ)∈avoid31) hx)
    · have he : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
      rcases he with rfl | rfl | rfl | rfl
      · exact False.elim ((by decide : orbit 0 27≠31) hx)
      · exact False.elim ((by decide : orbit 1 27≠31) hx)
      · exact False.elim ((by decide : orbit 2 27≠31) hx)
      · rfl

private theorem odds_le (t : ℕ) (x : ℤ) : odds t x≤t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [odds]; have := ih (step x); split <;> omega

/-- Deleting all additive +1 terms only decreases a shortcut iterate. -/
private theorem slope_floor (t : ℕ) (x : ℤ) :
    3^(odds t x)*x≤2^t*orbit t x := by
  induction t generalizing x with
  | zero => simp [odds,orbit]
  | succ t ih =>
    let e : ℕ := if x%2=0 then 0 else 1
    have hs : (3:ℤ)^e*x≤2*step x := by unfold e step; split <;> simp <;> omega
    have h := ih (step x)
    change 3^(odds t (step x)+e)*x≤2^(t+1)*orbit t (step x)
    rw [pow_add,pow_succ]
    calc
      _ = 3^(odds t (step x))*(3^e*x) := by ring
      _ ≤ 3^(odds t (step x))*(2*step x) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ _ := by linear_combination 2*h

/-- The complete set of t-step ancestors over a translated target, on
one ternary class. The same source parity word is used on both sides. -/
theorem inverse_fibers (H t : ℕ) (ht : t≤H) (b u x : ℤ) :
    orbit t x=b+3^H*u ↔ ∃ z : ℤ, orbit t z=b ∧
      x=z+2^t*(3^(H-odds t z)*u) := by
  have fac (z : ℤ) : (3:ℤ)^H=3^(odds t z)*3^(H-odds t z) := by
    have := (odds_le t z).trans ht
    rw [← pow_add,show odds t z+(H-odds t z)=H by omega]
  constructor
  · intro hx
    let d := (3:ℤ)^(H-odds t x)*u
    let z := x+2^t*(-d)
    have hz : orbit t z=b := by dsimp [z]; rw [lift_orbit,hx,fac x]; dsimp [d]; ring
    have he : odds t z=odds t x := odds_lift _ _ _
    refine ⟨z,hz,?_⟩
    rw [he]; dsimp [z,d]; ring
  · rintro ⟨z,hz,rfl⟩
    rw [lift_orbit,hz,fac z]; ring

/-- Exact, attained minimum of *all* source values reaching the target
31+3^H*u in at most H shortcuts, for every H at least three. -/
theorem exact_local_minimum (H u : ℕ) (hH : 3≤H) :
    let M : ℤ := 31+3^H*(u:ℤ)
    let s : ℤ := 27+8*3^(H-2)*(u:ℤ)
    orbit 3 s=M ∧ ∀ t : ℕ, t≤H → ∀ x : ℤ, orbit t x=M → s≤x := by
  let M : ℤ := 31+3^H*(u:ℤ)
  let s : ℤ := 27+8*3^(H-2)*(u:ℤ)
  change orbit 3 s=M ∧ _
  have splitH (p : ℕ) (h : p≤H) : (3:ℤ)^H=3^p*3^(H-p) := by
    rw [← pow_add,show p+(H-p)=H by omega]
  have hM : 9*s=8*M-5 := by dsimp [s,M]; rw [splitH 2 (by omega)]; ring
  constructor
  · have hh := lift_orbit 3 27 ((3:ℤ)^(H-2)*(u:ℤ))
    rw [show orbit 3 27=31 by decide,show odds 3 27=2 by decide] at hh
    change orbit 3 s = M
    have hs : s=27+2^3*(3^(H-2)*(u:ℤ)) := by dsimp [s]; ring
    rw [hs,hh]; dsimp [M]; rw [splitH 2 (by omega)]; ring
  · intro t ht x hx
    change orbit t x=M at hx
    let p := odds t x
    have hp : p≤H := (odds_le t x).trans ht
    let d : ℤ := 3^(H-p)*(u:ℤ)
    have hM' : M=31+3^p*d := by dsimp [M,d]; rw [splitH p hp]; ring
    let x0 := x+2^t*(-d)
    have h0 : orbit t x0=31 := by dsimp [x0]; rw [lift_orbit,hx,hM']; dsimp [p]; ring
    have hp0 : odds t x0=p := odds_lift t x (-d)
    obtain ⟨hmin,honly⟩ := reference_min h0
    by_cases h27 : x0=27
    · have ht3 := honly h27; subst t
      have hp2 : p=2 := by rw [← hp0,h27]; decide
      rw [hp2] at hM'
      change x+2^3*(-d)=27 at h27
      change s≤x
      linarith
    · have h28 : 28≤x0 := by omega
      have hf := slope_floor t x0
      rw [hp0,h0] at hf
      have hd : 0≤d := by dsimp [d]; positivity
      have hlin : x0*M≤31*x := by
        have hprod := mul_le_mul_of_nonneg_right hf hd
        rw [hM']; change x0*(31+3^p*d)≤31*x
        have he : x=x0+2^t*d := by dsimp [x0]; ring
        calc
          _ ≤ 31*(x0+2^t*d) := by linear_combination hprod
          _ = 31*x := by rw [← he]
      have hpos : 0<M := by dsimp [M]; positivity
      have hratio := (mul_le_mul_of_nonneg_right h28 hpos.le).trans hlin
      change s≤x
      linarith

/-- Every fixed search budget has infinitely many Mersenne targets from
the project's family for which the three-step source is already best. -/
theorem mersenne_exact_minimum (H u : ℕ) (hH : 3≤H) :
    let k := 5+6*3^H*u
    let M : ℤ := 2^k-1
    ∃ s : ℤ, 9*s=8*M-5 ∧ orbit 3 s=M ∧
      ∀ t : ℕ, t≤H → ∀ x : ℤ, orbit t x=M → s≤x := by
  let k := 5+6*3^H*u
  have hc : (2:ℕ)^k ≡ 32 [MOD 3^(H+1)] := by
    change 2^(5+6*3^H*u) ≡ _ [MOD _]
    rw [show 6*3^H*u=(2*3^H)*(3*u) by ring,pow_add (2:ℕ) 5 _,pow_mul (2:ℕ) (2*3^H) (3*u)]
    simpa only [one_pow,mul_one,show (2:ℕ)^5=32 by decide] using ((period H).pow (3*u)).mul_left 32
  have hh : 32≤(2:ℕ)^k := (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).monotone
    (show 5≤k by dsimp [k]; omega)
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' hh).mp hc.symm
  have hv' : (2:ℤ)^k=32+3^(H+1)*(v:ℤ) := by
    have : (2:ℕ)^k=32+3^(H+1)*v := by omega
    exact_mod_cast this
  have he : (2:ℤ)^k-1=31+3^H*((3*v:ℕ):ℤ) := by rw [hv']; push_cast; ring
  obtain ⟨hm,hmin⟩ := exact_local_minimum H (3*v) hH
  let s : ℤ := 27+8*3^(H-2)*((3*v:ℕ):ℤ)
  change ∃ s : ℤ, 9*s=8*((2:ℤ)^k-1)-5 ∧ _
  refine ⟨s,?_,by rw [he]; exact hm,by rw [he]; exact hmin⟩
  rw [he,show (3:ℤ)^H=3^2*3^(H-2) by rw [← pow_add,show 2+(H-2)=H by omega]]
  dsimp [s]; ring

end CollatzTargets
