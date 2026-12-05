import CollatzSmallerSource

/-! Smaller sources for an individual least-counterexample candidate. -/
namespace CollatzLeastClimb
open CollatzClockObstruction CollatzRefinement CollatzTargets

theorem odds_count_le (t : ℕ) (x : ℤ) : odds t x≤t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [odds]; have := ih (step x); split <;> omega

/-- The additive error in the coordinate x+1 is nonnegative and strictly
below 3^t, for every parity word and even for signed starting values. -/
theorem centered_bounds (t : ℕ) (x : ℤ) :
    let E := 2^t*(orbit t x+1)-3^(odds t x)*(x+1)
    0≤E ∧ E<3^t := by
  induction t generalizing x with
  | zero => simp [orbit,odds]
  | succ t ih =>
    obtain ⟨hl,hu⟩ := ih (step x)
    have hpow : (3:ℤ)^(odds t (step x))≤3^t :=
      pow_le_pow_right₀ (by norm_num) (odds_count_le t _)
    have hpos : (0:ℤ)<3^t := by positivity
    have e : x%2=0 ∨ x%2=1 := by omega
    rcases e with ev | od
    · have eq : 2*(step x+1)=x+1+1 := by simp [step,ev]; omega
      simp only [orbit,odds,ev,if_true,Nat.add_zero,pow_succ]
      have hh := congrArg (fun z : ℤ => 3^(odds t (step x))*z) eq
      constructor <;> dsimp at * <;> nlinarith only [hl,hu,hpow,hh,show (0:ℤ)≤3^(odds t (step x)) by positivity]
    · have ne : x%2≠0 := by omega
      have eq : 2*(step x+1)=3*(x+1) := by simp [step,ne]; omega
      simp only [orbit,odds,ne,if_false,pow_succ]
      have hh := congrArg (fun z : ℤ => 3^(odds t (step x))*z) eq
      constructor <;> dsimp at * <;> nlinarith only [hl,hu,hh,hpos]

private theorem neg_stays (t : ℕ) {x : ℤ} (hx : x<0) : orbit t x<0 := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih => apply ih; unfold step; split <;> omega

private theorem earliest (j t : ℕ) (m x : ℤ) (hm : 0<m) (hx : x<2^j*m-1)
    (he : orbit t x=3^j*m-1) : j≤t := by
  induction j generalizing t m x with
  | zero => omega
  | succ j ih =>
    cases t with
    | zero =>
      change x=3^(j+1)*m-1 at he
      have hh := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num : (0:ℤ)≤2) (by norm_num : (2:ℤ)≤3) (j+1)) hm.le
      omega
    | succ t =>
      have hy : step x<2^j*(3*m)-1 := by
        rw [pow_succ] at hx
        have hpos : 0<(2:ℤ)^j*m := by positivity
        have eq : (2:ℤ)^j*(3*m)=3*(2^j*m) := by ring
        rw [eq]; rw [show (2:ℤ)^j*2*m=2*(2^j*m) by ring] at hx
        unfold step; split <;> omega
      apply Nat.succ_le_succ (ih t (3*m) (step x) (by omega) hy ?_)
      simpa only [orbit,pow_succ,mul_assoc] using he

/-- The nonnegative source left after subtracting the translated high ternary
digits is strictly smaller than the low residue r. Its first q shortcuts
must supply the excess odd steps. -/
theorem smaller_shadow (n x j t h r : ℕ) (hx : x<n)
    (climb : 2^j ∣ n+1) (digits : ∃u : ℕ, n=r+3^h*u)
    (meet : orbit t (x:ℤ)=orbit j (n:ℤ)) (small : odds t x≤j+h) :
    ∃ z : ℤ, 0≤z ∧ z<r ∧ odds t x≤j+odds (t-j) z := by
  obtain ⟨m,hm⟩ := climb
  have hmpos : 0<m := by
    by_contra! hz
    obtain rfl : m=0 := by omega
    simp at hm
  have hn : (n:ℤ)=2^j*(m:ℤ)-1 := by
    have hh : (n:ℤ)+1=2^j*(m:ℤ) := by exact_mod_cast hm
    omega
  rw [hn,odd_run] at meet
  have jt := earliest j t (m:ℤ) x (by exact_mod_cast hmpos)
    (by rw [←hn]; exact_mod_cast hx) meet
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le jt
  rw [Nat.add_comm j q] at meet small ⊢
  let p := odds (q+j) x
  change p≤j+h at small
  obtain ⟨u,hu⟩ := digits
  let D : ℤ := 3^(j+h-p)*(u:ℤ)
  have dn : (3:ℤ)^p*D=3^j*((n:ℤ)-r) := by
    have hni : (n:ℤ)=(r:ℤ)+3^h*(u:ℤ) := by exact_mod_cast hu
    dsimp [D]; rw [hni,←mul_assoc,←pow_add,show p+(j+h-p)=j+h by omega,pow_add]; ring
  let z : ℤ := (x:ℤ)-2^q*D
  let w := orbit q z
  let v := orbit q (x:ℤ)
  let a := odds q (x:ℤ)
  let b := odds j v
  have ab : p=a+b := odds_add q j x
  have vw : v=w+3^a*D := by
    have hh := lift_orbit q (x:ℤ) (-D)
    dsimp [v,w,z,a]; rw [show (x:ℤ)-2^q*D=x+2^q*(-D) by ring,hh]; ring
  have mult : (3:ℤ)^b*(3^a*D)=3^j*((n:ℤ)-r) := by rw [←dn,ab,pow_add]; ring
  have peak : (2:ℤ)^j*(orbit j v+1)=3^j*((n:ℤ)+1) := by
    rw [orbit_add] at meet
    change orbit j v=_ at meet
    rw [meet,hn]; ring
  obtain ⟨_,bound⟩ := centered_bounds j v
  change 2^j*(orbit j v+1)-3^b*(v+1)<3^j at bound
  rw [peak,vw] at bound
  have wp : 0<w+1 := by
    have hwp : 0<3^b*(w+1) := by linarith only [bound,mult,show 0≤(3:ℤ)^j*(r:ℤ) by positivity]
    exact pos_of_mul_pos_right hwp (by positivity)
  have zp : 0≤z := by by_contra! hz; have := neg_stays q hz; change w<0 at this; omega
  have total := (centered_bounds (q+j) x).1
  change 0≤2^(q+j)*(orbit (q+j) (x:ℤ)+1)-3^p*((x:ℤ)+1) at total
  rw [pow_add,orbit_add,show orbit q (x:ℤ)=v by rfl,mul_assoc,peak] at total
  have xz : (x:ℤ)=z+2^q*D := by dsimp [z]; ring
  rw [xz] at total
  have cancel := congrArg (fun v : ℤ => 2^q*v) dn
  have zsmall : z<(r:ℤ) := by
    by_contra! ge
    have H := mul_le_mul_of_nonneg_left (show (r:ℤ)+1≤z+1 by omega) (show (0:ℤ)≤3^p by positivity)
    have price' : (3:ℤ)^p*((r:ℤ)+1)≤(2^q*3^j)*((r:ℤ)+1) := by linarith only [total,cancel,H]
    have price := le_of_mul_le_mul_right price' (show (0:ℤ)<(r:ℤ)+1 by positivity)
    have delta : 0≤(n:ℤ)-(r:ℤ) := by
      have hh : r≤n := hu ▸ Nat.le_add_right _ _
      exact sub_nonneg.mpr (by exact_mod_cast hh)
    have px := mul_le_mul_of_nonneg_right price delta
    have hnle : (3:ℤ)^p*((n:ℤ)-r)≤3^p*(2^q*D) := by linarith only [px,cancel]
    have H' := le_of_mul_le_mul_left hnle (show (0:ℤ)<3^p by positivity)
    have xx : (x:ℤ)<n := by exact_mod_cast hx
    omega
  have az : odds q z=a := by
    dsimp [z,a]; rw [sub_eq_add_neg,show -(2^q*D)=2^q*(-D) by ring,odds_lift]
  refine ⟨z,zp,zsmall,?_⟩
  rw [show q+j-j=q by omega,az]
  change p≤j+a
  have hb : b≤j := odds_count_le _ _
  omega

theorem climb_surplus (n x j t h : ℕ) (hx : x<n)
    (climb : 2^j ∣ n+1) (ternary : 3^h ∣ n)
    (meet : orbit t (x:ℤ)=orbit j (n:ℤ)) : j+h<odds t x := by
  by_contra! small
  obtain ⟨u,hu⟩ := ternary
  obtain ⟨z,hz,hz',_⟩ := smaller_shadow n x j t h 0 hx climb ⟨u,by simpa using hu⟩ meet small
  omega

private theorem zero_odds (t : ℕ) : odds t 0=0 := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [odds,step] using ih

/-- The same individual lower bound on the smaller arm's excess odd count
holds in the unit class 1 modulo 3^h. -/
theorem unit_climb_surplus (n x j t h : ℕ) (hx : x<n)
    (climb : 2^j ∣ n+1) (ternary : ∃u : ℕ, n=1+3^h*u)
    (meet : orbit t (x:ℤ)=orbit j (n:ℤ)) : j+h<odds t x := by
  by_contra! small
  obtain ⟨z,hz,hz',cap⟩ := smaller_shadow n x j t h 1 hx climb ternary meet small
  obtain rfl : z=0 := by omega
  rw [zero_odds] at cap
  have H := climb_surplus n x j t 0 hx climb (by simp) meet
  omega

end CollatzLeastClimb

#print axioms CollatzLeastClimb.climb_surplus
