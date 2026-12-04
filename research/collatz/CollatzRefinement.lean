import CollatzClockObstruction

/-! Synchronizing consecutive one-odd terminals inside every binary class.

A certificate is uniform on the exhibited arithmetic progression. The clock
and the additional binary digits may depend on the input class.
-/
namespace CollatzRefinement
open CollatzClockObstruction

/-- On one whole binary class, fixed clocks synchronize x and 3^s*x+c. -/
def Align (s : ℕ) (c : ℤ) : Prop :=
  ∃ (t : ℕ) (r : ℤ), ∀ n : ℤ, orbit t (r+2^t*n) = orbit t (3^s*(r+2^t*n)+c)

private theorem odd_three (p : ℕ) : (3:ℤ)^p%2=1 := by
  have h : (3:ℤ) ≡ 1 [ZMOD 2] := by decide
  simpa [Int.ModEq] using h.pow p

/-- An odd affine slope can be inverted modulo any binary power. -/
private theorem pullback (a b r : ℤ) (ha : a%2=1) (t : ℕ) :
    ∃ u v : ℤ, a*u+b = r+2^t*v := by
  induction t with
  | zero => exact ⟨0,b-r,by ring⟩
  | succ t ih =>
    obtain ⟨u,v,h⟩ := ih
    by_cases he : v%2=0
    · refine ⟨u,v/2,?_⟩
      calc
        _ = r+2^t*(2*(v/2)) := by rwa [show 2*(v/2)=v by omega]
        _ = _ := by ring
    · refine ⟨u+2^t,(v+a)/2,?_⟩
      calc
        _ = r+2^t*(v+a) := by linear_combination h
        _ = r+2^t*(2*((v+a)/2)) := by rw [show 2*((v+a)/2)=v+a by omega]
        _ = _ := by ring

/-- Prepending one or more controlled parity steps to a downstream class. -/
private theorem prepend {s s' h : ℕ} {c c' : ℤ} (b A B : ℤ) (hA : A%2=1)
    (left : ∀ u : ℤ, orbit h (b+2^h*u) = A*u+B)
    (right : ∀ u : ℤ, orbit h (3^s*(b+2^h*u)+c) = 3^s'*(A*u+B)+c')
    (later : Align s' c') : Align s c := by
  obtain ⟨t,r,meet⟩ := later
  obtain ⟨u,v,hu⟩ := pullback A B r hA t
  refine ⟨h+t,b+2^h*u,?_⟩
  intro n
  rw [show b+2^h*u+2^(h+t)*n = b+2^h*(u+2^t*n) by rw [pow_add]; ring,
    orbit_add, orbit_add, left, right]
  rw [show A*(u+2^t*n)+B = r+2^t*(v+A*n) by linear_combination hu]
  exact meet _

private theorem ev (u : ℤ) : step (2*u)=u := by simp [step]
private theorem od (u : ℤ) : step (2*u+1)=3*u+2 := by
  unfold step; split <;> omega
private theorem oe (u : ℤ) : orbit 2 (4*u+1)=3*u+1 := by
  change step (step (4*u+1))=3*u+1
  rw [show 4*u+1=2*(2*u)+1 by ring, od, show 3*(2*u)+2=2*(3*u+1) by ring,ev]
private theorem eo (u : ℤ) : orbit 2 (4*u+2)=3*u+2 := by
  change step (step (4*u+2))=3*u+2
  rw [show 4*u+2=2*(2*u+1) by ring, ev, od]

private theorem half_offset (s : ℕ) (b : ℤ) (next : Align s b) : Align s (2*b) := by
  apply prepend (h:=1) 0 1 0 (by decide) _ _ next
  · intro u; simp [orbit,ev]
  · intro u
    change step (3^s*(0+2^1*u)+2*b)=3^s*(1*u+0)+b
    rw [show (3:ℤ)^s*(0+2^1*u)+2*b=2*(3^s*u+b) by ring, ev]; ring

private theorem gap_pm_one (c : ℤ) (hc : c=1 ∨ c= -1) : Align 0 c := by
  have unit (n : ℤ) : orbit 3 (4+2^3*n) = orbit 3 (5+2^3*n) := by
    rw [lift_orbit, lift_orbit]
    rfl
  rcases hc with rfl | rfl
  · exact ⟨3,4,fun n => by simpa [show ∀ z : ℤ, 4+z+1=5+z by intro z; ring] using unit n⟩
  · refine ⟨3,5,fun n => ?_⟩
    rw [show (3:ℤ)^0*(5+2^3*n)+(-1)=4+2^3*n by ring]
    exact (unit n).symm

private theorem signed_shift (c : ℤ) : Align 0 c := by
  suffices H : ∀ m : ℕ, ∀ b : ℤ, b.natAbs=m → Align 0 b by exact H _ c rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro b hb
    by_cases hz : b=0
    · subst b; exact ⟨0,0,fun _ => by simp⟩
    by_cases hu : b=1 ∨ b= -1
    · exact gap_pm_one b hu
    by_cases he : b%2=0
    · have hsmall : (b/2).natAbs < m := by omega
      have hh := half_offset 0 (b/2) (ih _ hsmall _ rfl)
      rwa [show 2*(b/2)=b by omega] at hh
    by_cases h4 : b%4=1
    · let v := b/4
      have hb4 : b=4*v+1 := by dsimp [v]; omega
      have hsmall : (3*v+1).natAbs < m := by omega
      apply prepend (h:=2) 1 3 1 (by decide) _ _ (ih _ hsmall _ rfl)
      · intro u; change orbit 2 (1+4*u)=3*u+1; rw [add_comm 1]; exact oe u
      · intro u
        rw [show (3:ℤ)^0*(1+2^2*u)+b=4*(u+v)+2 by rw [hb4]; ring, eo]; ring
    · let v := b/4
      have hb4 : b=4*v+3 := by dsimp [v]; omega
      have hsmall : (3*v+2).natAbs < m := by omega
      apply prepend (h:=2) 2 3 2 (by decide) _ _ (ih _ hsmall _ rfl)
      · intro u; change orbit 2 (2+4*u)=3*u+2; rw [add_comm 2]; exact eo u
      · intro u
        rw [show (3:ℤ)^0*(2+2^2*u)+b=4*(u+v+1)+1 by rw [hb4]; ring, oe]; ring

/-- An odd offset permits a single odd/even step that removes one factor 3. -/
private theorem remove_three (s : ℕ) (b : ℤ) (hb : b%2=1)
    (next : Align s ((b-3^s)/2)) : Align (s+1) b := by
  apply prepend (h:=1) 1 3 2 (by decide) _ _ next
  · intro u; change step (1+2*u)=3*u+2; rw [add_comm 1]; exact od u
  · intro u
    have hc : b=3^s+2*((b-3^s)/2) := by have := odd_three s; omega
    change step (3^(s+1)*(1+2^1*u)+b)=3^s*(3*u+2)+(b-3^s)/2
    rw [show (3:ℤ)^(s+1)*(1+2^1*u)+b=2*(3^s*(3*u+2)+(b-3^s)/2) by
      linear_combination hc, ev]

theorem affine_pair_meets (s : ℕ) (c : ℤ) : Align s c := by
  induction s generalizing c with
  | zero => exact signed_shift c
  | succ s outer =>
    have nz : ∀ m : ℕ, ∀ b : ℤ, b.natAbs=m → b≠0 → Align (s+1) b := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro b hm hb
        by_cases he : b%2=0
        · have hs : (b/2).natAbs<m := by omega
          have hh := half_offset (s+1) (b/2) (ih _ hs _ rfl (by omega))
          rwa [show 2*(b/2)=b by omega] at hh
        · exact remove_three s b (by omega) (outer _)
    by_cases hc : c=0
    · subst c
      let g : ℤ := (1-3^(s+1))/2
      have hP : (1:ℤ)<3^(s+1) := one_lt_pow₀ (by decide) (by omega)
      have hg : 2*g=1-3^(s+1) := by dsimp [g]; have := odd_three (s+1); omega
      have hgn : g≠0 := by omega
      apply prepend (h:=1) 1 3 2 (by decide) _ _ (nz _ g rfl hgn)
      · intro u; change step (1+2*u)=3*u+2; rw [add_comm 1]; exact od u
      · intro u
        change step (3^(s+1)*(1+2^1*u)+0)=3^(s+1)*(3*u+2)+g
        have hpre : (3:ℤ)^(s+1)*(1+2^1*u)+0=2*(3^(s+1)*u-g)+1 := by
          linear_combination hg
        rw [hpre, od]; linear_combination -2*hg
    · exact nz _ c rfl hc

private theorem ordered_arms (p q : ℕ) (a b : ℤ) (hp : p ≤ q) :
    ∃ (t : ℕ) (r : ℤ), ∀ n : ℤ,
      orbit t (3^p*(r+2^t*n)+a) = orbit t (3^q*(r+2^t*n)+b) := by
  let s := q-p
  have he : s+p=q := by dsimp [s]; omega
  obtain ⟨t,z,align⟩ := affine_pair_meets s (b-3^s*a)
  obtain ⟨r,v,hr⟩ := pullback (3^p) a z (odd_three p) t
  refine ⟨t,r,fun n => ?_⟩
  have hx : (3:ℤ)^p*(r+2^t*n)+a = z+2^t*(v+3^p*n) := by linear_combination hr
  have hy : (3:ℤ)^q*(r+2^t*n)+b = 3^s*(z+2^t*(v+3^p*n))+(b-3^s*a) := by
    rw [← hx, ← he, pow_add]; ring
  rw [hx,hy]; exact align _

private theorem arms (p q : ℕ) (a b : ℤ) :
    ∃ (t : ℕ) (r : ℤ), ∀ n : ℤ,
      orbit t (3^p*(r+2^t*n)+a) = orbit t (3^q*(r+2^t*n)+b) := by
  rcases le_total p q with h | h
  · exact ordered_arms _ _ _ _ h
  · obtain ⟨t,r,meet⟩ := ordered_arms q p b a h
    exact ⟨t,r,fun n => (meet n).symm⟩

/-- Even after an arbitrary binary prefix is prescribed, some refinement
synchronizes the pair x and 3^s*x+c on an entire class. -/
theorem every_affine_prefix (h s : ℕ) (a c : ℤ) :
    ∃ (t : ℕ) (r : ℤ), ∀ n : ℤ,
      let x := a+2^h*(r+2^t*n)
      orbit (h+t) x = orbit (h+t) (3^s*x+c) := by
  let y := 3^s*a+c
  obtain ⟨t,r,meet⟩ := arms (odds h a) (odds h y+s) (orbit h a) (orbit h y)
  refine ⟨t,r,fun n => ?_⟩
  let u := r+2^t*n
  change orbit (h+t) (a+2^h*u)=orbit (h+t) (3^s*(a+2^h*u)+c)
  have he : 3^s*(a+2^h*u)+c = y+2^h*(3^s*u) := by dsimp [y]; ring
  rw [he,orbit_add,orbit_add,lift_orbit,lift_orbit]
  convert meet n using 2 <;> dsimp [u] <;> (try rw [pow_add]) <;> ring

def base (r : ℕ) : ℤ := 3^(6*r+5)
def terminal (r : ℕ) : ℤ := base r-1

theorem terminal_succ (r : ℕ) : terminal (r+1)=729*terminal r+728 := by
  unfold terminal base
  rw [show 6*(r+1)+5=6*r+5+6 by omega,pow_add]; ring

private theorem base_add (r j : ℕ) : base (r+j)=base r*729^j := by
  unfold base
  rw [show 6*(r+j)+5=(6*r+5)+6*j by ring,pow_add,pow_mul]; rfl

/-- Exact binary precision gained by squaring 729. -/
private theorem full_period (m : ℕ) :
    ∃ w : ℤ, w%2=1 ∧ (729:ℤ)^(2^m)=1+2^(m+3)*w := by
  induction m with
  | zero => exact ⟨91,by decide,by decide⟩
  | succ m ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨w+2^(m+2)*w^2,?_,?_⟩
    · have h : (2:ℤ)^(m+2)*w^2=2*(2^(m+1)*w^2) := by ring
      rw [h]; omega
    · rw [pow_succ 2 m,pow_mul,he]; ring

/-- Along r=f mod 2^m, base r fills every lift of base f modulo 2^(m+3). -/
private theorem lift_index (m f t : ℕ) (w : ℤ) :
    ∃ (z : ℕ) (v : ℤ),
      base (f+2^m*z)=base f+2^(m+3)*w+2^(m+3+t)*v := by
  induction t with
  | zero => exact ⟨0,-w,by simp⟩
  | succ t ih =>
    obtain ⟨z,v,he⟩ := ih
    by_cases hz : v%2=0
    · refine ⟨z,v/2,?_⟩
      calc
        _ = base f+2^(m+3)*w+2^(m+3+t)*(2*(v/2)) := by rwa [show 2*(v/2)=v by omega]
        _ = _ := by ring
    · let i := f+2^m*z
      obtain ⟨a,ha,hh⟩ := full_period (m+t)
      have hp : (base i*a)%2=1 := by rw [Int.mul_emod,ha,show base i%2=1 from odd_three _]; decide
      have hv : 2*((v+base i*a)/2)=v+base i*a := by omega
      refine ⟨z+2^t,(v+base i*a)/2,?_⟩
      rw [show f+2^m*(z+2^t)=i+2^(m+t) by dsimp [i]; rw [pow_add]; ring,base_add,hh,
        show m+t+3=m+3+t by omega]
      calc
        _ = base f+2^(m+3)*w+2^(m+3+t)*(v+base i*a) := by
          change base i = _ at he
          linear_combination he
        _ = base f+2^(m+3)*w+2^(m+3+t)*(2*((v+base i*a)/2)) := by rw [hv]
        _ = _ := by ring

/-- Every prescribed binary residue class of *lower* indices has a
subprogression on which the consecutive terminals meet synchronously.
The full index period is 2^(m+t); the meeting clock is m+3+t. -/
theorem every_prefix (m f : ℕ) :
    ∃ t z : ℕ, ∀ n : ℕ,
      let r := f+2^m*z+2^(m+t)*n
      orbit (m+3+t) (terminal r) = orbit (m+3+t) (terminal (r+1)) := by
  obtain ⟨t,w,meet⟩ := every_affine_prefix (m+3) 6 (terminal f) 728
  obtain ⟨z,v,he⟩ := lift_index m f t w
  refine ⟨t,z,fun n => ?_⟩
  let i := f+2^m*z
  let r := i+2^(m+t)*n
  obtain ⟨a,_,hh⟩ := full_period (m+t)
  have hp : (729:ℤ)^(2^(m+t)) ≡ 1 [ZMOD 2^(m+t+3)] :=
    (Int.modEq_iff_add_fac.mpr ⟨a,hh⟩).symm
  have hperiod : base r ≡ base i [ZMOD 2^(m+3+t)] := by
    change base (i+2^(m+t)*n) ≡ base i [ZMOD _]
    rw [base_add,pow_mul,show m+3+t=m+t+3 by omega]
    simpa only [one_pow,mul_one] using (hp.pow n).mul_left (base i)
  obtain ⟨b,hb⟩ := Int.modEq_iff_add_fac.mp hperiod.symm
  have hx : terminal r=terminal f+2^(m+3)*(w+2^t*(v+b)) := by
    change base i = _ at he
    unfold terminal
    rw [hb,he,pow_add (2:ℤ) (m+3) t]; ring
  change orbit _ (terminal r)=orbit _ (terminal (r+1))
  rw [terminal_succ,hx]
  exact meet _

theorem transfer_in_every_prefix (m f : ℕ) :
    ∃ t z : ℕ, ∀ n : ℕ,
      let r := f+2^m*z+2^(m+t)*n
      reachesOne (6*starter r+1) → reachesOne (6*starter (r+1)+1) := by
  obtain ⟨t,z,meet⟩ := every_prefix m f
  refine ⟨t,z,fun n => ?_⟩
  let r := f+2^m*z+2^(m+t)*n
  change reachesOne (6*starter r+1) → reachesOne (6*starter (r+1)+1)
  intro h
  have low := reaches_after (6*r+5) h
  rw [upper_endpoint] at low
  have common := reaches_after (m+3+t) low
  change reachesOne (orbit (m+3+t) (terminal r)) at common
  rw [show orbit (m+3+t) (terminal r)=orbit (m+3+t) (terminal (r+1)) from meet n] at common
  apply after_reaches (6*(r+1)+5)
  rw [upper_endpoint]
  exact after_reaches _ common

/-- The obstructions at every fixed clock coexist with successful transfers
later on the very same progression of exponents. -/
theorem delayed_classes (H : ℕ) :
    ∃ B R L : ℕ, H<B ∧ ∀ n : ℕ, let r := R+2^L*n
      orbit B (terminal (r+1))=orbit B (terminal r) ∧
      ∀ e i j : ℕ, 0<e → e<6*(r+1)+5 → i≤H → j≤H →
        orbit i (terminal (r+1))≠orbit j ((3:ℤ)^e-1) := by
  let m := 4*H
  let f := 2*(2^m-1)
  have hpos : 0<(2:ℕ)^m := by positivity
  have hf : f+2=2*2^m := by dsimp [f]; omega
  obtain ⟨t,z,meet⟩ := every_prefix m f
  let R := f+2^m*z
  let B := m+3+t
  have cold (n : ℕ) :
      ∀ e i j : ℕ, 0<e → e<6*(R+2^(m+t)*n+1)+5 → i≤H → j≤H →
        orbit i (terminal (R+2^(m+t)*n+1))≠orbit j ((3:ℤ)^e-1) := by
    intro e i j he hek hi hj
    apply exceptional_exponents H _ e i j (2+z+2^t*n) _ he hek hi hj
    change 6*(f+2^m*z+2^(m+t)*n+1)+5+1=6*2^m*(2+z+2^t*n)
    rw [pow_add]; nlinarith only [hf]
  refine ⟨B,R,m+t,?_,fun n => ⟨(meet n).symm,cold n⟩⟩
  dsimp [B,m]; omega

/-- At this explicit class of lower indices the meeting takes at most
24 shortcuts. The corresponding upper terminals evade every lower
positive exponent through clock 4. -/
theorem clock_24 (n : ℕ) :
    let r := 65534+2^21*n
    orbit 24 (terminal r)=orbit 24 (terminal (r+1)) := by
  let r := 65534+2^21*n
  have h0 : base 65534 ≡ 13246243 [ZMOD 16777216] := by decide +kernel
  obtain ⟨w,_,hw⟩ := full_period 21
  have hperiod : (729:ℤ)^(2^21) ≡ 1 [ZMOD 16777216] :=
    (Int.modEq_iff_add_fac.mpr ⟨w,hw⟩).symm
  have hbase : base r ≡ 13246243 [ZMOD 16777216] := by
    change base (65534+2^21*n) ≡ _ [ZMOD _]
    rw [base_add,pow_mul]
    exact (by simpa only [one_pow,mul_one] using (hperiod.pow n).mul_left (base 65534) :
      base 65534*((729:ℤ)^(2^21))^n ≡ base 65534 [ZMOD 16777216]).trans h0
  obtain ⟨v,hv⟩ := Int.modEq_iff_add_fac.mp hbase.symm
  have hx : terminal r=13246242+2^24*v := by unfold terminal; rw [hv]; ring
  change orbit 24 (terminal r)=orbit 24 (terminal (r+1))
  rw [terminal_succ,hx,show (729:ℤ)*(13246242+2^24*v)+728=9656511146+2^24*(729*v) by ring,
    lift_orbit,lift_orbit]
  have hL : orbit 24 13246242=46622 ∧ odds 24 13246242=10 := by decide
  have hR : orbit 24 9656511146=46622 ∧ odds 24 9656511146=4 := by decide
  rw [hL.1,hL.2,hR.1,hR.2]; ring

/-- A fixed index need not synchronize at any equal clock, even when both
individual terminals reach 1. This is the least possible lower index. -/
theorem first_pair_never_sync :
    reachesOne (terminal 0) ∧ reachesOne (terminal 1) ∧
      ∀ t : ℕ, orbit t (terminal 0)≠orbit t (terminal 1) := by
  have h0 : orbit 89 (terminal 0)=2 := by decide +kernel
  have h1 : orbit 89 (terminal 1)=1 := by decide +kernel
  have apart (u : ℕ) : orbit u 1≠orbit u 2 := by
    induction u with
    | zero => decide
    | succ u ih =>
      change orbit u (step 1)≠orbit u (step 2)
      simpa only [show step 1=2 by decide,show step 2=1 by decide] using Ne.symm ih
  refine ⟨after_reaches 89 (h0.symm ▸ (show reachesOne 2 from ⟨1,rfl⟩)),⟨89,h1⟩,?_⟩
  intro t eq
  by_cases ht : t≤89
  · have e := congrArg (orbit (89-t)) eq
    rw [← orbit_add,← orbit_add,show t+(89-t)=89 by omega,h0,h1] at e
    exact (by decide : (2:ℤ)≠1) e
  · have ht' : t=89+(t-89) := by omega
    rw [ht',orbit_add 89,orbit_add 89,h0,h1] at eq
    exact apart _ eq.symm

end CollatzRefinement
