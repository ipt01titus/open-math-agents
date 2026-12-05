import CollatzExcursionBarrier

namespace CollatzGuardedSwitch.FirstImage
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem last_step (t : Nat) (x : Int) :
    F (t+1) x=step (F t x) := by rw [time_add]; rfl

private theorem last_count (t : Nat) (x : Int) :
    P (t+1) x=P t x+(if F t x%2=0 then 0 else 1) := by
  rw [odds_add]; simp [P]

/-- Every ancestor of a positive multiple of three is at least that multiple. -/
theorem before_multiple (x y : Int) (hp : 0<x) (t : Nat)
    (div3 : y%3=0) (hit : F t x=y) : y≤x := by
  induction t generalizing x y with
  | zero => change x=y at hit; omega
  | succ t ih =>
    rw [last_step] at hit
    unfold step at hit
    split at hit
    · have eq : F t x=2*y := by omega
      have pre := ih x (2*y) hp (by omega) eq
      have py : 0<y := by
        clear pre
        have pos (i : Nat) (z : Int) (h : 0<z) : 0<F i z := by
          induction i generalizing z with
          | zero => exact h
          | succ i aux => exact aux _ (pos_step z h)
        have := pos t x hp; omega
      omega
    · omega

/-- Reverse a path while the difference from a positive reference path still
    contains enough factors of three. H bounds every actual vertex. -/
private theorem reverse_budget (t : Nat) (x : Int) (H D : Int) (J j used : Nat)
    (d z : Int) (hp : 0<x) (Hd : 0<D) (dp : 0<d) (zp : 0<z)
    (level : j+used=J)
    (hit : F t x=z+2*3^j*d)
    (cap : ∀ i≤t, F i x≤H)
    (budget : D*H*z+(used:Int)*D*(2*3^j*d)≤H*(2*3^j*d)) :
    D+1≤x ∨ ((J:Int)*D<H ∧ j<P t x) := by
  induction t generalizing j used d z with
  | zero =>
    have powpos : 0<(3:Int)^j := Int.pow_pos (by decide)
    have delpos : 0<2*(3:Int)^j*d := Int.mul_pos (by omega) dp
    have atEnd := cap 0 (Nat.le_refl _)
    change x≤H at atEnd
    change x=z+2*3^j*d at hit
    have hpos : 0<H := by omega
    have hu : 0≤(used:Int)*D := Int.mul_nonneg (by omega) (by omega)
    have addpos := Int.mul_nonneg hu (Int.le_of_lt delpos)
    have dz : D*z≤2*3^j*d :=
      Int.le_of_mul_le_mul_left (show H*(D*z)≤H*(2*3^j*d) by grind only) hpos
    have one := Int.mul_le_mul_of_nonneg_left (show 1≤z by omega) (Int.le_of_lt Hd)
    exact Or.inl (by omega)
  | succ t ih =>
    let w := F t x
    have old : step w=z+2*3^j*d := by simpa [last_step,w] using hit
    have oldcap : z+2*3^j*d≤H := by simpa only [hit] using cap (t+1) (Nat.le_refl _)
    have powpos : 0<(3:Int)^j := Int.pow_pos (by decide)
    have delpos : 0<2*(3:Int)^j*d := Int.mul_pos (by omega) dp
    have hpos : 0<H := by omega
    have caps (i : Nat) (hi : i≤t) : F i x≤H := cap i (by omega)
    rw [last_count]
    by_cases even : w%2=0
    · have eq : w=2*(z+2*3^j*d) := by simp [step,even] at old; omega
      have pre : F t x=2*z+2*3^j*(2*d) := by change w=_; rw [eq]; grind only
      have newBudget : D*H*(2*z)+(used:Int)*D*(2*3^j*(2*d))≤H*(2*3^j*(2*d)) := by grind only
      simp only [show F t x%2=0 from even,if_pos,Nat.add_zero]
      exact ih j used (2*d) (2*z) (by omega) (by omega) level pre caps newBudget
    · have eq : 3*w+1=z+2*3^j*d := by simpa [step,even] using old
      cases j with
      | zero =>
        have level' : used=J := by omega
        have dhz : 0<D*H*z := Int.mul_pos (Int.mul_pos Hd hpos) zp
        have smaller : (used:Int)*D<H := by
          apply Int.lt_of_mul_lt_mul_right (show (used:Int)*D*(2*3^0*d)<H*(2*3^0*d) by omega)
            (Int.le_of_lt delpos)
        right; refine ⟨by simpa [level'] using smaller, ?_⟩
        simp [show F t x%2≠0 from even]
      | succ j =>
        let zz := (z-1)/3
        have zmod : z%3=1 := by rw [Int.pow_succ] at eq; grind only
        have pair : 2*(3:Int)^(j+1)*d=2*(3^(j+1)*d) := by grind only
        have zEven : z%2=0 := by omega
        have zsplit : z=3*zz+1 := by dsimp [zz]; omega
        have zpos : 0<zz := by omega
        have pre : F t x=zz+2*3^j*d := by
          change w=_; rw [Int.pow_succ] at eq; grind only
        have newBudget : D*H*zz+((used+1:Nat):Int)*D*(2*3^j*d)≤H*(2*3^j*d) := by
          rw [Int.pow_succ] at budget oldcap
          have hd := Int.mul_le_mul_of_nonneg_left oldcap (Int.le_of_lt Hd)
          have de := Int.mul_nonneg (Int.le_of_lt Hd) (Int.le_of_lt zp)
          have scaled := congrArg (D*H*·) zsplit
          simp only [Int.natCast_add,Int.natCast_one]
          grind only
        have res := ih j (used+1) d zz dp zpos (by omega) pre caps newBudget
        rw [if_neg (show F t x%2≠0 from even)]
        apply Or.imp_right _ res
        rintro ⟨h,hh⟩
        exact ⟨h,by omega⟩

/-- Any smaller source reaching the first odd image of a multiple of three
    needs more than J odd operations and some vertex strictly above 3Jn. -/
theorem first_image_barrier (n x m H : Int) (J t : Nat) (hn : 0<n)
    (hp : 0<x) (small : x<n) (div3 : n%3=0) (fac : 3*n=3^J*m)
    (hit : F t x=3*n+1) (cap : ∀ i≤t, F i x≤H) :
    (J:Int)*(3*n)<H ∧ J<P t x := by
  cases t with
  | zero => change x=3*n+1 at hit; omega
  | succ t =>
    rw [last_step] at hit
    by_cases ev : F t x%2=0
    · have pre : F t x=2+2*3^J*m := by
        simp [step,ev] at hit
        have e : F t x=2*(3*n+1) := by omega
        rw [e]; grind only
      have pm : 0<m := by
        have p : 0<(3:Int)^J := Int.pow_pos (by decide)
        apply Classical.byContradiction
        intro h
        have v := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt p) (by omega : m≤0)
        omega
      have twice : 2*(3:Int)^J*m=2*(3*n) := by rw [Int.mul_assoc,←fac]
      have bud : (3*n)*H*2+(0:Int)*(3*n)*(2*3^J*m)≤H*(2*3^J*m) := by rw [twice]; grind only
      have res := reverse_budget t x H (3*n) J J 0 m 2 hp (by omega) pm (by decide)
        (by omega) pre (fun i hi => cap i (by omega)) bud
      rw [last_count]; simp [ev]
      exact res.resolve_left (by omega)
    · have reach : F t x=n := by simp [step,ev] at hit; omega
      have bad := before_multiple x n hp t div3 reach
      omega


/-- Uniform witnesses from one row of a congruence, with a fixed source clock. -/
theorem fast_source (n m : Int) (j p : Nat) (hn : 0<n) (pp : 0<p)
    (margin : 3*(2:Int)^j*2^p≤3^p)
    (row : (2:Int)^j*(3*n+1)+1=(3:Int)^p*m) :
    let x := (2:Int)^p*m-1
    0<x ∧ x<n ∧ F (2*p+j) x=3*n+1 := by
  dsimp only
  have two : 0<(2:Int)^j := Int.pow_pos (by decide)
  have th : 0<(3:Int)^p := Int.pow_pos (by decide)
  have pow : 1<(2:Int)^p := by
    cases p with
    | zero => omega
    | succ p => rw [Int.pow_succ]; have : 0<(2:Int)^p := Int.pow_pos (by decide); omega
  have high := Int.mul_pos two (by omega : 0<3*n+1)
  have mp : 0<m := by
    apply Classical.byContradiction
    intro neg
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt th) (by omega : m≤0)
    omega
  have lower := Int.mul_le_mul_of_nonneg_left (show 1≤m by omega) (Int.le_of_lt (by omega : 0<(2:Int)^p))
  have ample := Int.mul_le_mul_of_nonneg_right margin (show 0≤m by omega)
  have bound : 3*(2:Int)^j*(2^p*m)<3*2^j*(n+1) := by grind only
  have lt := Int.lt_of_mul_lt_mul_left bound (show 0≤3*(2:Int)^j by omega)
  refine ⟨by omega,by omega,?_⟩
  rw [time_add,Excursion.climb,←row]
  simp only [Int.add_sub_cancel]
  exact Excursion.halve_power _ _

private theorem fixed_margin (j : Nat) :
    3*(2:Int)^j*2^(2*j+4)≤3^(2*j+4) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+4=(2*j+4)+2 by omega,Int.pow_succ (2:Int) j,Int.pow_add (2:Int) (2*j+4) 2,Int.pow_add (3:Int) (2*j+4) 2]
    have right := Int.mul_le_mul_of_nonneg_right ih (by decide : (0:Int)≤8)
    have pos : 0<(3:Int)^(2*j+4) := Int.pow_pos (by decide)
    grind only

/-- Every arithmetic progression with positive initial value and positive step
    3^a U, where 3 does not divide U, contains an explicit subprogression of
    starts that meet a smaller orbit at 3n+1 with a uniform source clock. -/
theorem progression_contact (b U : Int) (a : Nat) (bp : 0<b) (up : 0<U) (unit : U%3≠0) :
    ∃ (q0 : Int) (p t : Nat), 0≤q0 ∧ t≤10*3^a+3 ∧ ∀ l : Int, 0≤l →
      let n := b+(3:Int)^a*U*(q0+3^p*l)
      ∃ x : Int, 0<x ∧ x<n ∧ F t x=3*n+1 := by
  obtain ⟨j,_,short,B,eq⟩ := Excursion.align a 0 (3*b+1) (by omega)
  let p := 2*j+4
  let S := (2:Int)^j*U
  have sp : 0<S := Int.mul_pos (Int.pow_pos (by decide)) up
  have su : S%3≠0 := by
    dsimp [S]
    clear eq short B p sp
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [Int.pow_succ]
      have h : (2:Int)^j*2*U=2*(2^j*U) := by grind only
      rw [h]; omega
  obtain ⟨i,_,_,V,aligned⟩ := Excursion.align p 0 S su
  have pow3 : 0<(3:Int)^(a+1) := Int.pow_pos (by decide)
  have two : 0<(2:Int)^j := Int.pow_pos (by decide)
  have pos := Int.mul_pos two (show 0<3*b+1 by omega)
  have Bp : 0<B := by
    apply Classical.byContradiction
    intro neg
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt pow3) (by omega : B≤0)
    omega
  let q0 := (2:Int)^i*B
  have qp : 0<q0 := Int.mul_pos (Int.pow_pos (by decide)) Bp
  refine ⟨q0,p,2*p+j,by omega,by dsimp [p]; omega,?_⟩
  intro l lp
  let q := q0+(3:Int)^p*l
  let n := b+(3:Int)^a*U*q
  let m := (3:Int)^(a+1)*(3*V*B+S*l)
  have ep : (2:Int)^j*(3*n+1)+1=(3:Int)^p*m := by
    have base : (2:Int)^j*(3*n+1)+1=(3:Int)^(a+1)*(B+S*q) := by
      have pa := Int.pow_succ (3:Int) a
      dsimp [n,S]; rw [pa] at eq ⊢; grind only
    have mul := congrArg (·*B) aligned
    rw [Int.pow_succ] at mul
    have factor : B+S*q=(3:Int)^p*(3*V*B+S*l) := by dsimp [q,q0]; grind only
    rw [base,factor]; dsimp [m]; grind only
  have qq : 0≤q := Int.add_nonneg (Int.le_of_lt qp) (Int.mul_nonneg (Int.pow_nonneg (by decide)) lp)
  have nn : 0<n := by
    have := Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg (by decide) : 0≤(3:Int)^a) (Int.le_of_lt up)) qq
    dsimp [n]; omega
  exact ⟨_,fast_source n m j p nn (by dsimp [p]; omega) (fixed_margin j) ep⟩

#print axioms first_image_barrier
#print axioms progression_contact
end CollatzGuardedSwitch.FirstImage
