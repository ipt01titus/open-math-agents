import CollatzTwoOddSwitch

namespace CollatzGuardedSwitch.Excursion
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem positive_iter (t : Nat) (x : Int) (hx : 0<x) : 0<F t x := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih => exact ih _ (pos_step _ hx)

private theorem pair_upper (x : Int) (hx : 0<x) : 2*(F 2 x+2) ≤ 3*(x+2) := by
  simp only [F,step]
  split <;> split <;> omega

/-- At odd terminal times the last move into a value 2 mod 3 is a halving. -/
theorem short_peak (j t : Nat) (x y : Int) (hx : 0<x) (res : y%3=2)
    (ht : t≤2*j+1) (hit : F t x=y) :
    (2:Int)^j*(y+2) ≤ (3:Int)^j*(x+2) := by
  induction j generalizing t x with
  | zero =>
    have casesT : t=0 ∨ t=1 := by omega
    rcases casesT with rfl|rfl
    · simpa [F] using Int.le_of_eq hit.symm
    · simp [F,step] at hit
      split at hit <;> simp <;> omega
  | succ j ih =>
    have yp := positive_iter t x hx
    by_cases small : t≤1
    · have h := ih t x hx (by omega) hit
      have right : 0≤(3:Int)^j*(x+2) :=
        Int.mul_nonneg (Int.pow_nonneg (by decide)) (by omega)
      simp only [Int.pow_succ]
      grind only
    · let u := t-2
      have splitT : t=2+u := by dsimp [u]; omega
      rw [splitT,time_add] at hit
      have h := ih u (F 2 x) (positive_iter 2 x hx) (by omega) hit
      have b := Int.mul_le_mul_of_nonneg_left (pair_upper x hx) (Int.pow_nonneg (by decide) : 0≤(3:Int)^j)
      simp only [Int.pow_succ]
      grind only

private theorem one_cycle (t : Nat) (x : Int) (h : x=1 ∨ x=2 ∨ x=4) :
    F t x=1 ∨ F t x=2 ∨ F t x=4 := by
  induction t generalizing x with
  | zero => exact h
  | succ t ih =>
    apply ih
    rcases h with rfl|rfl|rfl <;> decide

private theorem least_witness (A : Nat → Prop) (s : Nat) (hs : A s) :
    ∃ n, A n ∧ ∀ x, A x → n≤x := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h : ∃ x, x<s ∧ A x
    · obtain ⟨x,lt,ok⟩ := h
      exact ih x lt ok
    · exact ⟨s,hs,fun x ok => by
        apply Classical.byContradiction
        intro bad
        exact h ⟨x,by omega,ok⟩⟩

/-- Choose the least positive ancestor of a reachable peak. Its entire prefix
    to the peak is invisible to every smaller positive source at every time. -/
theorem protected_peak (s : Nat) (y : Int) (hs : 0<s) (hy : 4<y)
    (reachable : ∃ t, F t (s:Int)=y) :
    ∃ n : Nat, 1<n ∧ n≤s ∧ ∃ t, F t (n:Int)=y ∧
      ∀ i≤t, (n:Int)≤F i n ∧
        ∀ x : Nat, 0<x → x<n → ∀ u, F u x ≠ F i n := by
  classical
  let A (n : Nat) := 0<n ∧ ∃ t, F t (n:Int)=y
  obtain ⟨n,spec,minimal'⟩ := least_witness A s ⟨hs,reachable⟩
  have minimal {x : Nat} (h : A x) : n≤x := minimal' x h
  obtain ⟨pos,t,hit⟩ := spec
  have notOne : 1<n := by
    apply Classical.byContradiction
    intro h
    have eq : n=1 := by omega
    rw [eq] at hit
    have c := one_cycle t 1 (Or.inl rfl)
    change F t 1=y at hit
    omega
  refine ⟨n,notOne,minimal ⟨hs,reachable⟩,t,hit,?_⟩
  intro i hi
  have tail : F (t-i) (F i n)=y := by rw [←time_add,show i+(t-i)=t by omega,hit]
  have timePos := positive_iter i n (by omega)
  have conv : ((F i n).toNat:Int)=F i n := by omega
  have lb := minimal (x := (F i n).toNat) ⟨by omega,t-i,by rw [conv,tail]⟩
  refine ⟨by omega,?_⟩
  intro x xp xl u merge
  have bad := minimal (x := x) ⟨xp,u+(t-i),by rw [time_add,merge,tail]⟩
  omega

/-- k consecutive compressed odd rises, counted in ordinary time. -/
theorem climb (k : Nat) (m : Int) :
    F (2*k) ((2:Int)^k*m-1) = (3:Int)^k*m-1 := by
  induction k generalizing m with
  | zero => simp [F]
  | succ k ih =>
    have st (w : Int) : F 2 (2*w-1)=3*w-1 := by simp [F,step]; omega
    rw [show 2*(k+1)=2+2*k by omega,time_add,Int.pow_succ]
    have arg : (2:Int)^k*2*m-1=2*(2^k*m)-1 := by grind only
    rw [arg,st]
    have arg' : 3*((2:Int)^k*m)-1=2^k*(3*m)-1 := by grind only
    rw [arg',ih,Int.pow_succ]; grind only

/-- A binary power whose predecessor has the required ternary divisibility. -/
theorem ternary_unit (r : Nat) : ∃ u : Int, 0<u ∧ u%3=1 ∧
    (4:Int)^(3^r)=1+3*(3:Int)^r*u := by
  induction r with
  | zero => exact ⟨1,by decide,by decide,by decide⟩
  | succ r ih =>
    obtain ⟨u,hu,ur,eq⟩ := ih
    let a := (3:Int)^r*u
    have ap : 0<a := Int.mul_pos (Int.pow_pos (by decide)) hu
    have pos := Int.mul_pos (by omega : 0<3*a) ap
    have residue : u*(1+3*a+3*a*a)=u+3*(u*a+u*a*a) := by grind only
    refine ⟨u*(1+3*a+3*a*a),Int.mul_pos hu (by omega),by rw [residue]; omega,?_⟩
    rw [Nat.pow_succ,Int.pow_mul,eq,Int.pow_succ (3:Int) r]
    change (1+3*(3:Int)^r*u)^3 = _
    simp only [Int.pow_succ,Int.pow_zero]
    dsimp [a]; grind only

private theorem powers_margin (h : Nat) :
    (2:Int)^h*8*2^(2*h+6) ≤ (3:Int)^(2*h+6) := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [show 2*(h+1)+6=(2*h+6)+2 by omega,Int.pow_add (2:Int) (2*h+6) 2,Int.pow_add (3:Int) (2*h+6) 2,Int.pow_succ (2:Int) h]
    have p : 0≤(3:Int)^(2*h+6) := Int.pow_nonneg (by decide)
    grind only

/-- Two explicit climbs share a tail through 4s+1. Both clocks are ordinary. -/
private theorem two_climbs (a b : Nat) (u : Int) (divides : (2:Int)^(b+2)=1+3^a*u) :
    ∃ t, F t ((2:Int)^a*(2*u)-1)=(3:Int)^(b+1)-1 := by
  refine ⟨2*a+(4+2*b),?_⟩
  rw [time_add,climb,time_add]
  have z : (3:Int)^a*(2*u)-1=8*(2:Int)^b-3 := by
    rw [Int.pow_add] at divides
    grind only
  have bridge (v : Int) : F 4 (8*v-3)=3*v-1 := by simp [F,step]; omega
  rw [z,bridge]
  have commute : 3*(2:Int)^b=(2:Int)^b*3 := Int.mul_comm _ _
  rw [commute,climb,Int.pow_succ]

/-- Every additive allowance beyond twice the binary logarithm fails, even
    with unrestricted smaller starts and unrestricted source clocks. -/
theorem logarithmic_barrier (h : Nat) :
    ∃ n k : Nat, 1<n ∧ (2:Int)^h*((n:Int)+2)≤(2:Int)^k ∧
        ∀ i≤2*k+1, (n:Int)≤F i n ∧
          ∀ x : Nat, 0<x → x<n → ∀ u, F u x ≠ F i n := by
  let r := 2*h+5
  let a := r+1
  let b := 2*(3^r-1)
  let k := b+1
  obtain ⟨u,hu,_,base⟩ := ternary_unit r
  have nonzero : 0<(3:Nat)^r := Nat.pow_pos (by decide)
  have ex : b+2=2*3^r := by unfold b; omega
  have eq : (2:Int)^(b+2)=1+3^a*u := by
    rw [ex,Int.pow_mul]
    change (4:Int)^(3^r)=1+3^(r+1)*u
    rw [base,Int.pow_succ]; grind only
  have src := two_climbs a b u eq
  let s := (2:Int)^a*(2*u)-1
  have tw : 0<(2:Int)^a := Int.pow_pos (by decide)
  have v : 0<(2:Int)^a*u := Int.mul_pos tw hu
  have sx : s=2*((2:Int)^a*u)-1 := by dsimp [s]; grind only
  have sp : 0<s := by omega
  have sc : (s.toNat:Int)=s := by omega
  have reach : ∃ t, F t (s.toNat:Int)=(3:Int)^k-1 := by rw [sc]; exact src
  have pm : (2:Int)^h*8*(2:Int)^a≤(3:Int)^a := powers_margin h
  have mul := Int.mul_le_mul_of_nonneg_right pm (Int.le_of_lt hu)
  have hpos : 0<(2:Int)^h := Int.pow_pos (by decide)
  have prod := Int.mul_le_mul_of_nonneg_left (show 1≤(2:Int)^a*u by omega) (Int.le_of_lt hpos)
  have double : (2:Int)^(b+2)=2*(2:Int)^k := by
    change (2:Int)^(k+1)=2*2^k
    rw [Int.pow_succ]; grind only
  rw [double] at eq
  have small : (2:Int)^h*(s+2) ≤ (2:Int)^k := by
    rw [sx]
    grind only
  have kbig : 2≤k := by
    have rr : 3^r=3^(2*h+4)*3 := Nat.pow_succ 3 (2*h+4)
    have nz : 0<(3:Nat)^(2*h+4) := Nat.pow_pos (by decide)
    unfold k b; omega
  have expand : k=(k-2)+2 := by omega
  have pp : 0<(3:Int)^(k-2) := Int.pow_pos (by decide)
  have big : 4<(3:Int)^k-1 := by rw [expand,Int.pow_add]; omega
  have yr : ((3:Int)^k-1)%3=2 := by
    change ((3:Int)^(b+1)-1)%3=2
    rw [Int.pow_succ]; omega
  obtain ⟨n,hn,le,t,hit,guard⟩ := protected_peak s.toNat _ (by omega) big reach
  have ns : (n:Int)≤s := by omega
  have nb := Int.mul_le_mul_of_nonneg_left (by omega : (n:Int)+2≤s+2) (Int.le_of_lt hpos)
  have bound : (2:Int)^h*((n:Int)+2)≤(2:Int)^k := by omega
  have lt : 2*k+1<t := by
    apply Classical.byContradiction
    intro bad
    have fail := short_peak k t n _ (by omega) yr (by omega) hit
    have naive := Int.mul_le_mul_of_nonneg_right (by omega : 1≤(2:Int)^h) (by omega : 0≤(n:Int)+2)
    have nb2 : (n:Int)+2≤(2:Int)^k := by omega
    have q := Int.mul_le_mul_of_nonneg_left nb2 (Int.pow_nonneg (by decide) : 0≤(3:Int)^k)
    have twk : 0<(2:Int)^k := Int.pow_pos (by decide)
    grind only
  exact ⟨n,k,hn,bound,fun i hi => guard i (by omega)⟩

theorem prefix_bound (x : Int) (t : Nat) : ∃ M : Int, ∀ i≤t, F i x≤M := by
  induction t with
  | zero =>
    refine ⟨x,?_⟩
    intro i hi
    have eq : i=0 := by omega
    rw [eq]; exact Int.le_refl x
  | succ t ih =>
    obtain ⟨M,h⟩ := ih
    refine ⟨max M (F (t+1) x),?_⟩
    intro i hi
    by_cases small : i≤t
    · have := h i small; omega
    · have eq : i=t+1 := by omega
      rw [eq]; omega

private theorem two_pow_size (j : Nat) : (j:Int)<(2:Int)^j := by
  induction j with
  | zero => decide
  | succ j ih => rw [Int.pow_succ]; omega

private theorem below_27 (n : Nat) (hn : 0<n) (small : n<27) (t : Nat) :
    F t (n:Int)≠92 := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    by_cases low : n<3
    · have h := one_cycle t n (by omega)
      omega
    · have table : ∀ i : Fin 27, 3≤i.val → escapes 92 (i.val:Int) 64 (i.val:Int)=true := by decide
      apply escape_sound 92 n _ 64 n (by omega) (table ⟨n,small⟩ (by change 3≤n; omega)) t
      intro z pos lt j
      have c : (z.toNat:Int)=z := by omega
      rw [←c]
      exact ih z.toNat (by omega) (by omega) (by omega) j

theorem first_witness_27 :
    (∀ i : Fin 95, (27:Int)≤F i.val 27 ∧
        ∀ x : Nat, 0<x → x<27 → ∀ u, F u x ≠ F i.val 27) ∧
    F 95 27=46 ∧ F 1 15=46 ∧ F 96 27=23 ∧ F 111 27=1 := by
  refine ⟨?_,by decide⟩
  intro i
  have above : ∀ j : Fin 95, (27:Int)≤F j.val 27 := by decide
  refine ⟨above i,?_⟩
  intro x pos small u hit
  have same := congrArg (F (94-i.val)) hit
  have add : i.val+(94-i.val)=94 := by omega
  rw [←time_add,←time_add,add,show F 94 27=92 by decide] at same
  exact below_27 x pos small _ same

private theorem bounded_cycle (b : Int) (p : Nat) (hp : 0<p) (cycle : F p b=b) :
    ∃ M : Int, ∀ i, F i b≤M := by
  obtain ⟨M,pre⟩ := prefix_bound b p
  refine ⟨M,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i≤p
    · exact pre i small
    · have eq : i=p+(i-p) := by omega
      have h := ih (i-p) (by omega)
      rwa [eq,time_add,cycle]

/-- On one orbit, the values which can still reach a fixed b are bounded,
    including when the orbit itself is unbounded. -/
private theorem bounded_ancestors (x b : Int) : ∃ M : Int, ∀ i j,
    F j (F i x)=b → F i x≤M := by
  by_cases reaches : ∃ t, F t x=b
  · obtain ⟨t,hit⟩ := reaches
    obtain ⟨L,pre⟩ := prefix_bound x t
    by_cases loop : ∃ p, 0<p ∧ F p b=b
    · obtain ⟨p,hp,h⟩ := loop
      obtain ⟨M,bound⟩ := bounded_cycle b p hp h
      refine ⟨max L M,?_⟩
      intro i j _
      by_cases small : i≤t
      · have := pre i small; omega
      · have eq : i=t+(i-t) := by omega
        rw [eq,time_add,hit]
        have := bound (i-t); omega
    · refine ⟨L,?_⟩
      intro i j h
      apply pre i
      apply Classical.byContradiction
      intro bad
      have eq : i=t+(i-t) := by omega
      rw [eq,time_add,hit,←time_add] at h
      exact loop ⟨i-t+j,by omega,h⟩
  · exact ⟨0,fun i j h => False.elim (reaches ⟨i+j,by rwa [time_add]⟩)⟩

private theorem finite_ancestors (B : Nat) (b : Int) : ∃ M : Int, ∀ n : Nat, n≤B →
    ∀ i j, F j (F i n)=b → F i n≤M := by
  induction B with
  | zero =>
    obtain ⟨L,h⟩ := bounded_ancestors 0 b
    refine ⟨L,?_⟩
    intro n le
    have eq : n=0 := by omega
    rw [eq]; exact h
  | succ B ih =>
    obtain ⟨M,old⟩ := ih
    obtain ⟨L,h⟩ := bounded_ancestors (B+1:Nat) b
    refine ⟨max L M,?_⟩
    intro n hn i j yes
    by_cases small : n≤B
    · have := old n small i j yes; omega
    · obtain rfl : n=B+1 := by omega
      have := h i j yes; omega

private theorem dyadic_unit (d : Nat) (b : Int) (unit : b%3≠0) :
    ((2:Int)^d*b)%3≠0 := by
  induction d with
  | zero => simpa
  | succ d ih =>
    rw [Int.pow_succ]
    have eq : (2:Int)^d*2*b=2*(2^d*b) := by grind only
    rw [eq]; omega

/-- 2^e b can be chosen arbitrarily far out in the residue -1 modulo 3^(r+1). -/
private theorem align (r D : Nat) (b : Int) (unit : b%3≠0) :
    ∃ e : Nat, D≤e ∧ e<D+2*3^r ∧ ∃ q : Int, (2:Int)^e*b+1=(3:Int)^(r+1)*q := by
  induction r with
  | zero =>
    let z := (2:Int)^D*b
    have hu : z%3≠0 := dyadic_unit D b unit
    by_cases h : z%3=2
    · exact ⟨D,Nat.le_refl _,by simp,(z+1)/3,by change z+1=3*((z+1)/3); omega⟩
    · refine ⟨D+1,by omega,by simp,(2*z+1)/3,?_⟩
      have eq : (2:Int)^(D+1)*b=2*z := by rw [Int.pow_succ]; dsimp [z]; grind only
      rw [eq]; change 2*z+1=3*((2*z+1)/3); omega
  | succ r ih =>
    obtain ⟨e,ed,eu,q,eq⟩ := ih
    obtain ⟨v,_,vr,f⟩ := ternary_unit r
    let N := (3:Int)^(r+1)
    let p := 2*3^r
    have nr : N%3=0 := by dsimp [N]; rw [Int.pow_succ]; omega
    have period : (2:Int)^p=1+N*v := by
      dsimp [p,N]; rw [Int.pow_mul,Int.pow_succ (3:Int) r]
      change (4:Int)^(3^r)=_; rw [f]; grind only
    have raise (a : Nat) (w : Int) (h : (2:Int)^a*b+1=N*w) :
        ∃ w', (2:Int)^(a+p)*b+1=N*w' ∧ w'%3=(w-1)%3 := by
      let z := (2:Int)^a*b
      have zr : z%3=2 := by
        have nz : (N*w)%3=0 := by rw [Int.mul_emod,nr]; simp
        change z+1=N*w at h; omega
      have vrz : (v*z)%3=2 := by rw [Int.mul_emod,vr,zr]; decide
      refine ⟨w+v*z,?_,by omega⟩
      rw [Int.pow_add,period]; dsimp [z]; grind only
    have finish (a : Nat) (ad : D≤a) (au : a<D+2*3^(r+1)) (w : Int) (h : (2:Int)^a*b+1=N*w) (z : w%3=0) :
        ∃ e : Nat, D≤e ∧ e<D+2*3^(r+1) ∧ ∃ q : Int, (2:Int)^e*b+1=(3:Int)^(r+1+1)*q := by
      refine ⟨a,ad,au,w/3,?_⟩
      have w3 : 3*(w/3)=w := by omega
      rw [h,Int.pow_succ (3:Int) (r+1)]
      change N*w=N*3*(w/3)
      rw [Int.mul_assoc,w3]
    have per : 2*3^(r+1)=3*p := by dsimp [p]; rw [Nat.pow_succ]; omega
    by_cases q0 : q%3=0
    · exact finish e ed (by dsimp [p] at per; omega) q eq q0
    obtain ⟨q1,c1,m1⟩ := raise e q eq
    by_cases q10 : q1%3=0
    · exact finish _ (by omega) (by dsimp [p] at *; omega) _ c1 q10
    obtain ⟨q2,c2,m2⟩ := raise (e+p) q1 c1
    exact finish _ (by omega) (by dsimp [p] at *; omega) _ c2 (by omega)

private theorem halve_power (j : Nat) (b : Int) : F j ((2:Int)^j*b)=b := by
  induction j with
  | zero => simp [F]
  | succ j ih =>
    have st (w : Int) : step (2*w)=w := by simp [step]
    have eq : (2:Int)^(j+1)*b=2*(2^j*b) := by rw [Int.pow_succ]; grind only
    rw [eq]; change F j (step (2*(2^j*b)))=b
    rw [st,ih]

/-- Above any cutoff, an arbitrarily long protected prefix is compatible
    with reaching *any* prescribed positive target prime to three. -/
theorem growing_target_barriers (b : Int) (bp : 0<b) (unit : b%3≠0) (B H₀ : Nat) :
    ∃ n H : Nat, H₀≤H ∧ B<n ∧ 1<n ∧ (n:Int)≤(2:Int)^(3^(H+3)) ∧
      (∃ t, F t (n:Int)=b) ∧
      ∀ i≤2*H+1, (n:Int)≤F i n ∧
        ∀ x : Nat, 0<x → x<n → ∀ u, F u x ≠ F i n := by
  obtain ⟨M,all⟩ := finite_ancestors B b
  let H := H₀+M.toNat+b.toNat+8
  let a := H+2
  obtain ⟨j,jbig,jcap,m,pow⟩ := align (H+1) (M.toNat+5) b unit
  let y := (2:Int)^j*b
  have two := two_pow_size j
  have lower := Int.mul_le_mul_of_nonneg_left (show 1≤b by omega)
    (Int.pow_nonneg (by decide) : 0≤(2:Int)^j)
  have big : M<y ∧ 4<y := by dsimp [y]; omega
  have endv : (3:Int)^a*m-1=y := by change y+1=(3:Int)^a*m at pow; omega
  have mp : 0<m := by
    apply Classical.byContradiction
    intro bad
    have neg := Int.mul_nonpos_of_nonneg_of_nonpos (Int.pow_nonneg (by decide) : 0≤(3:Int)^a)
      (by omega : m≤0)
    omega
  let s := (2:Int)^a*m-1
  have a2 : (2:Int)^a=(2:Int)^H*4 := by dsimp [a]; rw [Int.pow_add]; rfl
  have a3 : (3:Int)^a=(3:Int)^H*9 := by dsimp [a]; rw [Int.pow_add]; rfl
  have one : 0<(2:Int)^H*m := Int.mul_pos (Int.pow_pos (by decide)) mp
  have sp : 0<s := by dsimp [s]; rw [a2]; grind only
  have sc : (s.toNat:Int)=s := by omega
  have reach : ∃ t, F t (s.toNat:Int)=y := ⟨2*a,by rw [sc,climb,endv]⟩
  obtain ⟨n,hn,le,t,hit,guard⟩ := protected_peak s.toNat y (by omega) big.2 reach
  have down : F j y=b := halve_power j b
  have good : ∃ i, F i (n:Int)=b := ⟨t+j,by rw [time_add,hit,down]⟩
  have nb : B<n := by
    apply Classical.byContradiction
    intro bad
    have lim := all n (by omega) t j (by rw [hit,down])
    omega
  have yr : y%3=2 := by
    have fact : y=3*((3:Int)^H*3*m)-1 := by rw [←endv,a3]; grind only
    rw [fact]; omega
  have len : 2*H+1<t := by
    apply Classical.byContradiction
    intro bad
    have sh := short_peak H t n y (by omega) yr (by omega) hit
    have ns : (n:Int)+2≤s+2 := by omega
    have ub := Int.mul_le_mul_of_nonneg_left ns (Int.pow_nonneg (by decide) : 0≤(3:Int)^H)
    rw [←endv,a3] at sh
    dsimp [s] at ub; rw [a2] at ub
    have pos3 : 0<(3:Int)^H := Int.pow_pos (by decide)
    have pos2 : 0<(2:Int)^H := Int.pow_pos (by decide)
    have product := Int.mul_le_mul_of_nonneg_left (show 1≤(2:Int)^H*m by omega) (Int.le_of_lt pos3)
    grind only
  have cube (v : Nat) : v≤3^v := by
    induction v with
    | zero => decide
    | succ v ih =>
      have nz : 0<(3:Nat)^v := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
  have cap : j+H≤3^(H+3) := by
    rw [Nat.pow_add,show (3:Nat)^3=27 by decide]
    rw [Nat.pow_succ] at jcap
    have low : M.toNat+5≤H := by dsimp [H]; omega
    have := cube H
    omega
  have be : b≤(2:Int)^H := by
    have largeH := two_pow_size H
    have hb : b.toNat≤H := by dsimp [H]; omega
    omega
  have yb := Int.mul_le_mul_of_nonneg_left be (Int.pow_nonneg (by decide) : 0≤(2:Int)^j)
  change y≤(2:Int)^j*(2:Int)^H at yb
  rw [←Int.pow_add] at yb
  have monotone (v w : Nat) (h : v≤w) : (2:Int)^v≤(2:Int)^w := by
    have e : v+(w-v)=w := by omega
    have pos : 0<(2:Int)^(w-v) := Int.pow_pos (by decide)
    have mpos := Int.mul_le_mul_of_nonneg_left (show 1≤(2:Int)^(w-v) by omega)
      (Int.pow_nonneg (by decide) : 0≤(2:Int)^v)
    rw [←Int.pow_add,e] at mpos
    omega
  have top := monotone _ _ cap
  have before := (guard t (Nat.le_refl t)).1
  rw [hit] at before
  exact ⟨n,H,by dsimp [H]; omega,nb,hn,by omega,good,fun i hi => guard i (by omega)⟩

theorem target_barriers (b : Int) (bp : 0<b) (unit : b%3≠0) (B H : Nat) :
    ∃ n : Nat, B<n ∧ 1<n ∧ (∃ t, F t (n:Int)=b) ∧
      ∀ i≤2*H+1, (n:Int)≤F i n ∧
        ∀ x : Nat, 0<x → x<n → ∀ u, F u x ≠ F i n := by
  obtain ⟨n,K,le,gt,hn,_,ok,guard⟩ := growing_target_barriers b bp unit B H
  exact ⟨n,gt,hn,ok,fun i hi => guard i (by omega)⟩

theorem convergent_barriers (B H : Nat) :
    ∃ n : Nat, B<n ∧ 1<n ∧ (∃ t, F t (n:Int)=1) ∧
      ∀ i≤2*H+1, (n:Int)≤F i n ∧
        ∀ x : Nat, 0<x → x<n → ∀ u, F u x ≠ F i n :=
  target_barriers 1 (by decide) (by decide) B H

private theorem unit_descendant (n : Nat) (hn : 0<n) :
    ∃ j b, 0<b ∧ b%3≠0 ∧ F j (n:Int)=b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases odd : (n:Int)%2≠0
    · refine ⟨1,3*(n:Int)+1,by omega,by omega,?_⟩
      simp [F,step,odd]
    · have lt : n/2<n := by omega
      obtain ⟨j,b,hp,unit,reach⟩ := ih (n/2) lt (by omega)
      refine ⟨j+1,b,hp,unit,?_⟩
      change F j (step (n:Int))=b
      have eq : step (n:Int)=((n/2:Nat):Int) := by unfold step; split <;> omega
      rwa [eq]

private theorem convergent_tail (x b : Int) (i t : Nat) (hb : F i x=b) (ht : F t x=1) :
    ∃ j, F j b=1 := by
  by_cases small : i≤t
  · exact ⟨t-i,by rw [←hb,←time_add,show i+(t-i)=t by omega,ht]⟩
  · have eq : i=t+(i-t) := by omega
    rw [eq,time_add,ht] at hb
    have cy := one_cycle (i-t) 1 (Or.inl rfl)
    rw [hb] at cy
    rcases cy with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,by decide⟩
    · exact ⟨2,by decide⟩

/-- For *any* size cutoff and horizon the starts left by the two tests are
    sufficient for Collatz. Every orbit shares a positive future with one. -/
theorem sufficient_protected_starts (B H : Nat) :
    (∀ n : Nat, 0<n → ∃ t, F t (n:Int)=1) ↔
      (∀ n : Nat, B<n → 1<n →
        (∀ i≤2*H+1, (n:Int)≤F i n ∧
          ∀ x : Nat, 0<x → x<n → ∀ u, F u x ≠ F i n) →
        ∃ t, F t (n:Int)=1) := by
  constructor
  · intro all n _ hn _
    exact all n (by omega)
  · intro hard n hn
    obtain ⟨j,b,bp,unit,reach⟩ := unit_descendant n hn
    obtain ⟨x,large,gt,⟨t,joint⟩,guard⟩ := target_barriers b bp unit B H
    obtain ⟨i,success⟩ := hard x large gt guard
    obtain ⟨k,done⟩ := convergent_tail x b t i joint success
    exact ⟨j+k,by rw [time_add,reach,done]⟩

/-- A single sufficient set with a growing horizon given entirely in integers. -/
def candidate (n : Nat) : Prop :=
  1<n ∧ ∃ H : Nat, (n:Int)≤(2:Int)^(3^(H+3)) ∧
    ∀ i≤2*H+1, (n:Int)≤F i n ∧ ∀ x : Nat, 0<x → x<n → ∀ u, F u x ≠ F i n

theorem sufficient_candidates (B : Nat) :
    (∀ n : Nat, 0<n → ∃ t, F t (n:Int)=1) ↔
    (∀ n : Nat, B<n → candidate n → ∃ t, F t (n:Int)=1) := by
  constructor
  · intro all n _ hn; exact all n (by have := hn.1; omega)
  · intro hard n hn
    obtain ⟨j,b,bp,unit,reach⟩ := unit_descendant n hn
    obtain ⟨x,H,_,gt,hx,cap,⟨t,joint⟩,guard⟩ := growing_target_barriers b bp unit B 0
    obtain ⟨i,success⟩ := hard x gt ⟨hx,H,cap,guard⟩
    obtain ⟨k,done⟩ := convergent_tail x b t i joint success
    exact ⟨j+k,by rw [time_add,reach,done]⟩

/-- The computable outer test uses the smallest source with at most two odd
    moves for each even value in the prefix. The least feasible H suffices. -/
def passes (L n : Nat) : Prop :=
  1<n ∧ ∃ H : Nat, L≤H ∧ (n:Int)≤(2:Int)^(3^(H+3)) ∧
    ∀ i≤2*H+1, (n:Int)≤F i n ∧ ∀ d : Int, F i n=2*d → (n:Int)≤minTwo d

theorem sufficient_fast_test (B L : Nat) :
    (∀ n : Nat, 0<n → ∃ t, F t (n:Int)=1) ↔
    (∀ n : Nat, B<n → passes L n → ∃ t, F t (n:Int)=1) := by
  constructor
  · intro all n _ hn; exact all n (by have := hn.1; omega)
  · intro hard n hn
    obtain ⟨j,b,bp,unit,reach⟩ := unit_descendant n hn
    obtain ⟨x,H,hl,gt,hx,cap,⟨t,joint⟩,guard⟩ := growing_target_barriers b bp unit B L
    have ok : passes L x := by
      refine ⟨hx,H,hl,cap,?_⟩
      intro i hi
      obtain ⟨above,avoid⟩ := guard i hi
      refine ⟨above,?_⟩
      intro d eq
      have dp : 0<d := by omega
      have positive := (minTwo_self d dp).1
      obtain ⟨u,hit,_⟩ := minTwo_attains d dp
      apply Classical.byContradiction
      intro bad
      have cv : ((minTwo d).toNat:Int)=minTwo d := by omega
      have no := avoid (minTwo d).toNat (by omega) (by omega) u
      rw [cv,eq,hit] at no
      exact no rfl
    obtain ⟨i,success⟩ := hard x gt ok
    obtain ⟨k,done⟩ := convergent_tail x b t i joint success
    exact ⟨j+k,by rw [time_add,reach,done]⟩

#print axioms sufficient_fast_test
#print axioms growing_target_barriers
#print axioms sufficient_candidates
#print axioms first_witness_27
#print axioms logarithmic_barrier
#print axioms target_barriers
#print axioms convergent_barriers
#print axioms sufficient_protected_starts
end CollatzGuardedSwitch.Excursion
