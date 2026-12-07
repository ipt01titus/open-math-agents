import BlockAvoidance

namespace FixedWindow
open NinthStep UniversalMeeting IndexWords WindowCount ProgressionGate BlockAvoidance

/-- Only the clock on the larger index is variable. -/
def direct (B k : Nat) := ∃ l t, l<k ∧ t≤B ∧ F t (family k)=F 138 (family l)
noncomputable def missingDirect (B K n : Nat) : Nat := by
  classical
  exact total n (fun i=>flag (¬direct B (K+i)))

private theorem max_odds (m x : Nat) : odds m x≤m := by
  induction m generalizing x with
  | zero => exact Nat.le_refl _
  | succ m ih => rw [odds]; have a := ih (S x); omega

private theorem anchor_lt {k l : Nat} (h : anchor l<anchor k) : l<k := by
  by_cases yes : l<k
  · exact yes
  have d := Nat.mul_le_mul_left (3^116) (show k≤l by omega)
  unfold anchor at h; omega

/-- An actual run of h halvings in the low part of the trajectory visits a
smaller anchor itself, so no extra steps at all are needed on the small arm. -/
theorem after_run (h q j k : Nat) (per : P≤h) (size : h*q=j) (pos : 0<j)
    (large : 2^(79*j)≤k) (few : odds (80*j) (anchor k)≤48*j)
    (hit : avoids h q (walk (80*j) (anchor k))=false) : direct (138+130*j) k := by
  let x := anchor k
  let y := walk (80*j) x
  obtain ⟨t,clock,dvd⟩ := find_run h q y hit
  let w := walk t y
  obtain ⟨z,eq⟩ := Nat.dvd_iff_mod_eq_zero.mpr dvd
  change w=2^h*z at eq
  have unit := preserves t y (preserves (80*j) x (anchor_unit k))
  change w%3≠0 at unit
  have zu : z%3≠0 := by
    intro bad; apply unit; rw [eq,Nat.mul_mod,bad]; simp
  obtain ⟨e,l,ep,rep⟩ := canonical z zu
  have wh : w=2^(h-e)*anchor l := by
    rw [eq,rep,←Nat.mul_assoc,←Nat.pow_add,show h-e+e=h by omega]
  have low := room j k t large few (by omega)
  have sm := double_bound t y
  have le : anchor l≤w := by rw [wh]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have lsmall : l<k := anchor_lt (Nat.lt_of_le_of_lt (Nat.le_trans le sm) low)
  let a := 80*j+odds (80*j) x
  let b := t+odds t y
  have ct := max_odds t y
  refine ⟨l,138+a+b+(h-e),lsmall,?_,?_⟩
  · dsimp [a,b,x] at *; omega
  · rw [compose (138+a+b) (h-e),compose (138+a) b,compose 138 a,affine]
    change F (h-e) (F (t+odds t y) (F (80*j+odds (80*j) x) x))=F 138 (family l)
    rw [ordinary]; change F (h-e) (F (t+odds t y) y)=F 138 (family l)
    rw [ordinary]; change F (h-e) w=F 138 (family l)
    rw [wh,halves,affine]

/-- Every translated window. The bound divided by its length is
2/2^j + (1-1/2^h)^q, with j=h*q. -/
theorem window (h q j K : Nat) (per : P≤h) (size : h*q=j) (pos : 0<j) :
    missingDirect (138+130*j) K (2^(81*j))≤2^(80*j)*((2^h-1)^q+2) := by
  classical
  let m := 80*j
  let R := 2^m
  let N := 2^j
  let B := 138+130*j
  let C := (2^h-1)^q
  let f := fun i=>flag (¬direct B (K+i))
  let short := fun i=>flag (i<2^(79*j))
  let many := fun i=>flag (48*j<odds m (anchor (K+i)))
  let avoid := fun i=>flag (avoids h q (walk m (anchor (K+i)))=true)
  have span : 2^(81*j)=R*N := by
    dsimp [R,N,m]; rw [←Nat.pow_add]; congr 1; omega
  have hpoint (i : Nat) : f i≤(short i+many i)+avoid i := by
    by_cases a : i<2^(79*j)
    · dsimp [f,short,flag]; rw [if_pos a]; split <;> omega
    by_cases b : 48*j<odds m (anchor (K+i))
    · dsimp [f,many,flag]; rw [if_pos b]; split <;> omega
    by_cases c : avoids h q (walk m (anchor (K+i)))=true
    · dsimp [f,avoid,flag]; rw [if_pos c]; split <;> omega
    have good := after_run h q j (K+i) per size pos (by omega) (by change odds m _≤_; omega)
      (by cases hh : avoids h q (walk m (anchor (K+i))) <;> simp_all [m])
    simp [f,flag,good,B]
  have first : total (R*N) short≤R := by
    have eq : total (R*N) short=min (R*N) (2^(79*j)) := WindowCount.initial _ _
    exact Nat.le_trans (eq ▸ Nat.min_le_right _ _) (Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega))
  have affineFamily (i z : Nat) :
      anchor (K+(R*z+i))=anchor (K+i)+2^m*(M*z) := by
    change v+M*(K+(2^m*z+i))=v+M*(K+i)+2^m*(M*z); grind only
  have second : total (R*N) many≤R := by
    rw [rectangle]
    have row (i : Nat) : total N (fun z=>many (R*z+i))=N*many i := by
      have eq (z : Nat) : many (R*z+i)=many i := by
        dsimp only [many]; rw [affineFamily,(lift m _ _).1]
      rw [same _ eq,total_const]
    rw [same _ row,scale]
    have bound := Nat.mul_le_mul_left N (odd_exceptions j K)
    have product : N*2^(79*j)=R := by
      dsimp [N,R,m]; rw [←Nat.pow_add]; congr 1; omega
    rw [product] at bound; exact bound
  have third : total (R*N) avoid≤R*C := by
    rw [rectangle]
    have row (i : Nat) : total N (fun z=>avoid (R*z+i))≤C := by
      let a := anchor (K+i)
      let d := 3^(odds m a)*M
      have odd : d%2=1 := by simp [d,M,Nat.mul_mod,Nat.pow_mod]
      have eq (z : Nat) : avoid (R*z+i)=flag (avoids h q (walk m a+d*z)=true) := by
        dsimp only [avoid]; rw [affineFamily,(lift m _ _).2]
        dsimp only [a,d]; rw [Nat.mul_assoc]
      rw [same _ eq]; have c := avoid_count h q d (walk m a) odd
      rw [size] at c; exact c
    have bound := mono R row; rw [total_const] at bound; exact bound
  have all := mono (R*N) hpoint
  rw [WindowCount.add,WindowCount.add] at all
  change total (2^(81*j)) f≤R*(C+2)
  rw [span,Nat.mul_add]; omega

private theorem bernoulli (a n : Nat) :
    a^(n+1)+(n+1)*a^n≤(a+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have more := Nat.mul_le_mul_right (a+1) ih
    have eq : (a^(n+1)+(n+1)*a^n)*(a+1)=
        (a^(n+1+1)+(n+1+1)*a^(n+1))+(n+1)*a^n := by
      simp only [Nat.pow_succ]; grind only
    rw [eq] at more
    calc
      _ ≤ (a^(n+1+1)+(n+1+1)*a^(n+1))+(n+1)*a^n := Nat.le_add_right _ _
      _ ≤ (a+1)^(n+1)*(a+1) := more
      _ = (a+1)^(n+1+1) := (Nat.pow_succ _ _).symm

private theorem halve_bad (u : Nat) (up : 0<u) : 2*(u-1)^u≤u^u := by
  let a := u-1
  have su : u=a+1 := by dsimp [a]; omega
  have b := bernoulli a a
  have e : a^(a+1)+(a+1)*a^a=2*a^(a+1)+a^a := by rw [Nat.pow_succ]; grind only
  rw [e] at b
  change 2*a^u≤u^u; rw [su]; omega

/-- A completely explicit window for a requested exceptional fraction.
Set q=(2^h)*d, j=h*q. Then its missing proportion is at most 2^(1-d). -/
theorem precision (h d j K : Nat) (per : P≤h) (sz : h*(2^h*d)=j) (long : d+1≤j) :
    2^d*missingDirect (138+130*j) K (2^(81*j))≤2*2^(81*j) := by
  let U := 2^h
  let C := (U-1)^(U*d)
  let R := 2^(80*j)
  have ans := window h (U*d) j K per sz (by omega)
  change missingDirect _ _ _≤R*(C+2) at ans
  have z := Nat.pow_le_pow_left (halve_bad U (Nat.pow_pos (by decide))) d
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at z
  have jpow : U^(U*d)=2^j := by dsimp only [U]; rw [←Nat.pow_mul,sz]
  change 2^d*C≤U^(U*d) at z
  rw [jpow] at z
  have small : 2^d*2≤2^j := by rw [←Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) long
  have sum : 2^d*(C+2)≤2*2^j := by rw [Nat.mul_add]; omega
  have span : R*2^j=2^(81*j) := by dsimp [R]; rw [←Nat.pow_add]; congr 1; omega
  calc
    _ ≤ 2^d*(R*(C+2)) := Nat.mul_le_mul_left _ ans
    _ = R*(2^d*(C+2)) := by ac_rfl
    _ ≤ R*(2*2^j) := Nat.mul_le_mul_left _ sum
    _ = 2*2^(81*j) := by rw [←span]; ac_rfl

#print axioms after_run
#print axioms window
#print axioms precision
end FixedWindow
