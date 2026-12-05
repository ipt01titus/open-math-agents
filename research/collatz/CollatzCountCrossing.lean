import CollatzTwoOddSwitch

namespace CollatzGuardedSwitch.CountCrossing
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- On an even value the least two-odd ancestor is the floor of (A/B)*y.
    On an odd value use the direct descent test. -/
def weights (y : Int) : Nat × Nat :=
  if y%2=0 then
    let d := y/2
    if d%9=8 then (2,9) else
    if d%9=4 then (4,9) else
    if d%3=2 then (1,3) else
    if d%3=1 then (2,3) else (1,1)
  else (1,1)

def smaller (n y : Int) : Prop :=
  y<n ∨ ∃ d : Int, y=2*d ∧ 0<d ∧ minTwo d<n

theorem weights_positive (y : Int) : 0<(weights y).1 ∧ 0<(weights y).2 := by
  unfold weights
  dsimp only
  repeat' split
  all_goals decide

theorem smaller_iff (n y : Int) (hy : 0<y) :
    smaller n y ↔ ((weights y).1:Int)*y < ((weights y).2:Int)*n := by
  unfold smaller weights
  by_cases even : y%2=0
  · have eq : y=2*(y/2) := by omega
    have dpos : 0<y/2 := by omega
    have ident : (∃ d : Int, y=2*d ∧ 0<d ∧ minTwo d<n) ↔ minTwo (y/2)<n := by
      constructor
      · rintro ⟨d,h,_,v⟩; rwa [show y/2=d by omega]
      · intro v; exact ⟨y/2,eq,dpos,v⟩
    rw [ident,if_pos even]
    unfold minTwo
    simp only
    split <;> (try split) <;> (try split) <;> (try split) <;>
      simp only <;> grind
  · have impossible : ¬∃ d : Int, y=2*d ∧ 0<d ∧ minTwo d<n := by
      rintro ⟨d,hd,_,_⟩; omega
    simp [even,impossible]

/-- Every prefix which has yet to drop has a controlled accumulated additive error.
    The estimate holds through repetitions as well. -/
theorem prefix_budget (n : Int) (t : Nat)
    (floor : ∀ i<t, n≤F i n) :
    (3*n-(P t n:Int))*((2:Int)^(E t n)*F t n) ≤ 3*n*((3:Int)^(P t n)*n) := by
  induction t with
  | zero => simp [P,E,F]
  | succ t ih =>
    have prev := ih (fun i hi => floor i (by omega))
    let y := F t n
    have high : n≤y := floor t (by omega)
    have hF : F (t+1) n=step y := by rw [time_add]; rfl
    have hP := odds_add t 1 n
    have counts := halving_count t n
    have next := halving_count (t+1) n
    by_cases par : y%2=0
    · have hp : P (t+1) n=P t n := by
        change P (t+1) n=P t n+P 1 y at hP
        simpa [P,par] using hP
      have he : E (t+1) n=E t n+1 := by omega
      have hY : 2*step y=y := by simp [step,par]; omega
      rw [hp,he,hF,Int.pow_succ]
      change (3*n-(P t n:Int))*((2:Int)^(E t n)*y) ≤ _ at prev
      have hmul : (2:Int)^(E t n)*2*step y=2^(E t n)*y := by rw [Int.mul_assoc,hY]
      rwa [hmul]
    · have hp : P (t+1) n=P t n+1 := by
        change P (t+1) n=P t n+P 1 y at hP
        simpa [P,par] using hP
      have he : E (t+1) n=E t n := by omega
      rw [hp,he,hF,Int.pow_succ]
      have hY : step y=3*y+1 := by simp [step,par]
      rw [hY]
      have localBound : (3*n-((P t n+1:Nat):Int))*(3*y+1) ≤ 3*((3*n-(P t n:Int))*y) := by
        have h : 3*n-(P t n:Int)-1≤3*y := by omega
        grind only
      have mul := Int.mul_le_mul_of_nonneg_left localBound
        (Int.pow_nonneg (by decide) : 0≤(2:Int)^(E t n))
      change (3*n-(P t n:Int))*((2:Int)^(E t n)*y) ≤ _ at prev
      grind only

/-- If the multiplicative prediction is falsely positive, the integer gap
    between the weighted powers must lie within this explicit narrow window. -/
theorem gap_window (n : Int) (hn : 0<n) (t : Nat)
    (floor : ∀ i<t, n≤F i n) (no : ¬smaller n (F t n)) :
    let A : Int := (weights (F t n)).1
    let B : Int := (weights (F t n)).2
    let Y := B*2^(E t n)
    let Z := A*3^(P t n)
    3*n*(Y-Z) ≤ (P t n:Int)*Y := by
  dsimp only
  let a : Int := (weights (F t n)).1
  let b : Int := (weights (F t n)).2
  have hp := weights_positive (F t n)
  have ap : 0<a := by dsimp [a]; omega
  have bp : 0<b := by dsimp [b]; omega
  have high : n≤F t n := by unfold smaller at no; omega
  have w : b*n≤a*F t n := by
    have iff := smaller_iff n (F t n) (by omega)
    have h := fun v => no (iff.mpr v)
    exact Int.le_of_not_gt h
  let u := (2:Int)^(E t n)
  let v := (3:Int)^(P t n)
  have up : 0<u := Int.pow_pos (by decide)
  have vp : 0<v := Int.pow_pos (by decide)
  change 3*n*(b*u-a*v) ≤ (P t n:Int)*(b*u)
  by_cases ok : 0≤3*n-(P t n:Int)
  · have ub := prefix_budget n t floor
    change (3*n-(P t n:Int))*(u*F t n) ≤ 3*n*(v*n) at ub
    have lo := Int.mul_le_mul_of_nonneg_left w (Int.mul_nonneg ok (Int.le_of_lt up))
    have top := Int.mul_le_mul_of_nonneg_left ub (Int.le_of_lt ap)
    have combined : n*(3*n*(b*u-a*v)) ≤ n*((P t n:Int)*(b*u)) := by grind only
    exact Int.le_of_mul_le_mul_left combined hn
  · have nz := Int.mul_le_mul_of_nonneg_right (by omega : 3*n≤(P t n:Int))
      (Int.mul_nonneg (Int.le_of_lt bp) (Int.le_of_lt up))
    have pos := Int.mul_nonneg (by omega : 0≤3*n) (Int.mul_nonneg (Int.le_of_lt ap) (Int.le_of_lt vp))
    grind only

theorem witness_implies_count (n : Int) (hn : 0<n) (t : Nat) (hit : smaller n (F t n)) :
    ((weights (F t n)).1:Int)*3^(P t n) < ((weights (F t n)).2:Int)*2^(E t n) := by
  have positive (j : Nat) (x : Int) (hx : 0<x) : 0<F j x := by
    induction j generalizing x with
    | zero => exact hx
    | succ j ih => exact ih _ (pos_step _ hx)
  have w := (smaller_iff n (F t n) (positive t n hn)).mp hit
  let a : Int := (weights (F t n)).1
  let b : Int := (weights (F t n)).2
  let u := (2:Int)^(E t n)
  let v := (3:Int)^(P t n)
  have ap := (weights_positive (F t n)).1
  have slope := slope_bound t n
  change v*n≤u*F t n at slope
  change a*F t n<b*n at w
  have lo := Int.mul_le_mul_of_nonneg_left slope (by dsimp [a]; omega : 0≤a)
  have hi := Int.mul_lt_mul_of_pos_left w (Int.pow_pos (by decide) : 0<u)
  have h : n*(a*v)<n*(b*u) := by grind only
  exact Int.lt_of_mul_lt_mul_left h (Int.le_of_lt hn)

def firstExponent (z b : Nat) : Nat :=
  if z/b=0 then 0 else (z/b).log2+1

private theorem first_exponent_spec (z b : Nat) (bp : 0<b) (e : Nat) :
    z < b*2^e ↔ firstExponent z b≤e := by
  have div : z / b < 2^e ↔ z < b*2^e := by
    rw [Nat.div_lt_iff_lt_mul bp,Nat.mul_comm]
  rw [←div]
  unfold firstExponent
  split
  · rename_i h; rw [h]; simp [Nat.pow_pos]
  · rename_i h
    rw [←Nat.log2_lt h]
    omega

/-- Sufficient original size at one odd count; the worst halving count is
    the least one with a strictly contracting weighted multiplier. -/
def rowThreshold (a b p : Nat) : Nat :=
  let z := a*3^p
  let y := b*2^(firstExponent z b)
  p*y/(3*(y-z))+1

def threshold (p : Nat) : Nat :=
  max (rowThreshold 1 1 p) (max (rowThreshold 2 3 p) (max (rowThreshold 1 3 p)
    (max (rowThreshold 4 9 p) (rowThreshold 2 9 p))))

private theorem threshold_row (y : Int) (p : Nat) :
    rowThreshold (weights y).1 (weights y).2 p ≤ threshold p := by
  unfold weights threshold
  dsimp only
  repeat' split
  all_goals dsimp only; omega

private theorem threshold_sound (n p a b e : Nat) (bp : 0<b)
    (contract : a*3^p < b*2^e) (large : rowThreshold a b p ≤ n) :
    p*(b*2^e)+3*n*(a*3^p)<3*n*(b*2^e) := by
  let z := a*3^p
  let f := firstExponent z b
  let y := b*2^f
  let big := b*2^e
  have zy : z<y := (first_exponent_spec z b bp f).mpr (Nat.le_refl f)
  have ex := (first_exponent_spec z b bp e).mp contract
  have yb : y≤big := Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by decide) ex)
  change p*y/(3*(y-z))+1≤n at large
  have den : 0<3*(y-z) := by omega
  have r := (Nat.div_lt_iff_lt_mul den).mp (show p*y/(3*(y-z))<n by omega)
  have eq : y=z+(y-z) := by omega
  have base : p*y+3*n*z<3*n*y := by
    calc
      _ < n*(3*(y-z))+3*n*z := by omega
      _ = 3*n*(z+(y-z)) := by grind only
      _ = _ := by rw [←eq]
  have pc : p<3*n := Nat.lt_of_mul_lt_mul_right (show p*y<(3*n)*y by omega)
  have extra := Nat.mul_le_mul_right (big-y) (Nat.le_of_lt pc)
  change p*big+3*n*z<3*n*big
  have inc : y+(big-y)=big := by omega
  have ep := Nat.mul_add p y (big-y)
  have en := Nat.mul_add (3*n) y (big-y)
  rw [inc] at ep en
  omega

def crossing (n : Int) (t : Nat) : Prop :=
  (weights (F t n)).1*3^(P t n) < (weights (F t n)).2*2^(E t n)

theorem certified_crossing (n : Nat) (hn : 0<n) (t : Nat) (floor : ∀ i<t, (n:Int)≤F i n)
    (large : threshold (P t n) ≤ n) :
    crossing n t ↔ smaller n (F t n) := by
  constructor
  · intro test
    apply Classical.byContradiction
    intro no
    have window := gap_window n (by omega) t floor no
    have bound := Nat.le_trans (threshold_row (F t n) (P t n)) large
    have contradicts := threshold_sound n _ _ _ _ (weights_positive (F t n)).2 test bound
    have cast : ((P t n*((weights (F t n)).2*2^(E t n))+3*n*((weights (F t n)).1*3^(P t n)):Nat):Int) <
        ((3*n*((weights (F t n)).2*2^(E t n)):Nat):Int) := by exact_mod_cast contradicts
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int] at cast
    dsimp only at window
    grind only
  · intro h
    have exactCount := witness_implies_count n (by omega) t h
    exact Int.ofNat_lt.mp exactCount

#print axioms gap_window
#print axioms certified_crossing
end CollatzGuardedSwitch.CountCrossing
