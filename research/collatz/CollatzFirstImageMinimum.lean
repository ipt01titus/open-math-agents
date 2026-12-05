import CollatzFirstImage
import CollatzInputClock
import CollatzWaitingTime

namespace CollatzGuardedSwitch.FirstImage
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- On a pair of progressions, reject a reverse path if either the starting
    coefficient or the slope can go below the corresponding target threshold. -/
private def guard : Nat → Nat → Int → Int → Int → Int → Bool
  | 0, _, n, v, y, b => decide (n≤y ∧ v≤b)
  | h+1, p, n, v, y, b =>
    decide (n≤y ∧ v≤b) && (guard h p n v (2*y) (2*b) &&
      match p with
      | 0 => true
      | k+1 =>
        if b%6=0 then
          if y%6=4 then guard h k n v ((y-1)/3) (b/3) else true
        else
          (List.range 6).all fun r =>
            if (y+b*r)%6=4 then guard h k (n+v*r) (6*v) ((y+b*r-1)/3) (2*b)
            else true)

private theorem guard_sound (h p : Nat) (n v y b : Int)
    (ok : guard h p n v y b=true) (q x : Int) (qp : 0≤q)
    (t : Nat) (ht : t≤h) (hp : P t x≤p) (hit : F t x=y+b*q) :
    n+v*q≤x := by
  induction h generalizing p n v y b q t with
  | zero =>
    have := of_decide_eq_true ok
    change n≤y ∧ v≤b at this
    have := Int.mul_le_mul_of_nonneg_right this.2 qp
    obtain rfl : t=0 := by omega
    change x=y+b*q at hit; omega
  | succ h ih =>
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨bounds,evenBranch,oddBranch⟩ := ok
    cases t with
    | zero =>
      have := Int.mul_le_mul_of_nonneg_right bounds.2 qp
      change x=y+b*q at hit; omega
    | succ t =>
      let w := F t x
      have eq : step w=y+b*q := by
        rw [time_add t 1] at hit
        exact hit
      have count := odds_add t 1 x
      change P (t+1) x=P t x+P 1 w at count
      by_cases even : w%2=0
      · have before : F t x=2*y+2*b*q := by
          simp [step,even] at eq
          change w=_; have : w=2*(y+b*q) := by omega
          rw [this]; grind only
        rw [show P 1 w=0 by simp [P,even]] at count
        exact ih p n v _ _ evenBranch q qp t (by omega) (by omega) before
      · have trip : 3*w+1=y+b*q := by simpa [step,even] using eq
        have parity : (y+b*q)%6=4 := by omega
        rw [show P 1 w=1 by simp [P,even]] at count
        cases p with
        | zero => omega
        | succ k =>
          have budget : P t x≤k := by omega
          by_cases uniform : b%6=0
          · have part : b=6*(b/6) := by omega
            have multiple := congrArg (·*q) part
            have modprod : b*q=6*((b/6)*q) := by grind only
            have residue : y%6=4 := by omega
            simp only [if_pos uniform,if_pos residue] at oddBranch
            have A : 3*((y-1)/3)=y-1 := by omega
            have B : 3*(b/3)=b := by omega
            have scale := congrArg (·*q) B
            have before : F t x=(y-1)/3+(b/3)*q := by change w=_; grind only
            exact ih k n v _ _ oddBranch q qp t (by omega) budget before
          · simp only [if_neg uniform,List.all_eq_true] at oddBranch
            let r := (q%6).toNat
            let u := q/6
            have ri : (r:Int)=q%6 := by dsimp [r]; omega
            have L : r<6 := by omega
            have dec : q=6*u+r := by dsimp [u]; omega
            have times := congrArg (b*·) dec
            have lift : y+b*q=(y+b*r)+6*(b*u) := by grind only
            have residue : (y+b*r)%6=4 := by omega
            have row := oddBranch r (List.mem_range.mpr L)
            rw [if_pos residue] at row
            have A : 3*((y+b*r-1)/3)=y+b*r-1 := by omega
            have before : F t x=(y+b*r-1)/3+2*b*u := by change w=_; grind only
            have lower := ih k (n+v*r) (6*v) _ _ row u (by dsimp [u]; omega)
              t (by omega) budget before
            have expand := congrArg (v*·) dec
            grind only

private theorem short_if_six (x y : Int) (xp : 0<x) (grow : x<y)
    (t : Nat) (hit : F t x=y) (few : P t x≤6) : t≤17 := by
  have bound := upper_slope t x xp
  rw [hit] at bound
  have upper : (4:Int)^(P t x)≤4^6 := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<4) few)
  have ex : E t x<12 := by
    apply Classical.byContradiction
    intro neg
    have low : (2:Int)^12≤2^(E t x) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (show 12≤E t x by omega))
    have bottom := Int.mul_le_mul_of_nonneg_right low (show 0≤y by omega)
    have top := Int.mul_le_mul_of_nonneg_right upper (Int.le_of_lt xp)
    change 4096*y≤_ at bottom
    change _≤4096*x at top
    omega
  have := halving_count t x; omega

/-- All smaller sources that reach the first image of any odd multiple of
    three take at least sixteen steps and at least seven odd operations. -/
theorem first_image_minima (q x : Int) (qp : 0≤q) (xp : 0<x) (lt : x<3+6*q)
    (t : Nat) (hit : F t x=10+18*q) : 16≤t ∧ 7≤P t x := by
  have clocks : guard 15 15 3 6 10 18=true := by decide +kernel
  have odds : guard 17 6 3 6 10 18=true := by decide +kernel
  constructor
  · apply Classical.byContradiction; intro early
    have counts := halving_count t x
    have := guard_sound 15 15 3 6 10 18 clocks q x qp t (by omega) (by omega) hit
    omega
  · apply Classical.byContradiction; intro few
    have small : P t x≤6 := by omega
    have time := short_if_six x _ xp (by omega) t hit small
    have := guard_sound 17 6 3 6 10 18 odds q x qp t time small hit
    omega

/-- Both minima are attained simultaneously for every lift. -/
theorem optimal_row (l : Int) (lp : 0≤l) :
    let n := 273+1458*l
    let x := 191+1024*l
    0<x ∧ x<n ∧ F 16 x=F 1 n ∧ P 16 x=7 ∧
      (∀ y : Int, 0<y → y<n → ∀ t, F t y≠n) ∧
      (∀ y : Int, 0<y → y<n → ∀ t, F t y=F 1 n → 16≤t ∧ 7≤P t y) := by
  dsimp only
  have image : F 1 (273+1458*l)=820+4374*l := by simp [F,step]; split <;> omega
  have Ebase : E 16 191=9 := by decide
  have Pbase : P 16 191=7 := by decide
  have Fbase : F 16 191=820 := by decide
  have tr := shift 16 191 l
  rw [Ebase,Pbase,Fbase] at tr
  change F 16 (191+1024*l)=820+4374*l ∧ P 16 (191+1024*l)=7 at tr
  refine ⟨by omega,by omega,by rw [image]; exact tr.1,tr.2,?_,?_⟩
  · intro y yp yl t eq
    have bad := before_multiple y (273+1458*l) yp t (by omega) eq; omega
  · intro y yp yl t eq
    rw [image] at eq
    have witness := first_image_minima (45+243*l) y (by omega) yp (by omega) t (by omega)
    exact witness

set_option exponentiation.threshold 512 in
/-- First unrestricted meeting at one, first two-odd-table witness at 720,
    first strict direct drop at 729, all on the same progression. -/
theorem three_first_times (k : Int) (kp : 0≤k) :
    let n := 2788008987+(2:Int)^447*(216+729*k)
    (∃ x : Int, 0<x ∧ x<n ∧ F 16 x=F 1 n ∧ P 16 x=7) ∧
    (∀ y : Int, 0<y → y<n → ∀ t, F t y≠n) ∧
    CountCrossing.smaller n (F 720 n) ∧
    (∀ i<720, ¬CountCrossing.smaller n (F i n)) ∧
    F 729 n<n ∧ ∀ i<729, n≤F i n := by
  let n := 2788008987+(2:Int)^447*(216+729*k)
  let c : Int := (2788008987+2^447*216-273)/1458
  let l := c+(2:Int)^446*k
  have b : (2788008987:Int)+2^447*216=273+1458*c := by decide +kernel
  have sc : (2:Int)^447*729=1458*(2:Int)^446 := by decide +kernel
  have rl : n=273+1458*l := by
    dsimp only [n,l]; rw [Int.mul_add,←Int.mul_assoc,sc]; grind only
  have lp : 0≤l := Int.add_nonneg (by decide +kernel : 0≤c)
    (Int.mul_nonneg (Int.pow_nonneg (by decide)) kp)
  have nn : 0<n := by rw [rl]; omega
  have join := optimal_row l lp
  dsimp only at join
  rw [←rl] at join
  have direct := InputClock.progression_first_729 (216+729*k) (by omega)
  change F 729 n<n ∧ ∀ i<729, n≤F i n at direct
  have seven := CountCrossing.progression_720 (768+2592*k) (by omega)
  dsimp only at seven
  have w : n=2788008987+18*(2:Int)^441*(768+2592*k) := by
    have sc2 : (2:Int)^447=64*(2:Int)^441 := by decide +kernel
    dsimp only [n]; rw [sc2]; grind only
  rw [←w] at seven
  refine ⟨⟨_,join.1,join.2.1,join.2.2.1,join.2.2.2.1⟩,join.2.2.2.2.1,seven.2,?_,direct⟩
  intro i hi witness
  have count := CountCrossing.witness_implies_count n nn i witness
  apply seven.1.2 i hi
  unfold CountCrossing.crossing
  exact_mod_cast count

/-- A divisibility certificate with an a priori finite search range. -/
def singleRise (n : Nat) : Prop :=
  ∃ j p : Nat, j<p ∧ p≤n.log2 ∧ 0<p ∧
    3*(2:Int)^j*2^p≤3^p ∧ (3:Int)^p ∣ 2^j*(3*(n:Int)+1)+1

def remaining (n : Nat) : Prop :=
  (∀ i≤n.log2, (n:Int)≤F i n) ∧ ¬singleRise n

/-- It suffices to prove convergence on the inputs left by the two finite tests. -/
theorem sufficient_remaining :
    (∀ n : Nat, 1<n → remaining n → ∃ t, F t (n:Int)=1) ↔
      (∀ n : Nat, 0<n → ∃ t, F t (n:Int)=1) := by
  constructor
  · intro onRest
    apply InputClock.universal_meeting_clock_iff.mp
    have meet (n : Nat) (large : 1<n) : ∃ i m : Nat, 0<m ∧ m<n ∧ ∃ j, F i n=F j m := by
      by_cases drop : ∃ i≤n.log2, F i n<(n:Int)
      · obtain ⟨i,_,lt⟩ := drop
        have pos (t : Nat) (x : Int) (xp : 0<x) : 0<F t x := by
          induction t generalizing x with
          | zero => exact xp
          | succ t ih => exact ih _ (pos_step _ xp)
        have py := pos i n (by omega)
        refine ⟨i,(F i n).toNat,by omega,by omega,0,?_⟩
        change _=((F i n).toNat:Int); omega
      have stay (i : Nat) (hi : i≤n.log2) : (n:Int)≤F i n := by
        apply Int.le_of_not_gt; intro lt; exact drop ⟨i,hi,lt⟩
      by_cases row : singleRise n
      · obtain ⟨j,p,_,_,pp,margin,m,eq⟩ := row
        obtain ⟨pos,lt,hit⟩ := fast_source n m j p (by omega) pp margin eq
        let x := (2:Int)^p*m-1
        have matchX : (x.toNat:Int)=x := by change 0<(2:Int)^p*m-1 at pos; dsimp [x]; omega
        have one : 1≤n.log2 := (Nat.le_log2 (by omega : n≠0)).mpr (by omega)
        have high := stay 1 one
        have odd : (n:Int)%2≠0 := by
          intro even
          have st : F 1 n=(n:Int)/2 := by simp [F,step,even]
          rw [st] at high; omega
        refine ⟨1,x.toNat,by dsimp [x]; omega,by dsimp [x]; omega,2*p+j,?_⟩
        rw [matchX]; change F 1 n=F (2*p+j) ((2:Int)^p*m-1)
        rw [hit]; simp [F,step,odd]
      · obtain ⟨t,hit⟩ := onRest n large ⟨stay,row⟩
        exact ⟨t,1,by decide,large,0,hit⟩
    classical
    let d (n : Nat) := if h : 1<n then Classical.choose (meet n h) else 0
    refine ⟨d,?_⟩
    intro n large
    obtain ⟨m,mp,mn,j,h⟩ := Classical.choose_spec (meet n large)
    refine ⟨m,mp,mn,d n,j,Nat.le_refl _,?_⟩
    simpa [d,large] using h
  · intro all n large _; exact all n (by omega)

#print axioms sufficient_remaining
#print axioms first_image_minima
#print axioms optimal_row
#print axioms three_first_times
end CollatzGuardedSwitch.FirstImage
