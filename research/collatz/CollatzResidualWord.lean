import Std

/-! Synchronized shortcut-Collatz comparisons at shortened odd-run summits.
    A word is chronological; false is even and true is odd. -/
namespace CollatzResidualWord

set_option maxRecDepth 8192

abbrev Word := List Bool

def T (z : Int) : Int := if z % 2 = 0 then z / 2 else (3*z+1)/2

def goes : Word → Int → Int → Prop
  | [], z, y => z = y
  | b::w, z, y => (z % 2 = (if b then 1 else 0)) ∧ goes w (T z) y

def A : Word → Int
  | [] => 1
  | b::w => (if b then 3 else 1) * A w

def D : Word → Int
  | [] => 0
  | b::w => (if b then A w else 0) + 2 * D w

def B : Word → Int
  | [] => 1
  | _::w => 2 * B w

def C (w : Word) : Int := D w - A w

theorem slope_odd (w : Word) : A w % 2 = 1 := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp [A] <;> omega

theorem endpoint (w : Word) (z y : Int) :
    goes w z y ↔ A w*z + D w = B w*y := by
  induction w generalizing z with
  | nil => simp [goes, A, B, D]
  | cons b w ih =>
    have odd := slope_odd w
    have split : A w = 2 * (A w / 2) + 1 := by omega
    cases b
    · simp [goes, A, B, D, ih]
      constructor
      · rintro ⟨hz, h⟩
        simp [T, hz] at h
        have zsplit : z = 2*(z/2) := by omega
        grind
      · intro h
        have hpar : z % 2 = 0 := by
          have aux : z = 2 * (B w*y - D w - (A w/2)*z) := by grind
          omega
        refine ⟨hpar, ?_⟩
        simp [T,hpar]
        have zsplit : z = 2*(z/2) := by omega
        grind
    · simp [goes, A, B, D, ih]
      constructor
      · rintro ⟨hz, h⟩
        have hn : z % 2 ≠ 0 := by omega
        simp [T,hn] at h
        have zsplit : 3*z+1 = 2*((3*z+1)/2) := by omega
        grind
      · intro h
        have hpar : z % 2 = 1 := by
          have aux : 3*z+1 = 2*(B w*y - D w - (A w/2)*(3*z+1)) := by grind
          omega
        refine ⟨hpar, ?_⟩
        have hn : z % 2 ≠ 0 := by omega
        simp [T,hn]
        have zsplit : 3*z+1 = 2*((3*z+1)/2) := by omega
        grind

theorem B_length (w : Word) : B w = (2:Int)^w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [B, ih, Int.pow_succ, Int.mul_comm]

theorem same_intercept_meeting (u v : Word) (m z y : Int)
    (len : u.length = v.length) (slope : A v = m * A u)
    (bias : C u = C v) (path : goes u (m*z-1) y) :
    goes v (z-1) y := by
  have den : B u = B v := by rw [B_length,B_length,len]
  rw [endpoint] at path ⊢
  unfold C at bias
  grind

theorem slope_power (w : Word) : A w = (3:Int)^(w.count true) := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [A, ih, Int.pow_succ, Int.mul_comm]

theorem smaller_exponent (a b : Nat) (hab : a < b) :
    3 * (3:Int)^a ≤ (3:Int)^b := by
  have hb : b = (a+1) + (b-(a+1)) := by omega
  have hp : 1 ≤ (3:Int)^(b-(a+1)) := Int.pow_pos (by decide)
  have hc : 0 ≤ (3:Int)^(a+1) := Int.pow_nonneg (by decide)
  have hmul := Int.mul_le_mul_of_nonneg_left hp hc
  rw [← Int.pow_add] at hmul
  rw [← hb, Int.pow_succ] at hmul
  grind

theorem standard_bounds (w : Word) :
    1 ≤ A w ∧ A w ≤ (3:Int)^w.length ∧
    0 ≤ D w ∧ D w ≤ (3:Int)^w.length - (2:Int)^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp [A,D,Int.pow_succ] <;> omega

theorem phase_intercept (b : Bool) (w : Word) :
    C (false::b::w) = 4*D w - A w := by
  cases b <;> simp [C,D,A] <;> grind

theorem phase_bounds (b : Bool) (w : Word) :
    -(3:Int)^w.length ≤ C (false::b::w) ∧ C (false::b::w) < 4*(3:Int)^w.length := by
  rw [phase_intercept]
  have h := standard_bounds w
  have h₂ : 0 < (2:Int)^w.length := Int.pow_pos (by decide)
  omega

/-- For real input summits, large enough input eliminates accidental affine
    coincidences for every deletion count simultaneously. -/
theorem actual_iff (u v : Word) (b : Bool) (s : Nat) (z y : Int)
    (len : u.length = v.length) (pos : 0 < z)
    (large : 5 * (3:Int)^u.length ≤ 2*((3:Int)^s*z))
    (target : goes (false::true::u) ((3:Int)^s*z-1) y) :
    goes (false::b::v) (z-1) y ↔
      A (false::b::v) = (3:Int)^s * A (false::true::u) ∧
      C (false::b::v) = C (false::true::u) := by
  have lens : (false::true::u).length = (false::b::v).length := by simp [len]
  constructor
  · intro source
    rw [endpoint] at target source
    have den : B (false::true::u) = B (false::b::v) := by rw [B_length,B_length,lens]
    let M := (3:Int)^s * A (false::true::u)
    let N := A (false::b::v)
    have identity : M*z + C (false::true::u) = N*z + C (false::b::v) := by
      unfold M N C
      grind
    have h₁ := phase_bounds true u
    have h₂ := phase_bounds b v
    rw [← len] at h₂
    have hU : 0 ≤ (3:Int)^s*z := Int.mul_nonneg (Int.pow_nonneg (by decide)) (by omega)
    have amin : 3 ≤ A (false::true::u) := by
      have hh := standard_bounds u
      simp [A]; omega
    have scale := Int.mul_le_mul_of_nonneg_right amin hU
    have up : 3*((3:Int)^s*z) ≤ M*z := by unfold M; grind
    let i := s+(false::true::u).count true
    let j := (false::b::v).count true
    have mi : M = (3:Int)^i := by simp [M,i,slope_power,Int.pow_add]
    have nj : N = (3:Int)^j := slope_power _
    have eq : i = j := by
      by_cases lt : i < j
      · have gap := smaller_exponent i j lt
        rw [← mi, ← nj] at gap
        have sc := Int.mul_le_mul_of_nonneg_right gap (Int.le_of_lt pos)
        have gc : 3*(M*z) ≤ N*z := by grind
        omega
      · by_cases gt : j < i
        · have gap := smaller_exponent j i gt
          rw [← mi, ← nj] at gap
          have sc := Int.mul_le_mul_of_nonneg_right gap (Int.le_of_lt pos)
          have gc : 3*(N*z) ≤ M*z := by grind
          omega
        · omega
    have nm : N = M := by rw [mi,nj,eq]
    rw [nm] at identity
    exact ⟨nm, by omega⟩
  · rintro ⟨sl, c⟩
    exact same_intercept_meeting _ _ _ _ _ lens sl c.symm target

def orbit : Nat → Int → Int
  | 0, z => z
  | k+1, z => T (orbit k z)

theorem orbit_add (k t : Nat) (z : Int) :
    orbit (k+t) z = orbit t (orbit k z) := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [orbit, Nat.add_succ] using congrArg T ih

theorem distinct_cycle_phases (j : Nat) : orbit j 1 ≠ orbit j 2 := by
  have pair : (orbit j 1 = 1 ∧ orbit j 2 = 2) ∨ (orbit j 1 = 2 ∧ orbit j 2 = 1) := by
    induction j with
    | zero => exact Or.inl ⟨rfl,rfl⟩
    | succ k ih =>
      rcases ih with ⟨a,b⟩ | ⟨a,b⟩
      · exact Or.inr ⟨by rw [orbit,a]; decide, by rw [orbit,b]; decide⟩
      · exact Or.inl ⟨by rw [orbit,a]; decide, by rw [orbit,b]; decide⟩
  omega

/-- An orbit reaching one phase and a second reaching the other at the same
    time could not have met before then and cannot meet afterwards. -/
theorem incompatible (a b : Int) (k : Nat) (ha : orbit k a = 1)
    (hb : orbit k b = 2) (j : Nat) : orbit j a ≠ orbit j b := by
  intro eq
  by_cases h : j ≤ k
  · have hk : j+(k-j) = k := by omega
    have e := congrArg (orbit (k-j)) eq
    rw [← orbit_add, ← orbit_add, hk, ha, hb] at e
    contradiction
  · have hj : k+(j-k) = j := by omega
    rw [← hj, orbit_add, orbit_add, ha, hb] at eq
    exact distinct_cycle_phases _ eq

theorem obstruction_763 (j : Nat) :
    orbit j 3266 ≠ orbit j 1088 ∧ orbit j 3266 ≠ orbit j 362 := by
  exact ⟨incompatible _ _ 88 (by decide) (by decide) j,
         incompatible _ _ 88 (by decide) (by decide) j⟩

theorem obstruction_including_zero_run_763 (j : Nat) :
    orbit j 3266 ≠ orbit j 1088 ∧ orbit j 3266 ≠ orbit j 362 ∧ orbit j 3266 ≠ orbit j 120 :=
  ⟨(obstruction_763 j).1,(obstruction_763 j).2,incompatible _ _ 88 (by decide) (by decide) j⟩

theorem example_3322107 :
    orbit 32 3322107 = 8090966 ∧ orbit 25 2102271 = 8090966 ∧
    orbit 24 1051135 = 8090966 ∧ orbit 40 3322107 = 2560033 ∧
    (List.range 40).all (fun i => decide (3322107 ≤ orbit i 3322107)) = true := by decide

/-- Read the actual chronological word and endpoint together. -/
def word (k : Nat) (z : Int) : Word :=
  match k with
  | 0 => []
  | k+1 => (z%2 != 0)::word k (T z)

theorem word_length (k : Nat) (z : Int) : (word k z).length = k := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => simp [word,ih]

theorem follows (k : Nat) (z : Int) : goes (word k z) z (orbit k z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have h := ih (T z)
    have clock : orbit (k+1) z = orbit k (T z) := by
      have hh := orbit_add 1 k z
      change orbit (k+1) z = orbit k (orbit 1 z)
      simpa only [Nat.add_comm] using hh
    simp only [clock,word,goes]
    exact ⟨by split <;> simp_all <;> omega,h⟩

theorem goes_orbit (w : Word) (z y : Int) (h : goes w z y) :
    orbit w.length z = y := by
  induction w generalizing z with
  | nil => exact h
  | cons b w ih =>
    have hh := ih (T z) h.2
    have ha := orbit_add 1 w.length z
    simpa [Nat.add_comm] using ha.trans hh

theorem shift (k : Nat) (z t : Int) :
    orbit k (z+(2:Int)^k*t) = orbit k z + A (word k z)*t := by
  let w := word k z
  have lengthW : w.length = k := word_length k z
  have h : goes w z (orbit k z) := follows k z
  have d : B w = (2:Int)^k := by rw [B_length,lengthW]
  rw [endpoint] at h
  have eql : goes w (z+(2:Int)^k*t) (orbit k z + A w*t) := by
    rw [endpoint]
    grind
  simpa only [lengthW] using goes_orbit _ _ _ eql

theorem alternative_763 (k : Int) (hk : 0 ≤ k) :
    0 < 517+354294*k ∧ 517+354294*k < 763+524288*k ∧
    orbit 19 (763+524288*k) = 776+531441*k ∧
    T (517+354294*k) = 776+531441*k := by
  have hv : orbit 19 763 = 776 := by decide
  have ha : A (word 19 763) = 531441 := by decide
  have hs := shift 19 763 k
  rw [hv,ha] at hs
  have hp : (2:Int)^19 = 524288 := by decide
  rw [hp] at hs
  refine ⟨by omega,by omega,hs,?_⟩
  simp [T]; omega

theorem stays_above_763 (k : Int) (hk : 0 ≤ k) (i : Nat) (hi : i ≤ 19) :
    763+524288*k ≤ orbit i (763+524288*k) := by
  have table : ∀ j : Fin 20, 763 ≤ orbit j.val 763 ∧
      524288 ≤ A (word j.val 763)*(2:Int)^(19-j.val) := by decide
  obtain ⟨floorVal,floorSlope⟩ := table ⟨i,by omega⟩
  have ha : i+(19-i) = 19 := by omega
  have power := Int.pow_add (2:Int) i (19-i)
  rw [ha] at power
  have h19 : (2:Int)^19 = 524288 := by decide
  rw [h19] at power
  have shifted := shift i 763 ((2:Int)^(19-i)*k)
  have size := Int.mul_le_mul_of_nonneg_right floorSlope hk
  simp only [← Int.mul_assoc, ← power] at shifted
  change 763 ≤ orbit i 763 at floorVal
  change 524288 * k ≤ (A (word i 763) * (2:Int)^(19-i))*k at size
  omega

theorem odd_rise (r : Nat) (w : Int) :
    orbit r ((2:Int)^r*w-1) = (3:Int)^r*w-1 := by
  induction r generalizing w with
  | zero => simp [orbit]
  | succ r ih =>
    have step : T ((2:Int)^(r+1)*w-1) = (2:Int)^r*(3*w)-1 := by
      rw [Int.pow_succ]
      simp only [T]
      have he : ((2:Int)^r*2*w-1)%2 ≠ 0 := by
        have h : (2:Int)^r*2*w = 2*((2:Int)^r*w) := by grind
        omega
      rw [if_neg he]
      have h : 3*((2:Int)^r*2*w-1)+1 = 2*((2:Int)^r*(3*w)-1) := by grind
      rw [h,Int.mul_ediv_cancel_left _ (by decide)]
    rw [Nat.add_comm r 1,orbit_add]
    change orbit r (T ((2:Int)^(1+r)*w-1)) = (3:Int)^(1+r)*w-1
    rw [Nat.add_comm 1 r,step,ih,Int.pow_succ]
    grind

theorem adjacent_parents (v : Int) :
    T (2*v-2) = v-1 ∧ T (2*v-1) = 3*v-1 := by
  simp [T]; omega

/-- Each shortcut can lower a nonnegative input by at most a factor two,
    with an additive one to account for integer rounding. In fact 2*T(z)≥z. -/
theorem step_floor (z : Int) (hz : 0 ≤ z) : z ≤ 2*T z := by
  unfold T; split <;> omega

theorem orbit_floor (h : Nat) (z : Int) (hz : 0 ≤ z) :
    0 ≤ orbit h z ∧ z ≤ (2:Int)^h*orbit h z := by
  induction h with
  | zero => simpa [orbit] using hz
  | succ h ih =>
    have lo := step_floor _ ih.1
    have mul := Int.mul_le_mul_of_nonneg_left lo (Int.pow_nonneg (m:=h) (by decide : (0:Int) ≤ 2))
    simp only [orbit,Int.pow_succ]
    exact ⟨by omega,by grind⟩

#print axioms odd_rise
#print axioms adjacent_parents
#print axioms orbit_floor
#print axioms endpoint
#print axioms same_intercept_meeting
#print axioms actual_iff
#print axioms obstruction_including_zero_run_763
#print axioms alternative_763
#print axioms stays_above_763
#print axioms example_3322107
end CollatzResidualWord
