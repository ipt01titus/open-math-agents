import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorization.Basic

/-!
A finite-clock obstruction for the fixed exponent offset in the eleven-cycle
test from Left to Solve notes 1313510 and 1314231 (4 December 2026).
For each clock bound H there are two infinite progressions of exponents k
on which the positive start 3^k and *every* partner 3^(k-1)-c in that test
have disjoint orbit segments through H. The two clocks may differ.
A second result rules out the direct affine meeting test of note 1316060
at every pair of clocks on any arithmetic progression through a convergent
one-odd input. The constructions concern proposed tests for convergence.
The continuation proves two positive residue-class transfers to the previous
one-odd starter, and a quantitative obstruction to reaching *any* earlier
terminal within a uniform clock bound. The Replay namespace provides exact
natural-number arithmetic for the accompanying large positive examples.
These results use no assumed convergence theorem.
-/

namespace CollatzClockObstruction

/-- The shortcut map, extended to signed integers as an arithmetic aid. -/
def step (z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else (3*z+1) / 2

def orbit : ℕ → ℤ → ℤ
  | 0, z => z
  | n+1, z => orbit n (step z)

theorem step_mod {x y m : ℤ} (h : x ≡ y [ZMOD 2*m]) :
    step x ≡ step y [ZMOD m] := by
  obtain ⟨a, rfl⟩ := Int.modEq_iff_add_fac.mp h
  have shift : 2*m*a = 2*(m*a) := by ring
  rw [shift]
  have par : (x + 2*(m*a)) % 2 = x % 2 := by omega
  unfold step
  rw [par]
  split
  · apply Int.modEq_iff_add_fac.mpr
    exact ⟨a, by omega⟩
  · apply Int.modEq_iff_add_fac.mpr
    refine ⟨3*a, ?_⟩
    have e : 3*(x+2*(m*a))+1 = (3*x+1)+2*(3*(m*a)) := by ring
    rw [e, show m*(3*a) = 3*(m*a) by ring]
    omega

theorem orbit_mod (t : ℕ) {x y m : ℤ} (h : x ≡ y [ZMOD 2^t*m]) :
    orbit t x ≡ orbit t y [ZMOD m] := by
  induction t generalizing x y with
  | zero => simpa [orbit] using h
  | succ t ih =>
    apply ih
    apply step_mod
    convert h using 1
    ring

/-- One initial factor of eight, then one further factor of two per squaring. -/
theorem power_period (n : ℕ) : (3:ℤ)^(2^(n+1)) ≡ 1 [ZMOD 2^(n+3)] := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a, ha⟩ := Int.modEq_iff_add_fac.mp ih.symm
    rw [show 2^(n+1+1) = 2^(n+1)*2 by omega, pow_mul, ha]
    apply Int.modEq_iff_add_fac.mpr
    refine ⟨-(a + 2^(n+2)*a^2), ?_⟩
    ring

/-- Any bounded clock may consume some of the binary precision available at H. -/
theorem through_bound (H t p : ℕ) (ht : t ≤ H) {x y : ℤ}
    (h : x ≡ y [ZMOD 2^(H+p)]) : orbit t x ≡ orbit t y [ZMOD 2^p] := by
  apply orbit_mod
  apply Int.ModEq.of_dvd _ h
  refine ⟨2^(H-t), ?_⟩
  calc
    (2:ℤ)^(H+p) = 2^(t+(H-t)+p) := by rw [Nat.add_sub_of_le ht]
    _ = 2^t*2^p*2^(H-t) := by rw [pow_add, pow_add]; ring

/-- Magnitudes of the signed cycle in orbit order, starting at -34. -/
def phases : List ℤ := [34, 17, 25, 37, 55, 82, 41, 61, 91, 136, 68]

/-- Finite orbit closures for the two reference powers and their partners. -/
private def powers : List ℤ :=
  [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14,
   17, 20, 26]

private def partners : List ℤ :=
  [-820, -730, -568, -547, -487, -460, -410, -406, -379, -365, -334, -325,
   -307, -304, -298, -284, -280, -271, -253, -250, -244, -230, -226, -223,
   -217, -205, -203, -202, -199, -187, -181, -172, -169, -167, -163, -152,
   -151, -149, -145, -142, -140, -136, -135, -133, -125, -122, -121, -118,
   -115, -113, -109, -106, -101, -100, -97, -91, -90, -88, -86, -82,
   -81, -79, -76, -73, -71, -70, -68, -67, -65, -64, -61, -60,
   -59, -58, -55, -54, -53, -52, -50, -49, -46, -45, -44, -43,
   -41, -40, -38, -37, -36, -35, -34, -33, -32, -31, -30, -29,
   -28, -27, -26, -25, -24, -23, -22, -20, -19, -18, -17, -16,
   -15, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4,
   -3, -2, -1]

private theorem stays (L : List ℤ) (closed : ∀ z ∈ L, step z ∈ L)
    (n : ℕ) {z : ℤ} (hz : z ∈ L) : orbit n z ∈ L := by
  induction n generalizing z with
  | zero => exact hz
  | succ n ih => exact ih (closed _ hz)

set_option maxRecDepth 8192 in
private theorem separate :
    ∀ x ∈ powers, ∀ y ∈ partners, ¬ x ≡ y [ZMOD 512] := by decide

private theorem close_powers : ∀ x ∈ powers, step x ∈ powers := by decide
set_option maxRecDepth 8192 in
private theorem close_partners : ∀ x ∈ partners, step x ∈ partners := by decide

/-- For seed s=1 or 2 put k=s+2^(H+7)*u. Both positive starting values
(for u>0) avoid each other at all independent clocks i,j ≤ H, for all phases.
Writing s=b+1 avoids a truncated subtraction in the partner exponent. -/
theorem no_bounded_meeting (H u b i j : ℕ) (hb : b = 0 ∨ b = 1)
    (hi : i ≤ H) (hj : j ≤ H) (c : ℤ) (hc : c ∈ phases) :
    orbit i ((3:ℤ)^(b+1+2^(H+7)*u)) ≠
      orbit j ((3:ℤ)^(b+2^(H+7)*u)-c) := by
  have hp : (3:ℤ)^(2^(H+7)*u) ≡ 1 [ZMOD 2^(H+9)] := by
    simpa [pow_mul] using (power_period (H+6)).pow u
  have hleft := through_bound H i 9 hi ((hp.mul_left ((3:ℤ)^(b+1))))
  have hright := through_bound H j 9 hj ((hp.mul_left ((3:ℤ)^b)).sub_right c)
  simp only [mul_one, ← pow_add] at hleft hright
  have hx : (3:ℤ)^(b+1) ∈ powers := by rcases hb with rfl | rfl <;> decide
  have hy : (3:ℤ)^b-c ∈ partners := by
    rcases hb with rfl | rfl
    · exact (by decide : ∀ v ∈ phases, (3:ℤ)^0-v ∈ partners) c hc
    · exact (by decide : ∀ v ∈ phases, (3:ℤ)^1-v ∈ partners) c hc
  intro meet
  rw [← meet] at hright
  exact separate _ (stays powers close_powers i hx)
    _ (stays partners close_partners j hy) (hleft.symm.trans hright)

/-! ## The direct test comparing z to 6z+1 (note 1316060) -/

/-- The reference point -1 is fixed and -5 runs around a disjoint 3-cycle.
Three spare bits distinguish every pair of reference points. -/
theorem direct_separation (H i j : ℕ) (hi : i ≤ H) (hj : j ≤ H) (v : ℤ) :
    let z := 2^(H+3)*v-1
    orbit i z ≠ orbit j (6*z+1) := by
  let z : ℤ := 2^(H+3)*v-1
  change orbit i z ≠ orbit j (6*z+1)
  have hz : (-1:ℤ) ≡ z [ZMOD 2^(H+3)] :=
    Int.modEq_iff_add_fac.mpr ⟨v, by dsimp [z]; ring⟩
  have hp := through_bound H i 3 hi hz
  have hq := through_bound H j 3 hj ((hz.mul_left 6).add_right 1)
  have hfix := stays [-1] (by decide) i (z := -1) (by decide)
  have hcycle := stays [-5,-7,-10] (by decide) j (z := 6*(-1)+1) (by decide)
  intro h
  rw [h] at hp
  have apart : ∀ a ∈ ([-1] : List ℤ), ∀ b ∈ ([-5,-7,-10] : List ℤ),
      ¬ a ≡ b [ZMOD 8] := by decide
  exact apart _ hfix _ hcycle (hp.trans hq.symm)

private theorem orbit_add (a b : ℕ) (z : ℤ) :
    orbit (a+b) z = orbit b (orbit a z) := by
  induction a generalizing z with
  | zero => simp [orbit]
  | succ a ih => simpa [Nat.succ_add, orbit] using ih (step z)

private theorem odd_run (m : ℕ) (w : ℤ) :
    orbit m (2^m*w-1) = 3^m*w-1 := by
  induction m generalizing w with
  | zero => simp [orbit]
  | succ m ih =>
    rw [orbit, show (2:ℤ)^(m+1)*w-1 = 2*(2^m*w)-1 by ring]
    have hstep : step (2*(2^m*w)-1) = 2^m*(3*w)-1 := by
      unfold step
      split
      · omega
      · rw [show 3*(2*(2^m*w)-1)+1 = 2*(3*(2^m*w)-1) by ring]
        rw [show (2:ℤ)^m*(3*w) = 3*(2^m*w) by ring]
        omega
    rw [hstep, ih]; ring

private theorem halving_run (a : ℕ) (w : ℤ) : orbit a (2^a*w) = w := by
  induction a with
  | zero => simp [orbit]
  | succ a ih =>
    rw [orbit, show (2:ℤ)^(a+1)*w = 2*(2^a*w) by ring]
    simpa [step] using ih

private theorem ternary_period (m : ℕ) :
    (2:ℤ)^(3^m) ≡ -1 [ZMOD 3^(m+1)] := by
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨v, hv⟩ := Int.modEq_iff_add_fac.mp ih.symm
    rw [pow_succ 3 m, pow_mul, hv]
    apply Int.modEq_iff_add_fac.mpr
    refine ⟨-(v - 3^(m+1)*v^2 + 3^m*3^(m+1)*v^3), ?_⟩
    ring

/-- For *every* clock bound the failure of the direct meeting test occurs
even when the lower input is positive, 5 mod 6, and explicitly reaches 1. -/
theorem convergent_input_without_bounded_meeting (H : ℕ) :
    ∃ z : ℤ, 0 < z ∧ z % 6 = 5 ∧ (∃ n, orbit n z = 1) ∧
      ∀ i j : ℕ, i ≤ H → j ≤ H → orbit i z ≠ orbit j (6*z+1) := by
  let m := H+3
  let a := 3^m
  obtain ⟨v, hv⟩ := Int.modEq_iff_add_fac.mp (ternary_period m).symm
  change (2:ℤ)^a = -1+3^(m+1)*v at hv
  have ha : 0 < (2:ℤ)^a := by positivity
  have hthree : 0 < (3:ℤ)^(m+1) := by positivity
  have hvpos : 0 < v := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hthree.le h
    omega
  have hzform : (2:ℤ)^m*(3*v)-1 = 6*(2^(H+2)*v)-1 := by dsimp [m]; ring
  refine ⟨2^m*(3*v)-1, ?_, ?_, ⟨m+a, ?_⟩, ?_⟩
  · have : 0 < (2:ℤ)^(H+2)*v := by positivity
    omega
  · rw [hzform]; omega
  · rw [orbit_add, odd_run, show (3:ℤ)^m*(3*v)-1 = 2^a by rw [hv]; ring]
    simpa using halving_run a 1
  · intro i j hi hj
    exact direct_separation H i j hi hj (3*v)

/-! ## A convergent family excluded at every affine cylinder clock

Suppose fixed clocks agree throughout a progression through z for the pair
(z, 6z+1). Extend both clocks until the z-orbit is at 1. If 3z+1 = 2^a,
the extended lower clock can be chosen to be A = a+2r, with r+1 odd inputs.
The two affine slopes must agree. Their powers of two and three force
the upper clock to be A+1 and its number of odd inputs to be r.

On a positive orbit of length B with q odd inputs, the final value is
at most the starting value times 4^q / 2^B. Since the common value is 1,
the upper start 6z+1 must be at least 2^(A+1)/4^r = 2^(a+1).
But 6z+1 = 2^(a+1)-1. This one-unit contradiction works for arbitrary
clocks and arbitrary positive spacings of the progression.
-/

def odds : ℕ → ℤ → ℕ
  | 0, _ => 0
  | t+1, x => odds t (step x) + (if x % 2 = 0 then 0 else 1)

private theorem odds_add (t s : ℕ) (x : ℤ) :
    odds (t+s) x = odds t x + odds s (orbit t x) := by
  induction t generalizing x with
  | zero => simp [odds, orbit]
  | succ t ih => rw [Nat.succ_add, odds, odds, orbit, ih]; omega

private theorem lift_orbit (t : ℕ) (x d : ℤ) :
    orbit t (x+2^t*d) = orbit t x + 3^(odds t x)*d := by
  induction t generalizing x d with
  | zero => simp [orbit, odds]
  | succ t ih =>
    let e : ℕ := if x % 2 = 0 then 0 else 1
    have hstep : step (x+2^(t+1)*d) = step x + 2^t*(3^e*d) := by
      rw [show (2:ℤ)^(t+1)*d = 2*(2^t*d) by ring]
      have hp : (x+2*(2^t*d)) % 2 = x % 2 := by omega
      unfold step e
      rw [hp]
      split
      · simp; omega
      · simp
        rw [show 3*(x+2*(2^t*d))+1 = 3*x+1+2*(3*(2^t*d)) by ring,
          show (2:ℤ)^t*(3*d) = 3*(2^t*d) by ring]
        omega
    change orbit t (step _) = orbit t (step x) + 3^(odds t (step x)+e)*d
    rw [hstep, ih, pow_add]; ring

/-- Each positive even input halves, and each positive odd input at most doubles. -/
private theorem height_bound (t : ℕ) {x : ℤ} (hx : 0 < x) :
    2^t*orbit t x ≤ 4^(odds t x)*x := by
  induction t generalizing x with
  | zero => simp [orbit, odds]
  | succ t ih =>
    let e : ℕ := if x % 2 = 0 then 0 else 1
    have hstep : 0 < step x ∧ 2*step x ≤ 4^e*x := by
      unfold step e
      split <;> simp <;> omega
    change 2^(t+1)*orbit t (step x) ≤ 4^(odds t (step x)+e)*x
    calc
      _ = 2*(2^t*orbit t (step x)) := by ring
      _ ≤ 2*(4^(odds t (step x))*step x) :=
        mul_le_mul_of_nonneg_left (ih hstep.1) (by decide)
      _ = 4^(odds t (step x))*(2*step x) := by ring
      _ ≤ 4^(odds t (step x))*(4^e*x) :=
        mul_le_mul_of_nonneg_left hstep.2 (by positivity)
      _ = _ := by rw [pow_add]; ring

private theorem odds_halves (a : ℕ) (w : ℤ) : odds a (2^a*w) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show (2:ℤ)^(a+1)*w = 2*(2^a*w) by ring]
    simpa [odds,step] using ih

private theorem one_cycle (r : ℕ) : orbit (2*r) 1 = 1 ∧ odds (2*r) 1 = r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 2*(r+1) = 2+2*r by omega, orbit_add, odds_add]
    change orbit (2*r) 1 = 1 ∧ 1 + odds (2*r) 1 = r+1
    exact ⟨ih.1, by omega⟩

private theorem one_odd_tail (b r : ℕ) {z : ℤ} (hz : z%2 = 1)
    (hpow : 3*z+1 = 2^(b+1)) :
    orbit (b+1+2*r) z = 1 ∧ odds (b+1+2*r) z = r+1 := by
  have hs : step z = 2^b := by
    simp [step, hz, hpow, pow_succ]
  have hbase : orbit (b+1) z = 1 := by
    simpa [orbit, hs] using halving_run b 1
  have qbase : odds (b+1) z = 1 := by
    simpa [odds, hz, hs] using odds_halves b 1
  rw [orbit_add, odds_add, hbase, qbase, (one_cycle r).1, (one_cycle r).2]
  omega

private theorem unique_powers (p q i j : ℕ)
    (h : (3:ℤ)^p * 2^j = 3^q * 2^i) : p = q ∧ j = i := by
  have hh : (3:ℕ)^p * 2^j = 3^q * 2^i := by exact_mod_cast h
  have hf := congrArg Nat.factorization hh
  simp only [Nat.factorization_mul (by positivity : (3:ℕ)^_ ≠ 0)
    (by positivity : (2:ℕ)^_ ≠ 0), Nat.prime_three.factorization_pow,
    Nat.prime_two.factorization_pow] at hf
  constructor
  · simpa using congrArg (fun f : ℕ →₀ ℕ => f 3) hf
  · simpa using congrArg (fun f : ℕ →₀ ℕ => f 2) hf

/-- A common pair of clocks on any arithmetic progression forces both the
one-clock offset and the corresponding difference in the number of odd steps. -/
private theorem clock_counts {z D : ℤ} (hD : 0 < D) (A B : ℕ)
    (h : ∀ n : ℕ, orbit A (z+D*n) = orbit B (6*(z+D*n)+1)) :
    B = A+1 ∧ odds A z = odds B (6*z+1)+1 := by
  have base := h 0
  simp only [Nat.cast_zero, mul_zero, add_zero] at base
  have shifted := h (2^A * 2^B)
  push_cast at shifted
  rw [show z+D*(2^A*2^B) = z+2^A*(2^B*D) by ring,
      show 6*(z+2^A*(2^B*D))+1 = (6*z+1)+2^B*(6*2^A*D) by ring,
      lift_orbit, lift_orbit, base] at shifted
  have slope : 3^(odds A z)*2^B*D = 6*3^(odds B (6*z+1))*2^A*D := by
    linear_combination shifted
  have cancel := mul_right_cancel₀ hD.ne' slope
  have hf := unique_powers (odds A z) (odds B (6*z+1)+1) (A+1) B (by
    calc
      _ = 6*3^(odds B (6*z+1))*2^A := cancel
      _ = _ := by ring)
  exact ⟨hf.2, hf.1⟩

/-- For an odd starter z with 3z+1 a power of two, even an arbitrarily fine
arithmetic progression through z admits no affine certificate for z and 6z+1.
D can in particular be a multiple of 6, preserving the project's eligibility. -/
theorem one_odd_no_cylinder (b i j : ℕ) {z D : ℤ} (hz : 0 < z)
    (hp : z%2 = 1) (hpow : 3*z+1 = 2^(b+1)) (hD : 0 < D) :
    ¬ ∀ n : ℕ, orbit i (z+D*n) = orbit j (6*(z+D*n)+1) := by
  intro meet
  let A := b+1+2*i
  let B := j+(A-i)
  have extend (n : ℕ) : orbit A (z+D*n) = orbit B (6*(z+D*n)+1) := by
    have hk : i+(A-i) = A := by dsimp [A]; omega
    calc
      _ = orbit (A-i) (orbit i (z+D*n)) := by rw [← orbit_add, hk]
      _ = orbit (A-i) (orbit j (6*(z+D*n)+1)) := by rw [meet n]
      _ = _ := (orbit_add j (A-i) _).symm
  obtain ⟨time, count⟩ := clock_counts hD A B extend
  obtain ⟨root, lower⟩ := one_odd_tail b i hp hpow
  change orbit A z = 1 at root
  change odds A z = i+1 at lower
  have q : odds B (6*z+1) = i := by omega
  have same := extend 0
  simp only [Nat.cast_zero, mul_zero, add_zero, root] at same
  have bound := height_bound B (x := 6*z+1) (by omega)
  rw [← same, q, time, mul_one] at bound
  have he : (2:ℤ)^(A+1) = 4^i * (2*(3*z+1)) := by
    dsimp [A]; rw [hpow, pow_succ, pow_add, pow_mul]; ring
  rw [he] at bound
  have contra := (mul_le_mul_iff_right₀ (by positivity : 0 < (4:ℤ)^i)).mp bound
  omega

/-- The starters 5, 341, 21845, ... have 3z+1 = 2^(6r+4). -/
def starter : ℕ → ℤ
  | 0 => 5
  | r+1 => 64*starter r+21

theorem starter_spec (r : ℕ) :
    0 < starter r ∧ starter r % 6 = 5 ∧ 3*starter r+1 = 2^(6*r+4) := by
  induction r with
  | zero => decide
  | succ r ih =>
    obtain ⟨hz, hres, hpow⟩ := ih
    rw [starter]
    refine ⟨by omega, by omega, ?_⟩
    rw [show 6*(r+1)+4 = 6*r+4+6 by omega, pow_add, ← hpow]
    ring

theorem eligible_family (r : ℕ) :
    0 < starter r ∧ starter r % 6 = 5 ∧ orbit (6*r+4) (starter r) = 1 ∧
    ∀ i j : ℕ, ∀ D : ℤ, 0 < D →
      ¬ ∀ n : ℕ, orbit i (starter r+D*n) = orbit j (6*(starter r+D*n)+1) := by
  obtain ⟨hz, hres, hpow⟩ := starter_spec r
  have hp : starter r % 2 = 1 := by omega
  have tail := one_odd_tail (6*r+3) 0 hp hpow
  exact ⟨hz, hres, tail.1, fun i j D hD => one_odd_no_cylinder (6*r+3) i j hz hp hpow hD⟩

/-! ## Transfers between successive one-odd inputs

Put k=6r+5. The upper partner of starter r is 2^k-1, which takes k
odd shortcuts to 3^k-1. Compare that terminal with 3^(k-6)-1.
An 18-step certificate suffices in two full exponent progressions.
-/

def reachesOne (x : ℤ) := ∃ t, orbit t x = 1

private theorem after_reaches (t : ℕ) {x : ℤ} (h : reachesOne (orbit t x)) :
    reachesOne x := by
  obtain ⟨s, hs⟩ := h
  exact ⟨t+s, by rw [orbit_add, hs]⟩

private theorem one_stays_reachable (n : ℕ) : reachesOne (orbit n 1) := by
  refine ⟨n, ?_⟩
  rw [← orbit_add, show n+n=2*n by omega, (one_cycle n).1]

private theorem reaches_after (t : ℕ) {x : ℤ} (h : reachesOne x) :
    reachesOne (orbit t x) := by
  obtain ⟨s, hs⟩ := h
  by_cases hst : t ≤ s
  · exact ⟨s-t, by rw [← orbit_add, Nat.add_sub_of_le hst, hs]⟩
  · have eq : t = s+(t-s) := by omega
    rw [eq, orbit_add, hs]
    exact one_stays_reachable _

theorem upper_endpoint (r : ℕ) :
    orbit (6*r+5) (6*starter r+1) = (3:ℤ)^(6*r+5)-1 := by
  have h := (starter_spec r).2.2
  have he : 6*starter r+1 = (2:ℤ)^(6*r+5)*1-1 := by
    rw [show 6*r+5=6*r+4+1 by omega, pow_succ, ← h]; ring
  simpa [he] using odd_run (6*r+5) 1

private theorem lift_pair (x : ℤ) (r s : ℤ) (h : x ≡ r [ZMOD 262144])
    (b : ℤ) (hb : 729*(r+1)-1 = s+262144*b)
    (he : orbit 18 r = orbit 18 s + 3^(odds 18 s)*b)
    (hq : odds 18 r = odds 18 s+6) :
    orbit 18 x = orbit 18 (729*(x+1)-1) := by
  obtain ⟨v, hv⟩ := Int.modEq_iff_add_fac.mp h.symm
  have hy : 729*(x+1)-1 = s+2^18*(b+729*v) := by rw [hv]; linear_combination hb
  rw [hy, hv, show (262144:ℤ) = 2^18 by decide, lift_orbit, lift_orbit, he, hq, pow_add]
  ring

/-- Exponent bits are listed least significant first, so every intermediate
residue in the two finite modular checks is small. -/
private def exponent : List Bool → ℕ
  | [] => 0
  | bit::bs => 2 * exponent bs + (if bit then 1 else 0)

private def residue : List Bool → ℤ
  | [] => 1
  | bit::bs => (residue bs ^ 2 * (if bit then 3 else 1)) % 262144

private theorem residue_correct (bs : List Bool) :
    (3:ℤ)^exponent bs ≡ residue bs [ZMOD 262144] := by
  induction bs with
  | nil => decide
  | cons bit bs ih =>
    rw [exponent, pow_add, Nat.mul_comm, pow_mul]
    unfold residue
    have h := (ih.pow 2).mul_right ((3:ℤ)^(if bit then 1 else 0))
    cases bit <;> simpa [Int.ModEq] using h

/-- r is the index of the *lower* starter in the pair (r,r+1). -/
theorem successive_terminals (r : ℕ) (h : r%32768=16382 ∨ r%32768=22964) :
    orbit 18 ((3:ℤ)^(6*r+5)-1) = orbit 18 ((3:ℤ)^(6*(r+1)+5)-1) := by
  let k := 6*r+5
  have next : (3:ℤ)^(6*(r+1)+5)-1 = 729*((3^k-1)+1)-1 := by
    rw [show 6*(r+1)+5=k+6 by dsimp [k]; omega, pow_add]; ring
  rw [next]
  have period : (3:ℤ)^(6*32768) ≡ 1 [ZMOD 262144] := by
    have h := (power_period 15).pow 3
    rw [← pow_mul, one_pow] at h
    exact h
  have decomp : 6*r+5 = 6*(r%32768)+5+(6*32768)*(r/32768) := by omega
  have phase : (3:ℤ)^(6*r+5)-1 ≡ 3^(6*(r%32768)+5)-1 [ZMOD 262144] := by
    rw [decomp, pow_add, pow_mul]
    simpa only [one_pow, mul_one] using (((period.pow (r/32768)).mul_left (3^(6*(r%32768)+5))).sub_right 1)
  rcases h with h | h <;> rw [h] at phase
  · exact lift_pair _ 7970 43690 (phase.trans (by
      let bs := [true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true]
      have hn : 6*16382+5 = exponent bs := by decide
      rw [hn]
      exact ((residue_correct bs).sub_right 1).trans (by decide))) 22 (by decide) (by decide) (by decide)
  · exact lift_pair _ 47378 198426 (phase.trans (by
      let bs := [true, false, true, true, true, true, false, false, false, true, false, true, true, false, false, false, false, true]
      have hn : 6*22964+5 = exponent bs := by decide
      rw [hn]
      exact ((residue_correct bs).sub_right 1).trans (by decide))) 131 (by decide) (by decide) (by decide)

theorem shorter_transfer (r : ℕ) (h : r%32768=16382 ∨ r%32768=22964) :
    reachesOne (6*starter r+1) → reachesOne (6*starter (r+1)+1) := by
  intro prev
  have low := reaches_after (6*r+5) prev
  rw [upper_endpoint] at low
  have meet := reaches_after 18 low
  rw [successive_terminals r h] at meet
  apply after_reaches (6*(r+1)+5)
  rw [upper_endpoint]
  exact after_reaches 18 meet

/-! ## No bounded search can meet every earlier ternary terminal

Multiplying a rational input by a fixed odd denominator D changes the odd
numerator step to (3n+D)/2. This gives an integral proof of the obstruction
at the limiting exponent k=-1, while the conclusion is about positive inputs.
-/
private def scaledStep (D x : ℤ) := if x % 2 = 0 then x/2 else (3*x+D)/2

private def scaled (D : ℤ) : ℕ → ℤ → ℤ
  | 0, x => x
  | t+1, x => scaled D t (scaledStep D x)

private theorem scaled_add (D : ℤ) (i j : ℕ) (x : ℤ) :
    scaled D (i+j) x = scaled D j (scaled D i x) := by
  induction i generalizing x with
  | zero => simp [scaled]
  | succ i ih => simpa [Nat.succ_add, scaled] using ih (scaledStep D x)

private theorem scaled_mul (D : ℤ) (hD : D%2=1) (t : ℕ) (x : ℤ) :
    scaled D t (D*x) = D*orbit t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have h : scaledStep D (D*x) = D*step x := by
      unfold scaledStep step
      have hp : (D*x)%2 = x%2 := by rw [Int.mul_emod, hD]; simp
      rw [hp]
      split
      · rename_i he
        have hx : x = 2*(x/2) := by omega
        conv_lhs => rw [hx]
        rw [show D*(2*(x/2))=2*(D*(x/2)) by ring]; omega
      · rename_i he
        have hx : 3*x+1 = 2*((3*x+1)/2) := by omega
        rw [show 3*(D*x)+D = 2*(D*((3*x+1)/2)) by
          calc
            _ = D*(3*x+1) := by ring
            _ = D*(2*((3*x+1)/2)) := congrArg (D*·) hx
            _ = _ := by ring]
        omega
    simpa [scaled, orbit, h] using ih (step x)

private theorem scaled_mod (D : ℤ) (t : ℕ) {x y m : ℤ}
    (h : x ≡ y [ZMOD 2^t*m]) : scaled D t x ≡ scaled D t y [ZMOD m] := by
  induction t generalizing x y with
  | zero => simpa [scaled] using h
  | succ t ih =>
    apply ih
    obtain ⟨v,hv⟩ := Int.modEq_iff_add_fac.mp h
    let w := 2^t*m*v
    have hy : y = x+2*w := by rw [hv]; dsimp [w]; ring
    have hp : y%2 = x%2 := by omega
    unfold scaledStep
    rw [hp]
    split
    · exact Int.modEq_iff_add_fac.mpr ⟨v, by change y/2 = x/2+w; omega⟩
    · apply Int.modEq_iff_add_fac.mpr
      refine ⟨3*v, ?_⟩
      rw [show 3*y+D = (3*x+D)+2*(3*w) by rw [hy]; ring,
        show 2^t*m*(3*v)=3*w by dsimp [w]; ring]
      omega

/-- After two steps the earlier reference is nonzero and lies above -D/3.
Once in this region a negative even input stays negative on halving, and a
negative odd input becomes positive. Thus zero is inaccessible. -/
private theorem avoids_zero (D : ℤ) (hd : D%2=1) (hD : 9 ≤ D) (t : ℕ) :
    scaled D t (1-D) ≠ 0 := by
  have inv (n : ℕ) (x : ℤ) (hx : x ≠ 0 ∧ -D < 3*x) :
      scaled D n x ≠ 0 := by
    induction n generalizing x with
    | zero => exact hx.1
    | succ n ih =>
      apply ih
      unfold scaledStep
      split <;> constructor <;> omega
  have h1 : scaledStep D (1-D) = (1-D)/2 := by simp [scaledStep, show (1-D)%2=0 by omega]
  match t with
  | 0 => change 1-D ≠ 0; omega
  | 1 => change scaledStep D (1-D) ≠ 0; rw [h1]; omega
  | n+2 =>
    change scaled D n (scaledStep D (scaledStep D (1-D))) ≠ 0
    rw [h1]
    apply inv
    unfold scaledStep
    split <;> constructor <;> omega

private theorem ref_gap (D Q : ℤ) (hd : D%2=1) (hD : 9 ≤ D)
    (hDQ : D=3*Q) (i j : ℕ) : scaled D i (-2*Q) ≠ scaled D j (1-D) := by
  have two : scaled D 2 (-2*Q) = 0 := by
    have hq : Q%2=1 := by omega
    have hfirst : scaledStep D (-2*Q) = -Q := by unfold scaledStep; split <;> omega
    change scaledStep D (scaledStep D (-2*Q)) = 0
    rw [hfirst]; unfold scaledStep; split <;> omega
  have fixed (n : ℕ) : scaled D n 0 = 0 := by induction n <;> simp_all [scaled, scaledStep]
  intro meet
  have eq := congrArg (scaled D 2) meet
  rw [← scaled_add, Nat.add_comm i, scaled_add, two, fixed, ← scaled_add] at eq
  exact avoids_zero D hd hD _ eq.symm

private theorem scaled_bound (D : ℤ) (hD : 0 ≤ D) (t : ℕ) {x : ℤ}
    (hx : -D ≤ x ∧ x ≤ D) :
    -(2^t*D) ≤ scaled D t x ∧ scaled D t x ≤ 2^t*D := by
  induction t with
  | zero => simpa [scaled] using hx
  | succ t ih =>
    have ht : D ≤ 2^t*D := by
      simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by decide : (1:ℤ) ≤ 2) (n:=t)) hD
    rw [scaled_add D t 1, pow_succ]
    change -(2^t*2*D) ≤ scaledStep D (scaled D t x) ∧ scaledStep D (scaled D t x) ≤ 2^t*2*D
    rw [show (2:ℤ)^t*2*D=2*(2^t*D) by ring]
    unfold scaledStep; split <;> constructor <;> omega

private theorem pos_bounds (t : ℕ) {x : ℤ} (hx : 0 < x) :
    x ≤ 2^t*orbit t x ∧ orbit t x ≤ 2^t*x := by
  induction t generalizing x with
  | zero => simp [orbit]
  | succ t ih =>
    have hs : 0 < step x ∧ x ≤ 2*step x ∧ step x ≤ 2*x := by
      unfold step; split <;> constructor <;> omega
    obtain ⟨h1,h2⟩ := ih hs.1
    change x ≤ 2^(t+1)*orbit t (step x) ∧ orbit t (step x) ≤ 2^(t+1)*x
    constructor
    · calc
        _ ≤ 2*step x := hs.2.1
        _ ≤ 2*(2^t*orbit t (step x)) := by gcongr
        _ = _ := by ring
    · calc
        _ ≤ 2^t*step x := h2
        _ ≤ 2^t*(2*x) := by gcongr; exact hs.2.2
        _ = _ := by ring

private theorem scaled_through (D : ℤ) (H t : ℕ) (ht : t ≤ H) {m x y : ℤ}
    (h : x ≡ y [ZMOD 2^H*m]) : scaled D t x ≡ scaled D t y [ZMOD m] := by
  apply scaled_mod
  apply Int.ModEq.of_dvd _ h
  refine ⟨2^(H-t), ?_⟩
  conv_lhs => rw [show H=t+(H-t) by omega]
  rw [pow_add]; ring

/-- The comparison is with *every* smaller positive exponent e, using any two
clocks up to H. It is enough that 3^(k+1) is 1 modulo 2^(4H+3). -/
theorem all_earlier_separated (H k e i j : ℕ) (he : 0 < e) (hek : e < k)
    (hi : i ≤ H) (hj : j ≤ H)
    (hpow : (3:ℤ)^(k+1) ≡ 1 [ZMOD 2^(4*H+3)]) :
    orbit i ((3:ℤ)^k-1) ≠ orbit j ((3:ℤ)^e-1) := by
  intro meet
  let N : ℤ := 2^H
  let d := k-e
  let Q : ℤ := 3^d
  let D := 3*Q
  let m := 8*N^3
  have hn : 1 ≤ N := one_le_pow₀ (by decide) (n:=H)
  have heq : e+d=k := by dsimp [d]; omega
  have hQ : 3 ≤ Q := by
    change (3:ℤ)^1 ≤ 3^d
    apply pow_le_pow_right₀ (by decide)
    dsimp [d]; omega
  have hD : 9 ≤ D := by dsimp [D]; omega
  have hd : D%2=1 := by
    have h : (3:ℤ) ≡ 1 [ZMOD 2] := by decide
    have := (h.mul (h.pow d))
    simpa [D,Q,Int.ModEq] using this
  have hiN : (2:ℤ)^i ≤ N := pow_le_pow_right₀ (by decide) hi
  have hjN : (2:ℤ)^j ≤ N := pow_le_pow_right₀ (by decide) hj
  have hpos (n : ℕ) (hn' : 0<n) : 0 < (3:ℤ)^n-1 := by
    have := one_lt_pow₀ (by decide : (1:ℤ)<3) (by omega : n≠0)
    omega
  have lo := (pos_bounds i (hpos k (by omega))).1
  have up := (pos_bounds j (hpos e he)).2
  rw [meet] at lo
  have hbase := (hpos e he).le
  have size : (3:ℤ)^k-1 ≤ N^2*(3^e-1) := calc
    _ ≤ 2^i*orbit j ((3:ℤ)^e-1) := lo
    _ ≤ 2^i*(2^j*(3^e-1)) := by gcongr
    _ ≤ N*(N*(3^e-1)) := by gcongr
    _ = _ := by ring
  have hk : (3:ℤ)^k = 3^e*Q := by rw [← heq, pow_add]
  have hcap : Q ≤ N^2 := by
    rw [hk] at size
    by_contra! h
    have hlt := mul_lt_mul_of_pos_left h (by positivity : 0 < (3:ℤ)^e)
    have hnsq : 1 ≤ N^2 := one_le_pow₀ hn
    linarith
  have hm : 2*(N*D) < m := by
    change 2*(N*(3*Q)) < 8*N^3
    have h1 := mul_le_mul_of_nonneg_left hcap (by omega : 0 ≤ N)
    have h2 : 0 < N^3 := pow_pos (by omega) _
    nlinarith
  have hp : (3:ℤ)^(k+1) ≡ 1 [ZMOD 2^H*m] := by
    convert hpow using 1
    dsimp [m,N]
    rw [show 4*H+3=H+3*H+3 by omega, pow_add, pow_add, Nat.mul_comm 3 H, pow_mul]
    ring
  have low : 1-D ≡ D*(3^e-1) [ZMOD 2^H*m] := by
    have h : (3:ℤ)^(k+1) = D*3^e := by rw [pow_succ, hk]; dsimp [D]; ring
    convert hp.symm.sub_right D using 1
    rw [h]; ring
  have high : -2*Q ≡ D*(3^k-1) [ZMOD 2^H*m] := by
    convert (hp.symm.mul_left Q).sub_right D using 1
    · dsimp [D]; ring
    · rw [pow_succ]; dsimp [D]; ring
  have sh := scaled_through D H i hi high
  have sl := scaled_through D H j hj low
  rw [scaled_mul D hd, meet] at sh
  rw [scaled_mul D hd] at sl
  have congr := sh.trans sl.symm
  have bh := scaled_bound D (by omega) i (x := -2*Q) (by dsimp [D]; omega)
  have bl := scaled_bound D (by omega) j (x := 1-D) (by omega)
  have bhi := mul_le_mul_of_nonneg_right hiN (by omega : 0 ≤ D)
  have blj := mul_le_mul_of_nonneg_right hjN (by omega : 0 ≤ D)
  obtain ⟨v, hv⟩ := Int.modEq_iff_add_fac.mp congr
  have small : -(N*D) ≤ scaled D i (-2*Q) ∧ scaled D i (-2*Q) ≤ N*D ∧
      -(N*D) ≤ scaled D j (1-D) ∧ scaled D j (1-D) ≤ N*D := by omega
  have hmp : 0 < m := by dsimp [m]; positivity
  have hvzero : v=0 := by
    by_contra hnz
    rcases lt_or_gt_of_ne hnz with hneg | hpos'
    · have hprod := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) hmp.le
      rw [mul_neg_one] at hprod; omega
    · have hprod := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) hmp.le
      rw [mul_one] at hprod; omega
  rw [hvzero, mul_zero, add_zero] at hv
  exact ref_gap D Q hd hD rfl i j hv.symm

/-- For every H this gives infinitely many k=5 modulo 6. -/
theorem exceptional_exponents (H k e i j u : ℕ)
    (hk : k+1=6*2^(4*H)*u) (he : 0<e) (hek : e<k) (hi : i≤H) (hj : j≤H) :
    orbit i ((3:ℤ)^k-1) ≠ orbit j ((3:ℤ)^e-1) := by
  apply all_earlier_separated H k e i j he hek hi hj
  have hp := (power_period (4*H)).pow (3*u)
  rw [← pow_mul, one_pow] at hp
  rw [hk]

  convert hp using 1
  congr 1
  ring

/-! ## Exact positive-orbit replay

Arithmetic is carried out in naturals for efficient proof by kernel
reduction. Each 224-step jump follows from the same affine lifting lemma
used for the symbolic transfers.
-/
namespace Replay

def natStep (x : ℕ) := if x%2=0 then x/2 else (3*x+1)/2

def data : ℕ → ℕ → ℕ × ℕ
  | 0, x => (x,1)
  | t+1, x =>
    let (v,p) := data t (natStep x)
    (v, if x%2=0 then p else p*3)

private theorem step_cast (x : ℕ) : (natStep x : ℤ) = step x := by
  by_cases h : x%2=0
  · have hi : (x:ℤ)%2=0 := by exact_mod_cast h
    simp [natStep, step, h, hi, Int.natCast_ediv]
  · have hi : (x:ℤ)%2≠0 := by exact_mod_cast h
    simp [natStep, step, h, hi, Int.natCast_ediv]

private theorem data_valid (t x : ℕ) :
    ((data t x).1 : ℤ) = orbit t x ∧ ((data t x).2 : ℤ) = 3^(odds t x) := by
  induction t generalizing x with
  | zero => simp [data, orbit, odds]
  | succ t ih =>
    obtain ⟨hv,hp⟩ := ih (natStep x)
    rw [step_cast] at hv hp
    by_cases h : x%2=0
    · have hi : (x:ℤ)%2=0 := by exact_mod_cast h
      simpa [data,orbit,odds,h,hi] using And.intro hv hp
    · have hi : (x:ℤ)%2≠0 := by exact_mod_cast h
      simp [data,orbit,odds,h,hi,pow_succ,hv,hp]

def jump (x : ℕ) :=
  let block := data 224 (x%2^224)
  block.1+block.2*(x/2^224)

theorem jump_valid (x : ℕ) : (jump x : ℤ) = orbit 224 x := by
  let r := x%2^224
  let q := x/2^224
  have he : x = r+2^224*q := (Nat.mod_add_div x _).symm
  have h := lift_orbit 224 (r:ℤ) (q:ℤ)
  have he' : (x:ℤ) = (r:ℤ)+2^224*(q:ℤ) := by exact_mod_cast he
  rw [← he'] at h
  obtain ⟨hv,hp⟩ := data_valid 224 r
  change (((data 224 r).1 + (data 224 r).2*q : ℕ) : ℤ) = _
  push_cast
  rw [hv,hp,h]

def walk : ℕ → ℕ → ℕ
  | 0, x => x
  | t+1, x => walk t (jump x)

theorem walk_valid (t x : ℕ) : (walk t x : ℤ) = orbit (224*t) x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [walk, ih, jump_valid, ← orbit_add]
    congr 1; omega

def small : ℕ → ℕ → ℕ
  | 0, x => x
  | t+1, x => small t (natStep x)

theorem small_valid (t x : ℕ) : (small t x : ℤ) = orbit t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simpa [small, orbit, step_cast] using ih (natStep x)

/-- Binary powering with small recursion depth, including for large exponents. -/
def powThree (e : ℕ) : ℕ :=
  if e=0 then 1 else (powThree (e/2))^2 * (if e%2=1 then 3 else 1)
termination_by e

theorem powThree_valid (e : ℕ) : (powThree e : ℤ) = 3^e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powThree]
    split
    · rename_i h; simp [h]
    · rename_i h
      have hh := ih (e/2) (by omega)
      by_cases hp : e%2=1
      · simp only [hp, if_true, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hh]
        conv_rhs => rw [show e=e/2*2+1 by omega, pow_succ, pow_mul]
      · simp only [hp, if_false, mul_one, Nat.cast_pow, hh]
        conv_rhs => rw [show e=e/2*2 by omega, pow_mul]

theorem join_walk {x y : ℕ} {v : ℤ} (b t : ℕ) (h : walk b x=y) (next : orbit t (y:ℤ)=v) :
    orbit (224*b+t) (x:ℤ)=v := by rw [orbit_add, ← walk_valid, h, next]

theorem join_parts {x y z : ℤ} (a b : ℕ) (h : orbit a x=y) (h' : orbit b y=z) :
    orbit (a+b) x=z := by rw [orbit_add, h, h']

theorem finish {x : ℕ} (t : ℕ) (h : small t x=1) : orbit t (x:ℤ)=1 := by
  rw [← small_valid, h]; rfl

theorem terminal_start {x : ℕ} (k t : ℕ) (hx : powThree k=x+1)
    (ht : orbit t (x:ℤ)=1) : orbit t ((3:ℤ)^k-1)=1 := by
  have he := powThree_valid k
  rw [hx] at he
  push_cast at he
  rwa [← he, add_sub_cancel_right]

theorem upper_time (r t : ℕ) (h : orbit t ((3:ℤ)^(6*r+5)-1)=1) :
    orbit (6*r+5+t) (6*starter r+1)=1 := by rw [orbit_add, upper_endpoint, h]

theorem successor_time (r t : ℕ) (hr : r%32768=16382 ∨ r%32768=22964) (ht : 18≤t)
    (h : orbit t ((3:ℤ)^(6*r+5)-1)=1) :
    orbit t ((3:ℤ)^(6*(r+1)+5)-1)=1 := by
  have len : t=18+(t-18) := by omega
  conv_lhs => rw [len, orbit_add, ← successive_terminals r hr, ← orbit_add, ← len]
  exact h

end Replay
end CollatzClockObstruction
