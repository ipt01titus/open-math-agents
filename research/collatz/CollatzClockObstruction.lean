import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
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
They use no assumed convergence theorem.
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

end CollatzClockObstruction
