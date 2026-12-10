import Mathlib

namespace A262922.Obstructions

/-- A single positive linear form certifies an entire range of denominators. -/
theorem positive_certificate {d U u v p q Q : ℤ}
    (hu : 0 < u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hq : 0 < q)
    (hs : p ≤ 6*q) (hQ : q ≤ Q) (hcert : d ∣ u-v*U)
    (hsize : (u+6*v)*Q < d) (hcandidate : d ∣ p+q*U) : False := by
  obtain ⟨a,ha⟩ := hcert
  obtain ⟨b,hb⟩ := hcandidate
  have dv : d ∣ u*q+v*p := ⟨a*q+v*b, by linear_combination q*ha+v*hb⟩
  have pos : 0 < u*q+v*p := by positivity
  have upper : u*q+v*p ≤ (u+6*v)*Q := by
    nlinarith [mul_le_mul_of_nonneg_left hs hv,
      mul_le_mul_of_nonneg_left hQ (show 0 ≤ u+6*v by omega)]
  exact (not_lt_of_ge (Int.le_of_dvd pos dv)) (lt_of_le_of_lt upper hsize)

/-- Two fractions in the same class satisfy a height gap. -/
theorem determinant_gap {d U p q r s : ℤ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hq : 0 < q) (hs : 0 < s) (hpq : p ≤ 6*q) (hrs : r ≤ 6*s)
    (h1 : d ∣ p+q*U) (h2 : d ∣ r+s*U) (hne : p*s ≠ r*q) : d ≤ 6*q*s := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  have dv : d ∣ p*s-r*q := ⟨a*s-b*q, by linear_combination s*ha-q*hb⟩
  rcases lt_or_gt_of_ne hne with h | h
  · have dv' : d ∣ r*q-p*s := by simpa using dvd_neg.mpr dv
    have hh := Int.le_of_dvd (sub_pos.mpr h) dv'
    nlinarith [mul_le_mul_of_nonneg_right hrs hq.le, mul_nonneg hp hs.le]
  · have hh := Int.le_of_dvd (sub_pos.mpr h) dv
    nlinarith [mul_le_mul_of_nonneg_right hpq hs.le, mul_nonneg hr hq.le]

def step (R m b : ℕ) : ℕ :=
  if b.gcd m = 1 then b+m+R else b/(b.gcd m)

/-- At an odd index with odd offset an even input stays even. -/
theorem even_through_odd {R m b : ℕ} (hR : Odd R) (hm : Odd m) (hb : 2 ∣ b) :
    2 ∣ step R m b := by
  unfold step
  split_ifs with h
  · obtain ⟨j,hj⟩ := hR
    obtain ⟨k,hk⟩ := hm
    omega
  · have oddg : Odd (b.gcd m) := Odd.of_dvd_nat hm (Nat.gcd_dvd_right b m)
    have he : 2 ∣ b / b.gcd m * b.gcd m := by
      simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_left b m)] using hb
    rcases Nat.prime_two.dvd_mul.mp he with hh | hh
    · exact hh
    · exact False.elim (oddg.not_two_dvd_nat hh)

/-- Without an even gcd at either endpoint, every intervening even-index step
is a division by at least three. -/
theorem forced_odd_division {R j b : ℕ} (hR : Odd R) (hj : 2 ∣ j)
    (start : ¬ 2 ∣ b.gcd j)
    (finish : ¬ 2 ∣ (step R (j+1) (step R j b)).gcd (j+2)) :
    3 ≤ b.gcd j := by
  have bj : ¬ 2 ∣ b := fun h => start (Nat.dvd_gcd h hj)
  have jp : 2 ∣ j+2 := by omega
  have jj : Odd (j+1) := by obtain ⟨k,h⟩ := hj; exact ⟨k,by omega⟩
  by_contra! h
  have one : b.gcd j = 1 := by omega
  have ev : 2 ∣ step R j b := by
    simp only [step,one,if_true]
    obtain ⟨k,hk⟩ := hR
    omega
  exact finish (Nat.dvd_gcd (even_through_odd hR jj ev) jp)

theorem step_upper (R m b : ℕ) : step R m b ≤ b+m+R := by
  unfold step
  split_ifs
  · rfl
  · exact (Nat.div_le_self _ _).trans (by omega)

/-- Two updates contract the old state by three, apart from one additive update. -/
theorem pair_bound {R j b : ℕ} (large : 3 ≤ b.gcd j) :
    3 * step R (j+1) (step R j b) ≤ b + 3*(j+1+R) := by
  have h := step_upper R (j+1) (step R j b)
  have ds : step R j b = b/(b.gcd j) := by
    simp [step,show b.gcd j ≠ 1 by omega]
  rw [ds] at h ⊢
  have aux := Nat.mul_le_mul_left (b/(b.gcd j)) large
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left b j)] at aux
  omega

/-- Core of the prime window. An odd gcd at all three even moduli is
impossible when the ordinary state at 2p has already contracted below 4p. -/
theorem prime_core {R p b : ℕ} (hR : Odd R) (prime : p.Prime) (small : b < 4*p)
    (cop₁ : R.gcd (2*p+2) = 1) (cop₃ : (R+2).gcd (2*p+2) = 1)
    (clean₀ : ¬ 2 ∣ b.gcd (2*p))
    (clean₂ : ¬ 2 ∣ (step R (2*p+1) (step R (2*p) b)).gcd (2*p+2)) :
    2 ∣ (step R (2*p+3) (step R (2*p+2)
      (step R (2*p+1) (step R (2*p) b)))).gcd (2*p+4) := by
  let z := step R (2*p+1) (step R (2*p) b)
  have even₀ : 2 ∣ 2*p := dvd_mul_right _ _
  have even₂ : 2 ∣ 2*p+2 := by omega
  have big := forced_odd_division hR even₀ clean₀ clean₂
  let g := b.gcd (2*p)
  have cop : g.Coprime 2 := Nat.coprime_two_right.mpr (by
    rw [Nat.odd_iff]; change ¬ 2 ∣ g at clean₀; omega)
  have gp : g ∣ p := cop.dvd_of_dvd_mul_left (Nat.gcd_dvd_right b (2*p))
  have eqg : g = p := (Nat.dvd_prime_two_le prime (by change 2 ≤ b.gcd (2*p); omega)).mp gp
  have eg : b.gcd (2*p) = p := eqg
  have pe := prime.two_le
  have bw : step R (2*p) b = b/p := by simp [step,eg,show p≠1 by omega]
  have db : p ∣ b := eg ▸ Nat.gcd_dvd_left b (2*p)
  have eb := Nat.div_mul_cancel db
  have rb : b/p < 4 := (Nat.div_lt_iff_lt_mul prime.pos).mpr small
  have oddb : ¬ 2 ∣ b := fun hh => clean₀ (Nat.dvd_gcd hh even₀)
  have oq : ¬ 2 ∣ b/p := fun hh => oddb (eb ▸ dvd_mul_of_dvd_left hh p)
  have branches : b/p = 1 ∨ b/p = 3 := by omega
  have gz : z.gcd (2*p+2) = 1 := by
    dsimp [z]
    rw [bw]
    rcases branches with h|h
    · rw [h]
      simp only [step,Nat.gcd_one_left,if_true]
      rw [show 1+(2*p+1)+R=R+(2*p+2) by omega]
      simpa only [Nat.gcd_add_self_left] using cop₁
    · rw [h]
      unfold step
      split_ifs with cg
      · rw [show 3+(2*p+1)+R=(R+2)+(2*p+2) by omega]
        simpa only [Nat.gcd_add_self_left] using cop₃
      · have h3 := Nat.gcd_dvd_left 3 (2*p+1)
        have eq3 := (Nat.dvd_prime Nat.prime_three).mp h3
        rw [show Nat.gcd 3 (2*p+1) = 3 by omega]
        simp
  by_contra bad
  have walk := forced_odd_division (R:=R) (b:=z) hR even₂ clean₂ (by
    simpa only [show 2*p+2+1=2*p+3 by omega,show 2*p+2+2=2*p+4 by omega,z] using bad)
  omega

/-- In the thirteen consecutive modules from 2p-8 through 2p+4, an even
fixed gcd is forced under explicit height, offset and coprimality bounds. -/
theorem prime_window {R p n : ℕ} (hR : Odd R) (prime : p.Prime)
    (hn : n+8=2*p) (even : 2 ∣ n) (offset : 8*R ≤ 2*p)
    (cop₁ : R.gcd (2*p+2) = 1) (cop₃ : (R+2).gcd (2*p+2) = 1)
    (b : ℕ → ℕ) (height : b 0 ≤ 16*(2*p))
    (law : ∀ j, b (j+1) = step R (n+j) (b j)) :
    ∃ j ≤ 12, 2 ∣ (b j).gcd (n+j) := by
  by_contra! hh
  have two (j : ℕ) : b (j+2) = step R (n+j+1) (step R (n+j) (b j)) := by
    rw [law (j+1),law j,Nat.add_assoc]
  have pair (j : ℕ) (he : 2 ∣ j) (hj : j ≤ 6) :
      3*b (j+2) ≤ b j + 3*(2*p+R) := by
    have start := hh j (by omega)
    have stop := hh (j+2) (by omega)
    rw [two] at stop
    have hg := forced_odd_division hR (dvd_add even he) start (by simpa [Nat.add_assoc] using stop)
    have bound := pair_bound (R:=R) hg
    rw [two]
    omega
  have p0 := pair 0 (by decide) (by decide)
  have p2 := pair 2 (by decide) (by decide)
  have p4 := pair 4 (by decide) (by decide)
  have p6 := pair 6 (by decide) (by decide)
  norm_num only [Nat.reduceAdd] at p0 p2 p4 p6
  have small : b 8 < 4*p := by have := prime.pos; omega
  have st := hh 8 (by decide)
  rw [hn] at st
  have s10 := hh 10 (by decide)
  have s12 := hh 12 (by decide)
  have t8 := two 8
  have t10 := two 10
  norm_num only [Nat.reduceAdd] at t8 t10
  rw [hn] at t8
  rw [show n+10=2*p+2 by omega] at s10 t10
  rw [show n+12=2*p+4 by omega] at s12
  rw [t8] at s10
  rw [t10,t8] at s12
  exact s12 (prime_core hR prime small cop₁ cop₃ st s10)

end A262922.Obstructions
