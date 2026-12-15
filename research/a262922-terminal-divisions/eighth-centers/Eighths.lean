import Mathlib

/-! Divisibility at a projected center. All variables in the
translation lemmas are integers. The factor e is the 2-part of the
period and q divides its odd part u. -/
namespace A262922.Eighths

theorem translate {u e q b f : ℤ} (hb : u ∣ b) (hq : q ∣ u)
    (cop : IsCoprime (8*e) f) :
    ∃ k : ℤ, q*f ∣ b + 8*k*(e*u) := by
  obtain ⟨a,ha⟩ := hb
  obtain ⟨v,hv⟩ := hq
  obtain ⟨x,y,hxy⟩ := cop
  refine ⟨-a*x,v*a*y,?_⟩
  rw [ha,hv]
  linear_combination -(q*v*a) * hxy

theorem clear_eight {f n : ℤ} (cop : IsCoprime (8 : ℤ) f)
    (h : f ∣ 8*n) : f ∣ n := by
  obtain ⟨x,y,eq⟩ := cop
  obtain ⟨u,hu⟩ := h
  refine ⟨x*u+y*n,?_⟩
  linear_combination x*hu - n*eq

/-- On a translate with q*f dividing b', a signed common divisor
is an actual common divisor. B is b'/q. -/
theorem transfer {q f m B n x : ℤ} (cop : IsCoprime (8 : ℤ) f)
    (atCenter : f ∣ B) (hi : f ∣ 8*m-q*B) (hy : f ∣ 8*x-n*B) :
    f ∣ m ∧ f ∣ x := by
  constructor
  · apply clear_eight cop
    simpa only [sub_add_cancel] using dvd_add hi (dvd_mul_of_dvd_right atCenter q)
  · apply clear_eight cop
    simpa only [sub_add_cancel] using dvd_add hy (dvd_mul_of_dvd_right atCenter n)

/-- An integral signed zero itself forces the denominator to divide b. -/
theorem denom {b x n q : ℤ} (cop : IsCoprime n q) (h : 8*x*q = b*n) : q ∣ b := by
  obtain ⟨v,w,eq⟩ := cop
  refine ⟨8*x*v+b*w,?_⟩
  linear_combination -v*h - b*eq

theorem far {i j : ℤ} (h : i = 8*j+3 ∨ i = 8*j+5) : 1 < |i| := by
  rw [lt_abs]
  omega

theorem propagate {g x b s x' s' : ℚ} (hg : g ≠ 0) (hy : 8*x = b*s)
    (hx : x = g*x') (hs : s = g*s') : 8*x' = b*s' := by
  apply mul_left_cancel₀ hg
  rw [hx,hs] at hy
  linear_combination hy

theorem no_zero {P : ℕ → Prop} {l n : ℕ}
    (hle : l ≤ n) (step : ∀ i, l ≤ i → i < n → P i → P (i+1))
    (stop : ¬ P n) : ¬ P l := by
  intro h
  apply stop
  have aux : ∀ j, l ≤ j → j ≤ n → P j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => h
    | succ i hli ih =>
      intro hi
      exact step i hli hi (ih (by omega))
  exact aux n hle le_rfl

theorem reset {x m b s : ℚ} (nonzero : 8*m ≠ b) (pos : 0 < s) (h : x = m*s) :
    8*x ≠ b*s := by
  rw [h, ← mul_assoc]
  exact fun eq => nonzero (mul_right_cancel₀ pos.ne' eq)

theorem periodic_gcd {a R y t : ℤ} (h : y ∣ R-a) :
    IsCoprime (t-8*R) y ↔ IsCoprime (t-8*a) y := by
  obtain ⟨v,hv⟩ := h
  constructor
  · rintro ⟨x,z,hz⟩
    refine ⟨x,z-8*v*x,?_⟩
    linear_combination hz + 8*x*hv
  · rintro ⟨x,z,hz⟩
    refine ⟨x,z+8*v*x,?_⟩
    linear_combination hz - 8*x*hv

#print axioms translate
#print axioms clear_eight
#print axioms transfer
#print axioms denom
#print axioms far
#print axioms propagate
#print axioms no_zero
#print axioms reset
#print axioms periodic_gcd
end A262922.Eighths
