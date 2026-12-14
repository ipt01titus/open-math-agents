import Mathlib

/-! Arithmetic for comparisons across several p-adic depths.
The shifted centers need not agree modulo a high power. The coordinate X
absorbs the center contribution from every later addition in a fixed word. -/
namespace A262922.Depth
open Finset

/-- The accumulated addition coefficient and divisor product start at
A = 0, G = 1. Later coefficients agree modulo the current product. -/
theorem suffix (A G : ℕ → ℕ) (i j : ℕ) (hij : i ≤ j)
    (step : ∀ n < j, G n ∣ G (n+1) ∧ ∃ u, A (n+1) = A n + G n*u) :
    ∃ u, A j = A i + G i*u := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ k hk ih =>
    have old := ih (fun n hn => step n (by omega))
    obtain ⟨u,hu⟩ := old
    have chain : ∀ n, i ≤ n → n ≤ k → G i ∣ G n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact fun _ => dvd_refl _
      | succ l _ ind =>
        intro hl
        exact dvd_trans (ind (by omega)) (step l (by omega)).1
    obtain ⟨v,hv⟩ := chain k hk le_rfl
    obtain ⟨w,hw⟩ := (step k (by omega)).2
    exact ⟨u+v*w, by rw [hw,hu,hv]; ring⟩

/-- Transport of the input across a prefix. At additions g=1,
a=1 and c is the local addend. At divisions a=c=0. -/
theorem transport (G A C g x a c : ℕ → ℕ) (B n : ℕ)
    (init : G 0 = 1 ∧ A 0 = 0 ∧ C 0 = 0)
    (step : ∀ i < n, G (i+1) = G i*g i ∧ A (i+1) = A i+G i*a i ∧
      C (i+1) = C i+G i*c i ∧ g i*x (i+1) = x i+a i*B+c i) :
    G n*x n = x 0 + A n*B + C n := by
  induction n with
  | zero => simp [init.1,init.2.1,init.2.2]
  | succ i ih =>
    obtain ⟨hG,hA,hC,hx⟩ := step i (by omega)
    have prior := ih (fun j hj => step j (by omega))
    rw [hG,mul_assoc,hx,hA,hC]
    linear_combination prior

theorem coordinate {B G A C F u x y X : ℕ}
    (pre : G*x = y+A*B+C) (tail : F = A+G*u) (code : X = y+F*B) :
    X+C = G*(x+u*B) := by
  rw [code,tail]
  linear_combination -pre

/-- Remove the prime-to-p part of G and the shift by a multiple of d. -/
theorem digit {d P V x u B X C : ℕ}
    (hP : P ≠ 0) (cop : d.Coprime V) (db : d ∣ B)
    (eq : X+C = P*V*(x+u*B)) :
    d ∣ x ↔ P*d ∣ X+C := by
  rw [eq,mul_assoc, mul_dvd_mul_iff_left hP]
  have h : d ∣ u*B := dvd_mul_of_dvd_right db u
  constructor
  · intro hx
    exact dvd_mul_of_dvd_right (dvd_add hx h) _
  · intro hv
    exact (Nat.dvd_add_iff_left h).mpr (cop.dvd_of_dvd_mul_left hv)

/-- Two equal residue codes give the same p-power test even with
different shifts and different remaining additions. -/
theorem same_test {d P V x y u v B D X Y C M : ℕ}
    (hP : P ≠ 0) (cop : d.Coprime V) (db : d ∣ B) (dd : d ∣ D)
    (hx : X+C = P*V*(x+u*B)) (hy : Y+C = P*V*(y+v*D))
    (prec : P*d ∣ M) (agree : X ≡ Y [MOD M]) : d ∣ x ↔ d ∣ y := by
  rw [digit hP cop db hx, digit hP cop dd hy]
  exact (agree.add_right C).dvd_iff prec

/-- Comparison against the original signed trajectory only needs one
p-adic digit beyond the number of factors consumed in that trajectory. -/
theorem cutoff {p D K f c : ℕ} (charged : D + min f c ≤ K) :
    p^D * p^(min (f+1) c) ∣ p^(K+1) := by
  rw [← pow_add]
  exact pow_dvd_pow _ (by omega)

#print axioms suffix
#print axioms transport
#print axioms coordinate
#print axioms digit
#print axioms same_test
#print axioms cutoff
end A262922.Depth
