import Mathlib

/-! Any positive target value at any finite time has a positive initial
value reaching it. The sequence definition follows the OEIS A262922
statement, with update modulus n+2 at step n. -/
namespace A262922.Realization

def sequence (R initial : ℕ) : ℕ → ℕ
  | 0 => initial
  | n + 1 =>
      let previous := sequence R initial n
      let d := Nat.gcd previous (n + 2)
      if d = 1 then previous + (n + 2) + R else previous / d

theorem reach (R n x : ℕ) :
    sequence R ((n+1).factorial*x) n = x := by
  induction n generalizing x with
  | zero => simp [sequence]
  | succ n ih =>
    have eq : (n+1+1).factorial*x = (n+1).factorial*((n+2)*x) := by
      rw [Nat.factorial_succ (n+1)]
      ring
    have hg : Nat.gcd ((n+2)*x) (n+2) = n+2 :=
      Nat.gcd_eq_right (dvd_mul_right _ _)
    have hne : n+2 ≠ 1 := by omega
    rw [eq, sequence, ih]
    simp only [hg, if_neg hne]
    exact Nat.mul_div_cancel_left x (by omega)

/-- A proposed positive tail with the actual step equations is realized
from time N by the explicit positive seed. -/
theorem realize (R N : ℕ) (a : ℕ → ℕ) (ha : 0 < a N)
    (step : ∀ n ≥ N, a (n+1) =
      if Nat.gcd (a n) (n+2) = 1 then a n + (n+2) + R
      else a n / Nat.gcd (a n) (n+2)) :
    ∃ initial > 0, ∀ n ≥ N, sequence R initial n = a n := by
  refine ⟨(N+1).factorial*a N, Nat.mul_pos (Nat.factorial_pos _) ha, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact reach R N (a N)
  | succ n hn ih =>
    rw [sequence, step n hn]
    simp only [ih]

#print axioms reach
#print axioms realize
end A262922.Realization
