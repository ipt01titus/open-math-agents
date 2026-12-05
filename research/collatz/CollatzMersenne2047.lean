import CollatzLeastResidual

/-! Exact ordinary first visits for the first eightfold Mersenne witness. -/
namespace CollatzLeastClimb
open CollatzRefinement CollatzTargets

private def quick (n : ℕ) := if n%2=0 then n/2 else 3*n+1

private theorem quick_eq : quick=ordinary := by
  funext n; simp only [quick,ordinary,Nat.even_iff]

private def run : ℕ → ℕ → ℕ
  | 0, n => n
  | t+1, n => run t (quick n)

private theorem run_eq (t n : ℕ) : run t n=ordinary^[t] n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih => rw [run,ih,quick_eq,Function.iterate_succ_apply]

private def chunks : ℕ → ℕ → ℕ
  | 0,n => n
  | b+1,n => chunks b (run 128 n)

private theorem chunks_eq (b n : ℕ) : chunks b n=ordinary^[128*b] n := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih =>
    rw [chunks,ih,run_eq,Nat.mul_succ,Function.iterate_add_apply]

private theorem at_eight {t n : ℕ} (ht : ordinary^[t] n=8) : FirstAt 1 (t+3) n := by
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,ht]; decide
  · intro j hj hit
    by_cases h : j≤t
    · have eq : t=(t-j)+j := by omega
      rw [eq,Function.iterate_add_apply,hit] at ht
      have cyc (s : ℕ) : ordinary^[s] 1=1 ∨ ordinary^[s] 1=4 ∨ ordinary^[s] 1=2 := by
        induction s with
        | zero => exact Or.inl rfl
        | succ s ih =>
          rw [Function.iterate_succ_apply']; rcases ih with H | H | H <;> rw [H] <;> decide
      rcases cyc (t-j) with H | H | H <;> omega
    · have eq : j=t+1 ∨ j=t+2 := by omega
      rcases eq with rfl | rfl
      · rw [Nat.add_comm,Function.iterate_add_apply,ht] at hit; exact (by decide : ordinary^[1] 8≠1) hit
      · rw [Nat.add_comm,Function.iterate_add_apply,ht] at hit; exact (by decide : ordinary^[2] 8≠1) hit

private theorem finish_at (b r n : ℕ) (result : run r (chunks b n)=8) : FirstAt 1 (128*b+r+3) n := by
  apply at_eight
  rwa [run_eq,chunks_eq,←Function.iterate_add_apply,Nat.add_comm] at result

set_option maxRecDepth 8192 in
theorem mersenne_pair_first :
    FirstAt 1 27444 (2^2044-1) ∧ FirstAt 1 27447 (2^2047-1) := by
  exact ⟨finish_at 214 49 _ (by decide +kernel),finish_at 214 52 _ (by decide +kernel)⟩

end CollatzLeastClimb
#print axioms CollatzLeastClimb.mersenne_pair_first
