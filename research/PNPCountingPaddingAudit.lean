import FormalConjecturesForMathlib.Computability.Complexity
import Mathlib

/-!
A limited audit of the counting/diagonal/padding scheme in desk notes
1197568 and 1197934. These lemmas do not prove P ≠ NP.
-/

namespace OMA.PNPCountingPaddingAudit

abbrev Gate (n s : ℕ) := Fin 16 × Fin (n + s + 1) × Fin (n + s + 1)
abbrev Code (n s : ℕ) := (Fin (s + 1) → Option (Gate n s)) × Fin (n + s + 1)
abbrev Input (n : ℕ) := Fin n → Bool

theorem code_card (n s : ℕ) :
    Fintype.card (Code n s) =
      (16 * (n + s + 1) ^ 2 + 1) ^ (s + 1) * (n + s + 1) := by
  simp [Code, Gate, pow_two, Nat.add_comm]

theorem input_card (n : ℕ) : Fintype.card (Input n) = 2 ^ n := by
  simp [Input]

/-- The syntactic code type used by the proposed enumeration is too large
for an exhaustive index consisting of a single input of length n. -/
theorem code_card_gt_inputs (n s : ℕ) (hns : n ≤ s) :
    Fintype.card (Input n) < Fintype.card (Code n s) := by
  rw [input_card, code_card]
  have hb : 2 ≤ 16 * (n + s + 1) ^ 2 + 1 := by
    have h : 0 < (n + s + 1) ^ 2 := by positivity
    have : 1 ≤ (n + s + 1) ^ 2 := h
    omega
  have hpow : 2 ^ n < 2 ^ (s + 1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hp := Nat.pow_le_pow_left hb (s + 1)
  have hm : (16 * (n + s + 1) ^ 2 + 1) ^ (s + 1) ≤
      (16 * (n + s + 1) ^ 2 + 1) ^ (s + 1) * (n + s + 1) := by
    exact Nat.le_mul_of_pos_right _ (by omega)
  exact hpow.trans_le (hp.trans hm)

theorem no_full_code_index (n s : ℕ) (hns : n ≤ s)
    (enumerate : Input n → Code n s) : ¬ Function.Surjective enumerate := by
  intro h
  exact (not_le_of_gt (code_card_gt_inputs n s hns))
    (Fintype.card_le_of_surjective enumerate h)

theorem missed_code (n s : ℕ) (hns : n ≤ s)
    (enumerate : Input n → Code n s) :
    ∃ c : Code n s, ∀ x : Input n, enumerate x ≠ c := by
  classical
  by_contra! h
  exact no_full_code_index n s hns enumerate h

/-- The non-surjectivity applies to the actual exponential gate budget
 in note 1197568 at every stated input length. -/
theorem counting_budget_at_least_input_length (n : ℕ) (hn : 16 ≤ n) :
    n ≤ 2 ^ n / (16 * n) := by
  have hexp : 16 * n * n ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      calc
        16 * (n + 1) * (n + 1) ≤ 2 * (16 * n * n) := by nlinarith
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ac_rfl
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < 16 * n)).2 (by nlinarith)

theorem no_full_index_at_counting_budget (n : ℕ) (hn : 16 ≤ n)
    (enumerate : Input n → Code n (2 ^ n / (16 * n))) :
    ¬ Function.Surjective enumerate :=
  no_full_code_index n _ (counting_budget_at_least_input_length n hn) enumerate

/-- A natural-coefficient polynomial is bounded by its coefficient sum
 times x to its degree when x is positive. -/
theorem poly_eval_le (q : Polynomial ℕ) {x : ℕ} (hx : 1 ≤ x) :
    q.eval x ≤ q.eval 1 * x ^ q.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def,
    Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hx (Polynomial.le_natDegree_of_mem_supp i hi))

/-- A literal n^k trace is not uniformly bounded by a polynomial in
 the input length k+n+1 when k is provided in unary. -/
theorem trace_exceeds_every_polynomial (q : Polynomial ℕ) :
    ∃ k n : ℕ, 1 ≤ k ∧ 2 ≤ n ∧ q.eval (k + n + 1) < n ^ k := by
  let d := q.natDegree
  let a := q.eval 1 * 2 ^ d
  let k := d + 1
  let n := max (k + 1) (a + 1)
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkn : k + 1 ≤ n := le_max_left _ _
  have han : a + 1 ≤ n := le_max_right _ _
  have hn : 2 ≤ n := by omega
  have ha : a < n := by omega
  have hpos : 0 < n ^ d := by positivity
  have hupper : q.eval (k + n + 1) ≤ a * n ^ d := by
    calc
      q.eval (k + n + 1) ≤ q.eval 1 * (k + n + 1) ^ d :=
        poly_eval_le q (by omega)
      _ ≤ q.eval 1 * (2 * n) ^ d := by
        gcongr
        omega
      _ = a * n ^ d := by dsimp [a]; rw [mul_pow]; ring
  refine ⟨k, n, hk, hn, hupper.trans_lt ?_⟩
  calc
    a * n ^ d < n * n ^ d := Nat.mul_lt_mul_of_pos_right ha hpos
    _ = n ^ k := by dsimp [k]; rw [pow_succ]; ac_rfl

theorem no_uniform_trace_polynomial :
    ¬ ∃ q : Polynomial ℕ, ∀ k n : ℕ, n ^ k ≤ q.eval (k + n + 1) := by
  rintro ⟨q, hq⟩
  obtain ⟨k, n, _, _, h⟩ := trace_exceeds_every_polynomial q
  exact (not_le_of_gt h) (hq k n)

/-- Even allowing any fixed polynomial expansion of the unary encoding
 does not give a single polynomial bound for literal traces. -/
theorem polynomial_reencoding_does_not_fix_traces (q r : Polynomial ℕ) :
    ∃ k n : ℕ, 1 ≤ k ∧ 2 ≤ n ∧ q.eval (r.eval (k + n + 1)) < n ^ k := by
  simpa only [Polynomial.eval_comp] using trace_exceeds_every_polynomial (q.comp r)

/-- If padding makes the raw trace polynomial in the padded length,
 the numeric lower bound proposed in the notes is also at most polynomial
 in that length. This does not exclude other lower-bound constructions. -/
theorem padded_budget_upper_bound (n k N c : ℕ)
    (htrace : n ^ k ≤ (N + 1) ^ c) :
    n ^ k / (16 * (k + 1) * (Nat.log 2 n + 1)) ≤ (N + 1) ^ c := by
  exact (Nat.div_le_self _ _).trans htrace

/-- Flipping the output bit of an efficient decoded evaluator preserves
 polynomial time in the actual pinned machine/encoding definitions. -/
theorem polytime_not {L : ComplexityTheory.DecisionProblem}
    (h : ComplexityTheory.IsPolyTime L) :
    ComplexityTheory.IsPolyTime (fun x => !(L x)) := by
  rcases h with ⟨M⟩
  exact ⟨{ M with
    outputAlphabet := M.outputAlphabet.trans .boolNot
    outputsFun a := by
      simpa [BitstringEncoding.toEncoding] using M.outputsFun a }⟩

theorem efficient_diagonal_stays_in_P (decodedEval : ComplexityTheory.DecisionProblem)
    (h : ComplexityTheory.IsPolyTime decodedEval) :
    (fun x => !(decodedEval x)) ∈ ComplexityTheory.P := by
  exact polytime_not h

#print axioms code_card
#print axioms input_card
#print axioms code_card_gt_inputs
#print axioms no_full_code_index
#print axioms missed_code
#print axioms counting_budget_at_least_input_length
#print axioms no_full_index_at_counting_budget
#print axioms poly_eval_le
#print axioms trace_exceeds_every_polynomial
#print axioms no_uniform_trace_polynomial
#print axioms polynomial_reencoding_does_not_fix_traces
#print axioms padded_budget_upper_bound
#print axioms polytime_not
#print axioms efficient_diagonal_stays_in_P

end OMA.PNPCountingPaddingAudit
