import FormalConjecturesForMathlib.Computability.BitstringEncoding
import Mathlib

/-!
# A lower bound on the actual FinTM2 time of every R2 bit update

Input and output stacks may coincide. Alphabet equivalences may differ.
The step and iteration inductions adapt the Apache-2.0 stack-growth arguments
in ComplexityTheory.P_ne_NP.R2.H2 by @NotoriousPyro, building on
@stochastic-parrot-ftw and contributors.
-/
namespace NandStepTime
open BitstringEncoding Turing Computability StateTransition

noncomputable def charge {α : Type} (x y : Option α) (n : ℕ) : ℕ := by
  classical
  exact if x = y then 0 else n - 5

/-- Count symbols above the last five if positions 2 and 5 from the bottom
(zero based) differ. A pop can decrease this quantity by at most one. -/
noncomputable def potential {α : Type} (s : List α) : ℕ :=
  charge s.reverse[2]? s.reverse[5]? s.length

lemma potential_cons {α : Type} (a : α) (s : List α) :
    potential s ≤ potential (a :: s) ∧ potential (a :: s) ≤ potential s + 1 := by
  by_cases h : 5 < s.length
  · have h2 : 2 < s.reverse.length := by simpa using (show 2 < s.length by omega)
    have h5 : 5 < s.reverse.length := by simpa using h
    simp only [potential, List.length_cons, List.reverse_cons,
      List.getElem?_append_left h2, List.getElem?_append_left h5]
    unfold charge
    split <;> omega
  · simp only [potential, List.length_cons, charge]
    split_ifs <;> omega

lemma potential_tail {α : Type} (s : List α) : potential s ≤ potential s.tail + 1 := by
  cases s with
  | nil => simp
  | cons a t => exact (potential_cons a t).2

lemma in_cons (x : Bool) (s : List Bool) (b : Bool) :
    bitEncode (x :: s, b) =
      true :: true :: true :: x :: true :: false :: bitEncode (s,b) := rfl

lemma out_cons (x : Bool) (s : List Bool) :
    bitEncode (x :: s) = true :: x :: false :: bitEncode s := rfl

lemma in_len (s : List Bool) (b : Bool) :
    (bitEncode (s,b)).length = 6 * s.length + 2 := by
  induction s with
  | nil => rfl
  | cons a t ih => simp only [in_cons, List.length_cons, ih]; omega

lemma out_len (s : List Bool) : (bitEncode s).length = 3 * s.length := by
  induction s with
  | nil => rfl
  | cons a t ih => simp only [out_cons, List.length_cons, ih]; omega

lemma reverse_in (s : List Bool) (b : Bool) :
    (bitEncode (s,b)).reverse =
      b :: false :: s.reverse.flatMap (fun x => [false,true,x,true,true,true]) := by
  induction s with
  | nil => rfl
  | cons a t ih => simp [in_cons, ih]

lemma reverse_out (s : List Bool) :
    (bitEncode s).reverse = s.reverse.flatMap (fun x => [false,x,true]) := by
  induction s with
  | nil => rfl
  | cons a t ih => simp [out_cons, ih]

lemma input_potential {α : Type} (e : α ≃ Bool) (s : List Bool) (b : Bool) :
    6 * s.length ≤ potential ((bitEncode (s,b)).map e.invFun) + 3 := by
  have hl := List.length_reverse (as := s)
  simp only [potential, List.length_map, in_len, ← List.map_reverse, reverse_in]
  cases h : s.reverse with
  | nil => rw [h] at hl; simp at hl; omega
  | cons x t => simp [charge]; omega

lemma output_potential {α : Type} (e : Bool → α) (s : List Bool) :
    potential ((bitEncode s).map e) = 0 := by
  have hl := List.length_reverse (as := s)
  simp only [potential, List.length_map, out_len, ← List.map_reverse, reverse_out]
  cases h : s.reverse with
  | nil => rw [h] at hl; simp at hl; unfold charge; split <;> omega
  | cons x t =>
    cases t with
    | nil => rw [h] at hl; simp at hl; unfold charge; split <;> omega
    | cons y ys => simp [charge]

/-- A finite upper bound on the number of pops in a single statement. -/
def stmtPops {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPops q
  | .peek _ _ q => stmtPops q
  | .pop _ _ q => stmtPops q + 1
  | .load _ q => stmtPops q
  | .branch _ q₁ q₂ => max (stmtPops q₁) (stmtPops q₂)
  | .goto _ => 0
  | .halt => 0

def maxPops (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l => stmtPops (tm.m l)

lemma stepAux_potential {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    potential (S j) ≤ potential ((TM2.stepAux q v S).stk j) + stmtPops q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, stmtPops]
    refine le_trans ?_ (ih _ _)
    by_cases h : j = k
    · subst j
      rw [Function.update_self]
      exact (potential_cons _ _).1
    · rw [Function.update_of_ne h]
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtPops, ← Nat.add_assoc]
    refine le_trans ?_ (Nat.add_le_add_right (ih _ _) 1)
    by_cases h : j = k
    · subst j
      rw [Function.update_self]
      exact potential_tail _
    · rw [Function.update_of_ne h]; omega
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPops]
    cases f v
    · exact (ih₂ _ _).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ _ _).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [TM2.stepAux, stmtPops]
  | halt => simp [TM2.stepAux, stmtPops]

lemma step_potential (tm : FinTM2) {c d : tm.Cfg} (h : tm.step c = some d) (j : tm.K) :
    potential (c.stk j) ≤ potential (d.stk j) + maxPops tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    cases Option.some.inj h
    refine (stepAux_potential (tm.m l) v S j).trans ?_
    let _ := tm.ΛFin
    have : stmtPops (tm.m l) ≤ maxPops tm :=
      Finset.le_sup (f := fun l => stmtPops (tm.m l)) (Finset.mem_univ l)
    exact Nat.add_le_add_left this _

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma iterate_potential (tm : FinTM2) (n : ℕ) :
    ∀ (c d : tm.Cfg), (flip bind tm.step)^[n] (some c) = some d →
      ∀ j, potential (c.stk j) ≤ potential (d.stk j) + maxPops tm * n := by
  induction n with
  | zero =>
    intro c d h j
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    intro c d h j
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some d at h
    cases hc : tm.step c with
    | none => rw [hc, iterate_none] at h; exact absurd h (by simp)
    | some c' =>
      rw [hc] at h
      have h1 := ih c' d h j
      have h2 := step_potential tm hc j
      rw [Nat.mul_succ]
      omega

lemma halt_potential (tm : FinTM2) (s : List Bool) (e : Bool → tm.Γ tm.k₁) (j : tm.K) :
    potential ((haltList tm ((bitEncode s).map e)).stk j) = 0 := by
  by_cases h : j = tm.k₁
  · subst j
    simpa [haltList] using output_potential e s
  · simp [haltList, h, potential, charge]

/-- Every actual update execution pays a cost linear in its incoming state.
This uses the exact encoding and the number of machine transitions, with
no correctness assumption concerning the language recognized. -/
theorem update_steps {step : List Bool × Bool → List Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode step) (s : List Bool) (b : Bool) :
    6 * s.length ≤ maxPops M.tm * (M.outputsFun (s,b)).steps + 3 := by
  have h := iterate_potential M.tm _ _ (haltList M.tm
    ((bitEncode (step (s,b))).map M.outputAlphabet.invFun))
    (M.outputsFun (s,b)).evals_in_steps M.tm.k₀
  rw [halt_potential, zero_add] at h
  simp only [initList] at h
  exact (input_potential M.inputAlphabet s b).trans (Nat.add_le_add_right h 3)

/-- Cost of the update calls only, in the order of the R2 fold. -/
def updateCost {step : List Bool × Bool → List Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode step) (s : List Bool) (x : List Bool) : ℕ :=
  ∑ i : Fin x.length, (M.outputsFun
    ((x.take i.val).foldl (fun u b => step (u,b)) s, x[i])).steps

/-- Charge only the selected pre-update states, for example the interior cuts. -/
theorem sum_update_steps {step : List Bool × Bool → List Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode step) (s x : List Bool)
    (J : Finset (Fin x.length)) :
    6 * (∑ i ∈ J, ((x.take i.val).foldl (fun u b => step (u,b)) s).length) ≤
      maxPops M.tm * updateCost M s x + 3 * J.card := by
  let cost := fun i : Fin x.length => (M.outputsFun
    ((x.take i.val).foldl (fun u b => step (u,b)) s, x[i])).steps
  have hc : ∑ i ∈ J, cost i ≤ updateCost M s x :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ J, (maxPops M.tm * cost i + 3) :=
      Finset.sum_le_sum (fun i _ => update_steps M _ x[i])
    _ = maxPops M.tm * (∑ i ∈ J, cost i) + 3 * J.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm J.card]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _

open Polynomial

/- The following stack growth bounds adapt the Apache-2.0 R2.H2
proof credited above. We use them just for the last, full-table state. -/
/-- Number of pushes in a statement: an upper bound on how much one step grows any stack. -/
def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushes q + 1
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((TM2.stepAux q v S).stk j).length ≤ (S j).length + stmtPushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp; omega
    · rw [Function.update_of_ne h]; omega
  | peek k f q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | pop k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h]
  | load a q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases f v
    · exact (ih₂ _ _).trans (by omega)
    · exact (ih₁ _ _).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

/-- The largest number of pushes of any statement of the machine. -/
def maxPushes (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l => stmtPushes (tm.m l)

lemma step_stk_length (tm : FinTM2) {c d : tm.Cfg} (h : tm.step c = some d) (j : tm.K) :
    (d.stk j).length ≤ (c.stk j).length + maxPushes tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    cases Option.some.inj h
    refine (stepAux_stk_length _ _ _ _).trans ?_
    let _ := tm.ΛFin
    have : stmtPushes (tm.m l) ≤ maxPushes tm :=
      Finset.le_sup (f := fun l => stmtPushes (tm.m l)) (Finset.mem_univ l)
    exact Nat.add_le_add_left this _

lemma iterate_stk_length (tm : FinTM2) (n : ℕ) :
    ∀ (c d : tm.Cfg), (flip bind tm.step)^[n] (some c) = some d →
      ∀ j, (d.stk j).length ≤ (c.stk j).length + maxPushes tm * n := by
  induction n with
  | zero =>
    intro c d h j
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | succ n ih =>
    intro c d h j
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some d at h
    cases hc : tm.step c with
    | none => rw [hc, iterate_none] at h; exact absurd h (by simp)
    | some c' =>
      rw [hc] at h
      have h1 := ih c' d h j
      have h2 := step_stk_length tm hc j
      rw [Nat.mul_succ]; omega

lemma initList_stk_length (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length ≤ s.length := by
  simp only [initList]
  split
  · rename_i h
    subst h
    rfl
  · simp

lemma haltList_stk_k₁ (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]


/-- Even the final state is bounded by the cost of the last real call. -/
theorem next_state_steps {step : List Bool × Bool → List Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode step) (s : List Bool) (b : Bool) :
    (step (s,b)).length ≤
      (maxPops M.tm + maxPushes M.tm) * (M.outputsFun (s,b)).steps + 5 := by
  have h := iterate_stk_length M.tm _ _ (haltList M.tm
    ((bitEncode (step (s,b))).map M.outputAlphabet.invFun))
    (M.outputsFun (s,b)).evals_in_steps M.tm.k₁
  rw [haltList_stk_k₁, List.length_map, out_len] at h
  have hi := initList_stk_length M.tm ((bitEncode (s,b)).map M.inputAlphabet.invFun) M.tm.k₁
  rw [List.length_map, in_len] at hi
  have hp := update_steps M s b
  rw [add_mul]
  omega

lemma pow_majorant (p : Polynomial ℕ) : ∃ k : ℕ, ∀ n : ℕ, p.eval n ≤ (n + 1)^k + k := by
  have B : ∃ c d : ℕ, ∀ n : ℕ, p.eval n ≤ c * (n + 1)^d := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a,u,hu⟩ := hp
      obtain ⟨b,v,hv⟩ := hq
      refine ⟨a+b, u+v, fun n => ?_⟩
      rw [eval_add, add_mul]
      exact Nat.add_le_add
        ((hu n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
        ((hv n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
    | monomial d c =>
      refine ⟨c, d, fun n => ?_⟩
      rw [eval_monomial]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨c,d,h⟩ := B
  refine ⟨c+d, fun n => (h n).trans ?_⟩
  by_cases hn : n = 0
  · subst n
    simp
    omega
  · have hc : c ≤ (n+1)^c :=
      (Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left (by omega) _)
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ hc).trans (Nat.le_add_right _ _)

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

def stateAfter (init : List Bool → List Bool) (step : List Bool × Bool → List Bool)
    (n : ℕ) (x : List Bool) : List Bool :=
  x.foldl (fun u b => step (u,b)) (init (List.replicate n false))

/-- For any fixed polynomial-time implementation of step, the precise R2
state bound on *all* prefixes is equivalent to a polynomial bound in n
on the actual update steps on *proper* prefixes. No extra update after
the full table is required. Initialization and readout time are excluded,
and no running-time assumption on the function init is used here. -/
theorem time_iff_state {step : List Bool × Bool → List Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode step) (init : List Bool → List Bool) :
    (∃ k : ℕ, ∀ (n : ℕ) (x : List Bool), x.length ≤ 2 ^ n →
      (stateAfter init step n x).length ≤ (n+1)^k + k) ↔
    (∃ d : ℕ, ∀ (n : ℕ) (x : List Bool), x.length < 2 ^ n →
      ∀ b : Bool, (M.outputsFun (stateAfter init step n x,b)).steps ≤ (n+1)^d + d) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨d,hd⟩ := pow_majorant (M.time.comp (C 6 * ((X+1)^k + C k) + C 2))
    refine ⟨d, fun n x hx b => ?_⟩
    refine (M.outputsFun _).steps_le_m.trans (le_trans ?_ (hd n))
    rw [eval_comp]
    apply eval_mono
    rw [in_len]
    simpa only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one] using
      Nat.add_le_add_right (Nat.mul_le_mul_left 6 (hk n x hx.le)) 2
  · rintro ⟨d,hd⟩
    let A := maxPops M.tm + maxPushes M.tm
    obtain ⟨k,hk⟩ := pow_majorant (C A * ((X+1)^d + C d) + C 5)
    refine ⟨k, fun n x hx => le_trans ?_ (hk n)⟩
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
    by_cases hlt : x.length < 2 ^ n
    · have h := (update_steps M (stateAfter init step n x) false).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hd n x hlt false)) 3)
      have ha : maxPops M.tm * ((n+1)^d + d) ≤ A * ((n+1)^d + d) :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      omega
    · have hn : x.reverse ≠ [] := by
        intro he
        have h0 := congrArg List.length he
        simp only [List.length_reverse, List.length_nil] at h0
        have : 0 < 2^n := by positivity
        omega
      obtain ⟨b,t,ht⟩ := List.exists_cons_of_ne_nil hn
      have he : x = t.reverse ++ [b] := by simpa using congrArg List.reverse ht
      have hp : t.reverse.length < 2^n := by
        rw [he, List.length_append, List.length_singleton] at hx
        omega
      have h := (next_state_steps M (stateAfter init step n t.reverse) b).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left A (hd n t.reverse hp b)) 5)
      rw [he]
      simpa only [stateAfter, List.foldl_append, List.foldl_cons, List.foldl_nil] using h

end NandStepTime
