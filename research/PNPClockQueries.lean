import Mathlib

/-! Coverage bounds for adaptive batch-query certification of an all-zero table.
The decision tree is fixed after fixing the proposed witness and the random seed. -/
namespace ClockQueries

universe u v
variable {I : Type u} [DecidableEq I]

theorem diagonal_disagreement {X J : Type*} (input : J → X) (machine : J → X → Bool)
    (answer : X → Bool) (h : ∀ j, answer (input j) = !(machine j (input j))) (j : J) :
    ∃ x, answer x ≠ machine j x := by
  refine ⟨input j, ?_⟩
  rw [h]
  cases machine j (input j) <;> decide

inductive Tree (I : Type u) where
  | leaf (accept : Bool)
  | ask (batch : Finset I) (next : (I → Bool) → Tree I)

def reply (s : Finset I) (f : I → Bool) (i : I) := if i ∈ s then f i else false

def run (f : I → Bool) : Tree I → Bool
  | .leaf b => b
  | .ask s next => run f (next (reply s f))

def seen (f : I → Bool) : Tree I → Finset I
  | .leaf _ => ∅
  | .ask s next => s ∪ seen f (next (reply s f))

theorem locality (f g : I → Bool) (t : Tree I)
    (h : ∀ i ∈ seen f t, f i = g i) : run f t = run g t := by
  induction t with
  | leaf b => rfl
  | ask s next ih =>
    have eqr : reply s f = reply s g := by
      funext i
      by_cases hi : i ∈ s
      · simp [reply, hi, h i (Finset.mem_union_left _ hi)]
      · simp [reply, hi]
    simp only [run]
    rw [← eqr]
    exact ih _ (fun i hi => h i (Finset.mem_union_right _ hi))

def zero : I → Bool := fun _ => false
def spike (p : I) : I → Bool := fun i => decide (i = p)

theorem missed_spike (p : I) (t : Tree I) (h : p ∉ seen zero t) :
    run zero t = run (spike p) t := by
  apply locality
  intro i hi
  have hn : i ≠ p := fun e => h (e ▸ hi)
  simp [zero, spike, hn]

theorem perfect_coverage [Fintype I] (t : Tree I) (h0 : run zero t = true)
    (h1 : ∀ p : I, run (spike p) t = false) : seen zero t = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro p
  by_contra hp
  have hh := missed_spike p t hp
  simp [h0, h1] at hh

/-- Only the coordinates visited on zero-table accepting runs contribute to coverage. -/
theorem seed_coverage [Fintype I] {R : Type v} [DecidableEq R]
    (good : Finset R) (hit : R → Finset I) (bad : I → Finset R) (s k : ℕ)
    (hmiss : ∀ i r, r ∈ good → i ∉ hit r → r ∈ bad i)
    (hs : ∀ i, (bad i).card ≤ s) (hk : ∀ r ∈ good, (hit r).card ≤ k) :
    Fintype.card I * good.card ≤ Fintype.card I * s + good.card * k := by
  classical
  have hi (i : I) : good.card ≤ s + ∑ r ∈ good, (if i ∈ hit r then 1 else 0 : ℕ) := by
    have sub : good.filter (fun r => i ∉ hit r) ⊆ bad i := by
      intro r hr
      exact hmiss i r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2
    have bound := (Finset.card_le_card sub).trans (hs i)
    have part := Finset.card_filter_add_card_filter_not (s := good) (p := fun r => i ∈ hit r)
    rw [← Finset.card_filter]
    omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hi i)
  have heq : (∑ i : I, ∑ r ∈ good, (if i ∈ hit r then 1 else 0 : ℕ)) =
      ∑ r ∈ good, (hit r).card := by
    rw [Finset.sum_comm]
    simp
  rw [Finset.sum_add_distrib, heq] at hsum
  have total := Finset.sum_le_sum hk
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum total
  omega

theorem randomized_coverage [Fintype I] {R : Type v} [Fintype R] [DecidableEq R]
    (t : R → Tree I) (s k : ℕ)
    (hs : ∀ i : I, (Finset.univ.filter (fun r => run (spike i) (t r) = true)).card ≤ s)
    (hk : ∀ r, run zero (t r) = true → (seen zero (t r)).card ≤ k) :
    let a := (Finset.univ.filter (fun r => run zero (t r) = true)).card
    Fintype.card I * a ≤ Fintype.card I * s + a * k := by
  apply seed_coverage _ (fun r => seen zero (t r))
    (fun i => Finset.univ.filter (fun r => run (spike i) (t r) = true)) s k
  · intro i r hr hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [← missed_spike i (t r) hm]
    exact hr
  · exact hs
  · intro r hr
    exact hk r (Finset.mem_filter.mp hr).2

#print axioms diagonal_disagreement
#print axioms locality
#print axioms perfect_coverage
#print axioms randomized_coverage
end ClockQueries
