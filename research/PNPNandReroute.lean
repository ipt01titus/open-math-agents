import PNPNandMemory

/-!
Adaptive continuations under a semantic bound on repeated probes.
The support of a continuation is allowed to change when a fresh bit is flipped.
-/
namespace NandReroute
open Finset
open NandMemory (Trace Supplies)

variable {I S : Type*}

/-- Two completed executions from the same state reach the same terminal
state if their input tables agree on the probes common to both executions. -/
theorem terminal_eq {ask : S → Option I} {step : S → Bool → S}
    {s t u : S} {a b : List (I × Bool)} {x y : I → Bool}
    (ha : Trace ask step s a t) (hb : Trace ask step s b u)
    (ht : ask t = none) (hu : ask u = none) (hx : Supplies x a) (hy : Supplies y b)
    (agree : ∀ i ∈ a.map Prod.fst, i ∈ b.map Prod.fst → x i = y i) : t = u := by
  induction ha generalizing b with
  | nil =>
    cases hb with
    | nil => rfl
    | cons h _ => simp [ht] at h
  | @cons s t i c w hi _ ih =>
    cases hb with
    | nil => simp [hu] at hi
    | @cons _ _ j d v hj hv =>
      have he := Option.some.inj (hi.symm.trans hj)
      subst j
      have hc : x i = c := hx (i,c) (by simp)
      have hd : y i = d := hy (i,d) (by simp)
      have hcd : c = d := hc.symm.trans ((agree i (by simp) (by simp)).trans hd)
      clear hd
      subst d
      refine ih hv ht (fun p hp => hx p (List.mem_cons_of_mem _ hp))
        (fun p hp => hy p (List.mem_cons_of_mem _ hp)) ?_
      intro j hw hv'
      exact agree j (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ hw)
        (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ hv')

variable [DecidableEq I]

/-- Intersection agreement for the actual supports of adaptive traces. -/
theorem common_from_traces (ask : S → Option I) (step : S → Bool → S) (start : S)
    (readout : S → Bool) (run : (I → Bool) → List (I × Bool)) (last : (I → Bool) → S)
    (exec : ∀ x, Trace ask step start (run x) (last x))
    (halt : ∀ x, ask (last x) = none) (real : ∀ x, Supplies x (run x))
    (x y : I → Bool)
    (agree : ∀ i ∈ ((run x).map Prod.fst).toFinset,
      i ∈ ((run y).map Prod.fst).toFinset → x i = y i) :
    readout (last x) = readout (last y) := by
  apply congrArg readout
  refine terminal_eq (exec x) (exec y) (halt x) (halt y) (real x) (real y) ?_
  simpa only [List.mem_toFinset] using agree

/-- Use x on its prefix support P, with y supplying all remaining bits. -/
def mix (P : Finset I) (x y : I → Bool) : I → Bool :=
  fun i => if i ∈ P then x i else y i

/-- Suppose the actual continuation of the mixture touches at most r
distinct addresses from the first prefix. For the second prefix Q, allow
arbitrary edits of up to r fresh positions. A common prefix address can
only cause trouble after strictly fewer than r edits. -/
theorem reroute (supp : (I → Bool) → Finset I) (answer : (I → Bool) → Bool)
    (common : ∀ v w, (∀ i ∈ supp v, i ∈ supp w → v i = w i) → answer v = answer w)
    (P Q : Finset I) (x y : I → Bool) (r : ℕ)
    (budget : (supp (mix P x y) ∩ P).card ≤ r)
    (robust : ∀ (D : Finset I), Disjoint D Q → D.card ≤ r →
      ∀ w : I → Bool, (∀ i, i ∉ D → w i = y i) → answer w = true)
    (tag : ∀ (D : Finset I), Disjoint D Q → D.card < r →
      ∀ w : I → Bool, (∀ i, i ∉ D → w i = y i) →
      ∀ i ∈ supp w, i ∈ P → i ∈ Q → x i = y i) :
    answer (mix P x y) = true := by
  let z := mix P x y
  let B := supp z ∩ P
  let D := B.filter (fun i => i ∉ Q ∧ x i ≠ y i)
  let w := mix D x y
  have sub : D ⊆ B := filter_subset _ _
  have small := (card_le_card sub).trans budget
  have away : Disjoint D Q := disjoint_left.mpr fun _ h => (mem_filter.mp h).2.1
  have edit (i : I) (hi : i ∉ D) : w i = y i := by simp [w, mix, hi]
  refine (common z w ?_).trans (robust D away small w edit)
  intro i hi hwi
  by_cases hp : i ∈ P
  · have hb : i ∈ B := mem_inter.mpr ⟨hi,hp⟩
    by_cases hq : i ∈ Q
    · have hnot : i ∉ D := fun h => (mem_filter.mp h).2.1 hq
      have proper : D ⊂ B := ⟨sub, fun rev => hnot (rev hb)⟩
      have lt := lt_of_lt_of_le (card_lt_card proper) budget
      have eq := tag D away lt w edit i hwi hp hq
      simpa only [z, mix, if_pos hp, edit i hnot] using eq
    · by_cases eq : x i = y i
      · simp [w, z, mix, eq]
      · have hd : i ∈ D := mem_filter.mpr ⟨hb,hq,eq⟩
        simp [w, z, mix, hp, hd]
  · have hd : i ∉ D := fun h => hp (mem_inter.mp (sub h)).2
    simp [w, z, mix, hp, hd]

/-- At one repeat, only the unedited continuation of y needs a tag. -/
theorem reroute_one (supp : (I → Bool) → Finset I) (answer : (I → Bool) → Bool)
    (common : ∀ v w, (∀ i ∈ supp v, i ∈ supp w → v i = w i) → answer v = answer w)
    (P Q : Finset I) (x y : I → Bool)
    (budget : (supp (mix P x y) ∩ P).card ≤ 1)
    (robust : ∀ (D : Finset I), Disjoint D Q → D.card ≤ 1 →
      ∀ w : I → Bool, (∀ i, i ∉ D → w i = y i) → answer w = true)
    (tag : ∀ i ∈ supp y, i ∈ P → i ∈ Q → x i = y i) :
    answer (mix P x y) = true := by
  refine reroute supp answer common P Q x y 1 budget robust ?_
  intro D _ hd w edit
  have he : D = ∅ := card_eq_zero.mp (by omega)
  have hw : w = y := funext fun i => edit i (by simp [he])
  subst w
  exact tag

end NandReroute
