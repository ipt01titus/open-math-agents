import FormalConjecturesForMathlib.Computability.Complexity
import Mathlib

/-!
# Exact inversion as an alternative conditional route

Known logical bridges around the R4 encoding. The existence of a hard function
is not proved. The P=NP-to-inversion implication is an explicit theorem argument;
it is not a new axiom or a result proved by this file. No P versus NP solution.
-/

namespace OMA.PNPInversionRoute

open ComplexityTheory Turing

abbrev Word := List Bool
abbrev Args := ℕ × Word × Word

def encode (p : Args) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some

def PolyFunction (f : Word → Word) : Prop := Nonempty (TM2ComputableInPolyTime id id f)
def PolyInverse (I : Args → Word) : Prop := Nonempty (TM2ComputableInPolyTime encode id I)

def CorrectAt (f : Word → Word) (I : Args → Word) (n : ℕ) (x : Fin n → Bool) : Prop :=
  f (I (n, f (List.ofFn x), [])) = f (List.ofFn x)

/-- One actual-image failure per polynomial-time inverter suffices. -/
def WorstCaseHard (f : Word → Word) : Prop :=
  ∀ I : Args → Word, PolyInverse I → ∃ n : ℕ, ∃ x : Fin n → Bool, ¬ CorrectAt f I n x

def InfinitelyOftenHard (f : Word → Word) : Prop :=
  ∀ I : Args → Word, PolyInverse I → ∀ threshold : ℕ,
    ∃ n : ℕ, threshold ≤ n ∧ 0 < n ∧ ∃ x : Fin n → Bool, ¬ CorrectAt f I n x

def success (f : Word → Word) (I : Args → Word) (n r : ℕ) : ℚ :=
  ((Finset.univ.filter fun sample : (Fin n → Bool) × (Fin r → Bool) =>
    f (I (n, f (List.ofFn sample.1), List.ofFn sample.2)) = f (List.ofFn sample.1)).card : ℚ) /
      (2 : ℚ) ^ (n + r)

/-- The probability quantifiers in the catalogue's strong R4.H1, with the
 polynomial-time property of f kept separate. -/
def StrongSecurity (f : Word → Word) : Prop :=
  ∀ (I : Args → Word) (coins : Polynomial ℕ), PolyInverse I →
    ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      success f I n (coins.eval n) < 1 / (n : ℚ) ^ k

/-- The exact universal inversion implication already treated by R4.H2.
It is supplied as a hypothesis to the separation lemma below. -/
def CollapseInversion : Prop :=
  (∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) →
    ∀ f : Word → Word, PolyFunction f →
      ∃ I : Args → Word, PolyInverse I ∧ ∀ n : ℕ, ∀ x : Fin n → Bool, CorrectAt f I n x

theorem success_one_of_exact (f : Word → Word) (I : Args → Word) (n : ℕ)
    (h : ∀ x : Fin n → Bool, CorrectAt f I n x) : success f I n 0 = 1 := by
  have allSamples (z : (Fin n → Bool) × (Fin 0 → Bool)) :
      f (I (n, f (List.ofFn z.1), List.ofFn z.2)) = f (List.ofFn z.1) := by
    simpa only [CorrectAt, List.ofFn_zero] using h z.1
  unfold success
  rw [Finset.filter_true_of_mem (fun z _ => allSamples z)]
  simp

theorem strong_implies_infinitely_often (f : Word → Word) (h : StrongSecurity f) :
    InfinitelyOftenHard f := by
  classical
  intro I hI threshold
  obtain ⟨N, hN, negligible⟩ := h I 0 hI 0
  let n := max N threshold
  have hn : N ≤ n := le_max_left _ _
  have ht : threshold ≤ n := le_max_right _ _
  have hp : 0 < n := hN.trans_le hn
  refine ⟨n, ht, hp, ?_⟩
  by_contra! allCorrect
  have small : success f I n 0 < 1 := by simpa using negligible n hn
  rw [success_one_of_exact f I n allCorrect] at small
  exact (lt_irrefl (1 : ℚ)) small

theorem infinitely_often_implies_worst (f : Word → Word) (h : InfinitelyOftenHard f) :
    WorstCaseHard f := by
  intro I hI
  obtain ⟨n, _, _, x, hx⟩ := h I hI 0
  exact ⟨n, x, hx⟩

theorem strong_implies_worst (f : Word → Word) (h : StrongSecurity f) : WorstCaseHard f :=
  infinitely_often_implies_worst f (strong_implies_infinitely_often f h)

/-- Conditional only: no hard function and no new inversion theorem is
 constructed by this implication. -/
theorem separation_of_worst_case (collapse : CollapseInversion)
    (hard : ∃ f : Word → Word, PolyFunction f ∧ WorstCaseHard f) : P ≠ NP := by
  rintro same
  obtain ⟨f, hf, hardf⟩ := hard
  have decideNP (L : DecisionProblem) (hL : L ∈ NP) : IsPolyTime L := by
    change L ∈ P
    rwa [same]
  obtain ⟨I, hI, correct⟩ := collapse decideNP f hf
  obtain ⟨n, x, wrong⟩ := hardf I hI
  exact wrong (correct n x)

section TaggedVerifier

variable {X W : Type}

/-- Preserve the instance and tag it by the verifier's output. -/
def tagged (R : X → W → Bool) (p : X × W) : X × Bool := (p.1, R p.1 p.2)

theorem tagged_preimage_iff (R : X → W → Bool) (x : X) :
    (∃ p : X × W, tagged R p = (x, true)) ↔ ∃ w : W, R x w = true := by
  constructor
  · rintro ⟨⟨y, w⟩, h⟩
    simp only [tagged, Prod.mk.injEq] at h
    obtain ⟨rfl, hw⟩ := h
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨(x,w), by simp [tagged, hw]⟩

variable [DecidableEq X]

def inverseAccepts (R : X → W → Bool) (I : (X × Bool) → X × W) (x : X) : Bool :=
  decide (tagged R (I (x,true)) = (x,true))

/-- A functional witness-search bridge. Polynomial-time and encoding claims
 for a concrete R and inverter are separate obligations. -/
theorem exact_inverse_decides_existence (R : X → W → Bool) (I : (X × Bool) → X × W)
    (correct : ∀ p : X × W, tagged R (I (tagged R p)) = tagged R p) (x : X) :
    inverseAccepts R I x = true ↔ ∃ w : W, R x w = true := by
  simp only [inverseAccepts, decide_eq_true_eq]
  constructor
  · intro h
    exact (tagged_preimage_iff R x).1 ⟨I (x,true), h⟩
  · rintro ⟨w, hw⟩
    simpa only [tagged, hw] using correct (x,w)

end TaggedVerifier

#print axioms success_one_of_exact
#print axioms strong_implies_infinitely_often
#print axioms infinitely_often_implies_worst
#print axioms strong_implies_worst
#print axioms separation_of_worst_case
#print axioms tagged_preimage_iff
#print axioms exact_inverse_decides_existence

end OMA.PNPInversionRoute
