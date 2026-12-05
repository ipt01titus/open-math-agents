import PNPSATFeedback
import Mathlib.Data.Finset.Sum

/-!
# Maximum deficiency in the violated-index SAT protocol

The explicit proposal algorithm is S. Szeider, JCSS 69 (2004), Theorem 4.
It returns a model or certifies unsatisfiability in single-exponential time in
the maximum deficiency. Here we verify the finite parameter transfer, not the
running time of that external algorithm. Labels are retained, even for equal
or tautological clauses. Removing such redundancies before calling the
explicit solver can only improve its parameter.
-/

namespace OMA.SATFeedback.Deficiency
open Finset
variable {V I : Type} [DecidableEq V] [Fintype I]

def neighbors (F : Family V I) (A : Finset I) : Finset V :=
  A.biUnion (fun i => names (F i))

def deficit (F : Family V I) : ℕ :=
  (univ : Finset (Finset I)).sup (fun A => A.card - (neighbors F A).card)

theorem deficit_le_iff (F : Family V I) (k : ℕ) :
    deficit F ≤ k ↔ ∀ A : Finset I, A.card ≤ (neighbors F A).card + k := by
  simp [deficit, Finset.sup_le_iff, Nat.add_comm]

theorem subset_lower (F : Family V I) (A : Finset I) :
    A.card - (neighbors F A).card ≤ deficit F :=
  Finset.le_sup (f := fun s : Finset I => s.card - (neighbors F s).card) (mem_univ A)

theorem deficit_antitone {F S : Family V I} (incl : consistent F S) :
    deficit S ≤ deficit F := by
  apply (deficit_le_iff _ _).mpr
  intro A
  have sub : neighbors F A ⊆ neighbors S A := by
    intro v hv
    obtain ⟨i,hi,l,hl,rfl⟩ := (show ∃ i ∈ A, ∃ l ∈ F i, l.1=v by
      simpa [neighbors,names] using hv)
    exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨l,incl i hl,rfl⟩⟩
  have h := (deficit_le_iff F _).mp (le_refl _) A
  exact h.trans (Nat.add_le_add_right (card_le_card sub) _)

/-- Selecting or identifying duplicate labels in a normalized solver input is
safe when one original representative is retained for each remaining row. -/
theorem deficit_reindex {J : Type} [Fintype J] (F : Family V I) (e : J ↪ I) :
    deficit (fun j => F (e j)) ≤ deficit F := by
  apply (deficit_le_iff _ _).mpr
  intro A
  have h := (deficit_le_iff F _).mp (le_refl _) (A.map e)
  have he : neighbors F (A.map e) = neighbors (fun j => F (e j)) A := by
    ext v
    simp [neighbors]
  simpa [he] using h

/-- All repeated labels of a unit family contribute exactly one excess label
per use beyond the first. The whole family attains the maximum. -/
theorem unit_deficit (h : I → Lit V) :
    deficit (unitFamily h) = Fintype.card I - (univ.image (fun i => (h i).1)).card := by
  classical
  let f := fun i => (h i).1
  have nb (A : Finset I) : neighbors (unitFamily h) A = A.image f := by
    ext v
    simp [neighbors,unitFamily,names,f,eq_comm]
  apply le_antisymm
  · apply (deficit_le_iff _ _).mpr
    intro A
    rw [nb]
    have cover : (univ : Finset I) = A ∪ (univ \ A) := by ext i; simp
    have hu : (univ.image f).card ≤ (A.image f).card + (univ \ A).card := calc
      _ = ((A.image f) ∪ ((univ \ A).image f)).card := by
        conv_lhs => rw [cover, image_union]
      _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have ht := card_sdiff_add_card_eq_card (subset_univ A)
    rw [card_univ] at ht
    change A.card ≤ (A.image f).card + (Fintype.card I - (univ.image f).card)
    omega
  · simpa only [nb,card_univ] using subset_lower (unitFamily h) univ

section Learner
variable [Fintype V] [DecidableEq I]

/-- Every legal refinement is inside the domain of the same bounded-deficiency
proposal solver. The learner supplies no hidden clauses or hidden parameter to
that solver. -/
theorem bounded_deficiency_protocol (F : Family V I) (C : Checker F) (k w : ℕ)
    (bound : deficit F ≤ k) (width : ∀ i, w ≤ (F i).card)
    (p : Family V I → Option (Word V))
    (ok : ∀ S, deficit S ≤ k → (∀ a, p S = some a → models S a) ∧
      (p S = none → ¬ hasModel S)) :
    validVerdict F (drive p C.call (Fintype.card I * (Fintype.card V+1-w)) initial) :=
  drive_correct_on C (fun S incl => ok S ((deficit_antitone incl).trans bound)) _ _
    (fun _ => subset_univ _) (width_bound F w width)

theorem bounded_unit_protocol (h : I → Lit V) (C : Checker (unitFamily h)) (k : ℕ)
    (bound : Fintype.card I - (univ.image (fun i => (h i).1)).card ≤ k)
    (p : Family V I → Option (Word V))
    (ok : ∀ S, deficit S ≤ k → (∀ a, p S = some a → models S a) ∧
      (p S = none → ¬ hasModel S)) :
    validVerdict (unitFamily h) (drive p C.call (Fintype.card I * Fintype.card V) initial) := by
  simpa using bounded_deficiency_protocol (unitFamily h) C k 1 (by rwa [unit_deficit])
    (fun i => by simp [unitFamily]) p ok
end Learner

section Reduction
variable {n m : ℕ}

private theorem selected_onto (a : Word (Fin n)) (pick : Fin m → Lit (Fin n)) :
    Function.Surjective (fun i => (select a pick i).1) := by
  rintro ⟨j,v⟩
  cases b : a v with
  | false => exact ⟨.inr (j,v),by simp [select,b]⟩
  | true =>
    obtain ⟨i,hi⟩ := (finRotate (m+1)).surjective j
    exact ⟨.inr (i,v),by simp [select,b,next,hi]⟩

theorem selected_deficiency_exact (a : Word (Fin n)) (pick : Fin m → Lit (Fin n)) :
    deficit (unitFamily (select a pick)) = m := by
  rw [unit_deficit, image_univ_of_surjective (selected_onto a pick), card_univ]
  obtain ⟨vars,rows⟩ := expansion_size n m
  rw [rows,vars]
  omega

/-- This holds even for unsatisfiable inputs or when an original clause is empty. -/
theorem expanded_deficiency_exact (F : Family (Fin n) (Fin m)) :
    deficit (expand F) = m := by
  obtain ⟨vars,rows⟩ := expansion_size n m
  apply le_antisymm
  · apply (deficit_le_iff _ _).mpr
    intro A
    have sub : A.toRight ⊆ neighbors (expand F) A := by
      rintro ⟨j,v⟩ hv
      apply mem_biUnion.mpr
      exact ⟨.inr (j,v),mem_toRight.mp hv,mem_image.mpr ⟨((j,v),false),by simp [expand],rfl⟩⟩
    have h := card_toLeft_add_card_toRight (u:=A)
    have h1 := card_le_card sub
    have h2 : A.toLeft.card ≤ m := by simpa using card_le_card (subset_univ A.toLeft)
    omega
  · have lo := subset_lower (expand F) univ
    have hi := card_le_card (subset_univ (neighbors (expand F) univ))
    rw [card_univ,vars] at hi
    rw [card_univ,rows] at lo
    omega

/-- Unroll a clocked hidden solver; requiring success only at deficiency m
is sufficient to decide the original formula with m clauses. -/
theorem exact_parameter_transfer (F : Family (Fin n) (Fin m)) (C : Checker (expand F))
    (T : Tree (Copy n m) (Row n m))
    (guarantee : ∀ h : Row n m → Lit (Copy n m), atMostTwo h →
      deficit (unitFamily h) = m → (∃ x, ∀ i, holds x (h i)) → wins h T) :
    hasModel F ↔ ∃ x, simulate C.call T = some x := by
  constructor
  · rintro ⟨a,ok⟩
    choose pick mem hit using ok
    have cert (i : Row n m) :
        select a pick i ∈ expand F i ∧ holds (liftWord a) (select a pick i) := by
      rcases i with j|⟨j,v⟩
      · exact ⟨mem_image.mpr ⟨_,mem j,rfl⟩,hit j⟩
      · cases b : a v <;> simp [select,expand,b,holds,liftWord]
    exact simulate_complete C _ (fun i => (cert i).1) T
      (guarantee _ (selected_atMostTwo a pick) (selected_deficiency_exact a pick)
        ⟨liftWord a,fun i => (cert i).2⟩)
  · rintro ⟨x,out⟩
    exact ⟨_,project_model F x (simulate_sound C T out)⟩
end Reduction

#print axioms deficit_antitone
#print axioms deficit_reindex
#print axioms unit_deficit
#print axioms bounded_deficiency_protocol
#print axioms bounded_unit_protocol
#print axioms selected_deficiency_exact
#print axioms expanded_deficiency_exact
#print axioms exact_parameter_transfer

end OMA.SATFeedback.Deficiency
