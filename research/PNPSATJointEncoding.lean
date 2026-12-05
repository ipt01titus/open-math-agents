import PNPSATProjection

/-! # The cost of rewriting all external rows of a copy-based SAT reduction

With one anchoring row per visible variable containing its own variable,
the raw maximum deficiency is exactly the deficiency of the auxiliary
parts of the external rows. A uniform certificate on copy variables pulls
back to a certificate of no greater size on the original variables.
-/
namespace OMA.SATFeedback.Joint
open Finset Deficiency Projection

variable {X Z I : Type} [DecidableEq X] [DecidableEq Z]
def merge (P : Finset (Lit X)) (Q : Finset (Lit Z)) : Finset (Lit (X ⊕ Z)) :=
  (P.image fun l => (Sum.inl l.1,l.2)) ∪ (Q.image fun l => (Sum.inr l.1,l.2))

theorem merge_passes (P : Finset (Lit X)) (Q : Finset (Lit Z)) (x : Word X) (z : Word Z) :
    passes (merge P Q) (Sum.elim x z) ↔ passes P x ∨ passes Q z := by
  constructor
  · rintro ⟨l,hl,hit⟩
    rcases mem_union.mp hl with hp|hq
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
      exact Or.inl ⟨u,hu,hit⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
      exact Or.inr ⟨u,hu,hit⟩
  · rintro (⟨u,hu,hit⟩|⟨u,hu,hit⟩)
    · exact ⟨_,mem_union_left _ (mem_image.mpr ⟨u,hu,rfl⟩),hit⟩
    · exact ⟨_,mem_union_right _ (mem_image.mpr ⟨u,hu,rfl⟩),hit⟩

def anchored (G : Family X X) (P : Family X I) (Q : Family Z I) :
    Family (X ⊕ Z) (X ⊕ I)
  | .inl v => merge (G v) ∅
  | .inr i => merge (P i) (Q i)

private theorem left_name (P : Finset (Lit X)) (Q : Finset (Lit Z)) (v : X) :
    Sum.inl v ∈ names (merge P Q) ↔ v ∈ names P := by
  simp [names,merge]
private theorem right_name (P : Finset (Lit X)) (Q : Finset (Lit Z)) (v : Z) :
    Sum.inr v ∈ names (merge P Q) ↔ v ∈ names Q := by
  simp [names,merge]

theorem anchored_neighbors (G : Family X X) (P : Family X I) (Q : Family Z I)
    (A : Finset (X ⊕ I)) :
    neighbors (anchored G P Q) A =
      (neighbors G A.toLeft ∪ neighbors P A.toRight).disjSum (neighbors Q A.toRight) := by
  ext v
  rcases v with v|v
  · simp only [neighbors,mem_biUnion,inl_mem_disjSum,mem_union,mem_toLeft,mem_toRight]
    constructor
    · rintro ⟨i,hi,mem⟩
      rcases i with x|i
      · exact Or.inl ⟨x,hi,(left_name _ _ _).mp mem⟩
      · exact Or.inr ⟨i,hi,(left_name _ _ _).mp mem⟩
    · rintro (⟨x,hx,mem⟩|⟨i,hi,mem⟩)
      · exact ⟨.inl x,hx,(left_name _ _ _).mpr mem⟩
      · exact ⟨.inr i,hi,(left_name _ _ _).mpr mem⟩
  · simp only [neighbors,mem_biUnion,inr_mem_disjSum,mem_toRight]
    constructor
    · rintro ⟨i,hi,mem⟩
      rcases i with x|i
      · have absurd := (right_name _ _ _).mp mem
        simp [names] at absurd
      · exact ⟨i,hi,(right_name _ _ _).mp mem⟩
    · rintro ⟨i,hi,mem⟩
      exact ⟨.inr i,hi,(right_name _ _ _).mpr mem⟩

section Deficit
variable [Fintype X] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Every cycle link contains its source variable. This more general hypothesis
suffices; no disjointness between the visible supports of external rows is needed. -/
theorem anchored_deficit (G : Family X X) (P : Family X I) (Q : Family Z I)
    (own : ∀ v, v ∈ names (G v)) : deficit (anchored G P Q) = deficit Q := by
  apply le_antisymm
  · apply (deficit_le_iff _ _).mpr
    intro A
    have incl : A.toLeft ⊆ neighbors G A.toLeft ∪ neighbors P A.toRight :=
      fun x hx => mem_union_left _ (mem_biUnion.mpr ⟨x,hx,own x⟩)
    have h := card_le_card incl
    have z := (deficit_le_iff Q _).mp (le_refl _) A.toRight
    have split := card_toLeft_add_card_toRight (u:=A)
    rw [anchored_neighbors,card_disjSum]
    omega
  · apply (deficit_le_iff _ _).mpr
    intro B
    have h := (deficit_le_iff (anchored G P Q) _).mp (le_refl _) (univ.disjSum B)
    rw [anchored_neighbors] at h
    simp only [toLeft_disjSum,toRight_disjSum,card_disjSum,card_univ] at h
    have lim := card_le_card (subset_univ (neighbors G univ ∪ neighbors P B))
    rw [card_univ] at lim
    omega

/-- Only the behavior on consistent copies is prescribed. Entirely different
rows, arbitrary witnesses, signs and behavior on inconsistent copies are allowed. -/
theorem faithful_lower {V : Type} [DecidableEq V] (name : X → V)
    (R : Word V → Prop) (G : Family X X) (P : Family X I) (Q : Family Z I)
    (own : ∀ v, v ∈ names (G v))
    (faithful : ∀ a, R a ↔ acceptsInput P Q (a ∘ name))
    (a : Word V) (yes : R a) (c : ℕ)
    (need : ∀ C : Finset V, (∀ a', (∀ v ∈ C, a' v = a v) → R a') → c ≤ C.card) :
    c ≤ deficit (anchored G P Q) := by
  classical
  obtain ⟨C,B,y,cost,cert⟩ := uniform_certificate P Q (a ∘ name) ((faithful a).mp yes)
  have size := need (C.image name) (by
    intro a' agree
    apply (faithful a').mpr
    exact ⟨y,cert (a' ∘ name) (fun v hv => agree _ (mem_image_of_mem name hv))⟩)
  have noclones : (C.image name).card ≤ C.card := card_image_le
  have lower := subset_lower Q B
  unfold excess at cost
  rw [anchored_deficit _ _ _ own]
  omega

end Deficit

section GeneralWiring
variable {K V : Type} [DecidableEq V] [Fintype X] [Fintype K] [DecidableEq K]
variable [Fintype I] [DecidableEq I]

def coupled (left : Family X K) (leftAux : Family Z K)
    (right : Family X I) (rightAux : Family Z I) : Family (X ⊕ Z) (K ⊕ I)
  | .inl i => merge (left i) (leftAux i)
  | .inr j => merge (right j) (rightAux j)

omit [DecidableEq K] [DecidableEq I] in
/-- Two row sets may use overlapping auxiliary names. Their union has at most
the sum of their auxiliary neighborhoods plus the visible variables. -/
private theorem two_witness_bound (L : Family X K) (LA : Family Z K)
    (P : Family X I) (Q : Family Z I) (A : Finset K) (B : Finset I)
    (isol : (Fintype.card X : ℤ) ≤ excess LA A) (c : ℕ) (need : (c : ℤ) ≤ excess Q B) :
    c ≤ deficit (coupled L LA P Q) := by
  classical
  have sub : neighbors (coupled L LA P Q) (A.disjSum B) ⊆
      (univ : Finset X).disjSum (neighbors LA A ∪ neighbors Q B) := by
    intro v hv
    rcases v with x|z
    · simp
    · obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hv
      apply inr_mem_disjSum.mpr
      rcases i with i|j
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,inl_mem_disjSum.mp hi,(right_name _ _ _).mp mem⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨j,inr_mem_disjSum.mp hi,(right_name _ _ _).mp mem⟩)
  have hc := card_le_card sub
  have unions := card_union_le (neighbors LA A) (neighbors Q B)
  have raw := subset_lower (coupled L LA P Q) (A.disjSum B)
  simp only [card_disjSum,card_univ] at hc raw
  unfold excess at isol need
  omega

omit [DecidableEq I] in
/-- A gadget with an isolated projected model protects the full auxiliary
deficiency of any other row family, even when auxiliary names overlap. -/
theorem arbitrary_wiring_aux_bound (L : Family X K) (LA : Family Z K)
    (P : Family X I) (Q : Family Z I) (w : Word X) (wok : acceptsInput L LA w)
    (locked : ∀ x, ¬ acceptsInput L LA (Projection.flip w x)) :
    deficit Q ≤ deficit (coupled L LA P Q) := by
  classical
  obtain ⟨A,hw⟩ := isolated_projection_witness L LA w univ wok (fun x _ => locked x)
  rw [card_univ] at hw
  apply (deficit_le_iff _ _).mpr
  intro B
  by_cases pos : (neighbors Q B).card ≤ B.card
  · have h := two_witness_bound L LA P Q A B hw (B.card-(neighbors Q B).card)
      (by unfold excess; omega)
    omega
  · omega

/-- Arbitrary existential implementations of the equality wiring are allowed.
The external rows, considered on their own, must implement the stated predicate
on consistent copies. A single isolated accepted word for the wiring suffices. -/
theorem arbitrary_wiring_lower (L : Family X K) (LA : Family Z K)
    (P : Family X I) (Q : Family Z I) (name : X → V) (R : Word V → Prop)
    (w : Word X) (wok : acceptsInput L LA w) (locked : ∀ x, ¬ acceptsInput L LA (Projection.flip w x))
    (faithful : ∀ a, R a ↔ acceptsInput P Q (a ∘ name)) (a : Word V) (yes : R a) (c : ℕ)
    (need : ∀ C : Finset V, (∀ a', (∀ v ∈ C, a' v=a v) → R a') → c ≤ C.card) :
    c ≤ deficit (coupled L LA P Q) := by
  classical
  obtain ⟨A,hw⟩ := isolated_projection_witness L LA w univ wok (fun x _ => locked x)
  rw [card_univ] at hw
  obtain ⟨C,B,y,cost,cert⟩ := uniform_certificate P Q (a ∘ name) ((faithful a).mp yes)
  have size := need (C.image name) (fun a' ok => (faithful a').mpr
    ⟨y,cert (a' ∘ name) (fun v hv => ok _ (mem_image_of_mem name hv))⟩)
  have ic : (C.image name).card ≤ C.card := card_image_le
  exact two_witness_bound L LA P Q A B hw c (by omega)

end GeneralWiring

def oneTrue {V : Type} (s : Finset V) (a : Word V) : Prop :=
  ∃ x ∈ s, a x = true ∧ ∀ y ∈ s, a y = true → y=x

private theorem flip_breaks {V : Type} [DecidableEq V] {s : Finset V} {v : V}
    (hv : v ∈ s) (a : Word V) (ok : oneTrue s a) : ¬ oneTrue s (Projection.flip a v) := by
  obtain ⟨x,hx,hot,only⟩ := ok
  rintro ⟨y,hy,hot',only'⟩
  by_cases eq : v=x
  · subst x
    by_cases yy : y=v
    · subst y; simp [Projection.flip,hot] at hot'
    · have h : a y=true := by simpa [Projection.flip,yy] using hot'
      exact yy (only y hy h)
  · have cold : a v=false := by
      cases h : a v with
      | false => rfl
      | true => exact (eq (only v hv h)).elim
    have vhot : Projection.flip a v v=true := by simp [Projection.flip,cold]
    have xhot : Projection.flip a v x=true := by simp [Projection.flip,Ne.symm eq,hot]
    exact eq ((only' v hv vhot).trans (only' x hx xhot).symm)

/-- In an exact-one system every occurring variable is essential at every model.
The lower bound holds for every simultaneous faithful rewriting behind the anchors. -/
theorem exact_one_lower {V J : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [Fintype I] [DecidableEq I] (blocks : J → Finset V)
    (occurs : ∀ v, ∃ j, v ∈ blocks j) (name : X → V)
    (G : Family X X) (P : Family X I) (Q : Family Z I)
    (own : ∀ v, v ∈ names (G v))
    (faithful : ∀ a, (∀ j, oneTrue (blocks j) a) ↔ acceptsInput P Q (a ∘ name))
    (a : Word V) (yes : ∀ j, oneTrue (blocks j) a) :
    Fintype.card V ≤ deficit (anchored G P Q) := by
  apply faithful_lower name _ G P Q own faithful a yes
  intro C cert
  have full : C=univ := by
    apply eq_univ_of_forall
    intro v
    by_contra miss
    obtain ⟨j,hj⟩ := occurs v
    apply flip_breaks hj a (yes j)
    exact cert (Projection.flip a v) (fun u hu => by
      have ne : u ≠ v := fun eq => miss (eq ▸ hu)
      simp [Projection.flip,ne]) j
  simp [full]

#print axioms merge_passes
#print axioms anchored_neighbors
#print axioms anchored_deficit
#print axioms faithful_lower
#print axioms exact_one_lower
#print axioms arbitrary_wiring_lower
#print axioms arbitrary_wiring_aux_bound
end OMA.SATFeedback.Joint
