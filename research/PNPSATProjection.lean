import PNPSATDeficiency
import Mathlib.Combinatorics.Hall.Finite

/-!
# An incidence obstruction for existential CNF encodings

For a fixed visible input, select one true visible literal per row whenever
possible. The remaining rows form a satisfiable base over auxiliary variables.
If flipping a visible bit destroys every extension, adding that bit's disjoint
group of rows to the base makes the auxiliary formula unsatisfiable. Hall's
theorem and supermodularity add up these independent obstructions.
-/

namespace OMA.SATFeedback.Projection
open Finset Deficiency
variable {Y I : Type} [DecidableEq Y] [DecidableEq I]

def excess (F : Family Y I) (A : Finset I) : ℤ :=
  (A.card : ℤ) - (neighbors F A).card

def satRows (F : Family Y I) (A : Finset I) : Prop := ∃ y, ∀ i ∈ A, passes (F i) y

private theorem nb_union (F : Family Y I) (A B : Finset I) :
    neighbors F (A ∪ B) = neighbors F A ∪ neighbors F B := by
  simp [neighbors,union_biUnion]

omit [DecidableEq I] in
private theorem nb_mono (F : Family Y I) {A B : Finset I} (h : A ⊆ B) :
    neighbors F A ⊆ neighbors F B := by
  rintro v hv
  obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨i,h hi,mem⟩

theorem excess_supermodular (F : Family Y I) (A B : Finset I) :
    excess F A + excess F B ≤ excess F (A ∪ B) + excess F (A ∩ B) := by
  have sub : neighbors F (A ∩ B) ⊆ neighbors F A ∩ neighbors F B :=
    subset_inter (nb_mono F inter_subset_left) (nb_mono F inter_subset_right)
  have h := card_le_card sub
  have r := card_union_add_card_inter A B
  have n := card_union_add_card_inter (neighbors F A) (neighbors F B)
  unfold excess
  rw [nb_union]
  omega

/-- If A attains the largest excess of any subset of B, satisfying A suffices
for B. Hall matches all remaining rows to names outside the support of A. -/
theorem extend_maximizer (F : Family Y I) (A B : Finset I) (inc : A ⊆ B)
    (maxi : ∀ T ⊆ B, excess F T ≤ excess F A) (good : satRows F A) : satRows F B := by
  classical
  let R := B \ A
  let av := neighbors F A
  let choices := fun i : ↥R => names (F i.val) \ av
  have hall (U : Finset ↥R) : U.card ≤ (U.biUnion choices).card := by
    let T := U.image Subtype.val
    have rsub : T ⊆ R := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact j.property
    have dis : Disjoint A T := by
      apply disjoint_left.mpr
      intro i ha ht
      exact (mem_sdiff.mp (rsub ht)).2 ha
    have sub : A ∪ T ⊆ B := union_subset inc (rsub.trans sdiff_subset)
    have mx := maxi (A ∪ T) sub
    have nt : U.biUnion choices = neighbors F T \ av := by
      ext v
      simp [neighbors,T,choices]
      grind
    have tcard : T.card = U.card := card_image_of_injective U Subtype.val_injective
    have vc := card_sdiff_add_card (neighbors F T) av
    rw [union_comm] at vc
    unfold excess at mx
    rw [nb_union,card_union_of_disjoint dis,tcard] at mx
    rw [nt]
    change (neighbors F T \ av).card + (neighbors F A).card =
      (neighbors F A ∪ neighbors F T).card at vc
    omega
  obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  have fit : fits (fun i : ↥R => F i.val) f := by
    refine ⟨inj,?_⟩
    intro i
    obtain ⟨⟨v,b⟩,hl,eq⟩ := mem_image.mp (mem_sdiff.mp (mem i)).1
    exact ⟨b,eq ▸ hl⟩
  let z := fromMatching (fun i : ↥R => F i.val) f
  obtain ⟨y,hy⟩ := good
  refine ⟨fun v => if v ∈ av then y v else z v,?_⟩
  intro i hi
  by_cases ia : i ∈ A
  · obtain ⟨l,hl,hit⟩ := hy i ia
    have loc : l.1 ∈ av := mem_biUnion.mpr ⟨i,ia,mem_image.mpr ⟨l,hl,rfl⟩⟩
    exact ⟨l,hl,by simpa [holds,loc] using hit⟩
  · let j : ↥R := ⟨i,mem_sdiff.mpr ⟨hi,ia⟩⟩
    have outside := (mem_sdiff.mp (mem j)).2
    by_cases pos : (f j,true) ∈ F i
    · refine ⟨(f j,true),pos,?_⟩
      simp [holds,outside,z,fromMatching,show ∃ k : ↥R, f k = f j ∧ (f j,true) ∈ F k.val from ⟨j,rfl,pos⟩]
    · obtain ⟨b,hb⟩ := fit.2 j
      have neg : b=false := by cases b <;> simp_all [j]
      subst b
      have no : ¬ ∃ k : ↥R, f k = f j ∧ (f j,true) ∈ F k.val := by
        rintro ⟨k,eq,hk⟩
        have same : k = j := inj eq
        rw [same] at hk
        exact pos hk
      exact ⟨(f j,false),hb,by simp [holds,outside,z,fromMatching,no]⟩

section Blocks
variable {X : Type} [DecidableEq X] [Fintype I]

def batch (tag : I → Option X) (D : Finset X) : Finset I :=
  univ.filter (fun i => tag i = none ∨ ∃ x ∈ D, tag i = some x)

omit [DecidableEq I] in
private theorem batch_mono (tag : I → Option X) {D E : Finset X} (h : D ⊆ E) :
    batch tag D ⊆ batch tag E := by
  intro i hi
  simp only [batch,mem_filter,mem_univ,true_and] at hi ⊢
  exact hi.imp_right fun ⟨x,hx,eq⟩ => ⟨x,h hx,eq⟩

/-- Disjoint groups which each destroy a satisfiable base force additive
auxiliary deficiency, even if the unsatisfiable cores share base rows. -/
theorem independent_obstructions (F : Family Y I) (tag : I → Option X) (D : Finset X)
    (baseSat : satRows F (batch tag ∅))
    (blocked : ∀ x ∈ D, ¬ satRows F (batch tag {x})) :
    ∃ B ⊆ batch tag D, (D.card : ℤ) ≤ excess F B := by
  classical
  let base := batch tag ∅
  obtain ⟨A,hA,hmax⟩ := base.powerset.exists_max_image (excess F) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have subA : A ⊆ base := mem_powerset.mp hA
  have nonneg : 0 ≤ excess F A := by
    have h := hmax ∅ (by simp)
    simpa [excess,neighbors] using h
  have good : satRows F A := by
    obtain ⟨y,hy⟩ := baseSat
    exact ⟨y,fun i hi => hy i (subA hi)⟩
  have step (x) (hx : x ∈ D) :
      ∃ T ⊆ batch tag {x}, excess F A < excess F T := by
    by_contra! h
    exact blocked x hx (extend_maximizer F A _ (subA.trans (batch_mono tag (empty_subset _))) h good)
  have build (E : Finset X) (subE : E ⊆ D) :
      ∃ B ⊆ batch tag E, excess F A + E.card ≤ excess F B := by
    induction E using Finset.induction_on with
    | empty => exact ⟨A,subA,by simp⟩
    | @insert x E fresh ih =>
      have xe := subE (mem_insert_self _ _)
      obtain ⟨B,hB,bnd⟩ := ih ((subset_insert _ _).trans subE)
      obtain ⟨T,hT,inc⟩ := step x xe
      have both : B ∩ T ⊆ base := by
        intro i hi
        have hb := hB (mem_inter.mp hi).1
        have ht := hT (mem_inter.mp hi).2
        simp [batch] at hb ht
        simp [base,batch]
        grind
      have inter := hmax (B ∩ T) (mem_powerset.mpr both)
      have join := excess_supermodular F B T
      refine ⟨B ∪ T,union_subset (hB.trans (batch_mono tag (subset_insert _ _)))
        (hT.trans (batch_mono tag (singleton_subset_iff.mpr (mem_insert_self _ _)))),?_⟩
      rw [card_insert_of_notMem fresh]
      omega
  obtain ⟨B,sub,bound⟩ := build D Subset.rfl
  exact ⟨B,sub,by omega⟩

end Blocks
section Encoding
variable {X J : Type} [DecidableEq X] [Fintype X] [Fintype I] [Fintype J]

/-- G has visible and auxiliary literals in each row; acceptance projects
existentially over all auxiliary assignments. -/
def acceptsInput (P : Family X I) (Q : Family Y I) (a : Word X) : Prop :=
  ∃ y, ∀ i, passes (P i) a ∨ passes (Q i) y

def flip (a : Word X) (x : X) : Word X := Function.update a x (!(a x))

noncomputable def chosen (P : Family X I) (a : Word X) (i : I) : Option X := by
  classical
  exact if h : ∃ v, (v,a v) ∈ P i then some h.choose else none

omit [DecidableEq I] [Fintype I] in
private theorem chosen_none (P : Family X I) (a : Word X) (i : I)
    (e : chosen P a i = none) : ¬ passes (P i) a := by
  classical
  rintro ⟨⟨v,b⟩,mem,hit⟩
  have eq : a v = b := hit
  have ex : ∃ x, (x,a x) ∈ P i := ⟨v,eq.symm ▸ mem⟩
  simp [chosen,ex] at e

omit [DecidableEq I] [Fintype I] in
private theorem chosen_mem (P : Family X I) (a : Word X) (i : I) (v : X)
    (e : chosen P a i = some v) : (v,a v) ∈ P i := by
  classical
  unfold chosen at e
  split at e
  next h => exact (Option.some.inj e) ▸ h.choose_spec
  next => contradiction

theorem isolated_projection_witness (P : Family X I) (Q : Family Y I) (a : Word X)
    (D : Finset X) (yes : acceptsInput P Q a)
    (no : ∀ x ∈ D, ¬ acceptsInput P Q (flip a x)) :
    ∃ B : Finset I, (D.card : ℤ) ≤ excess Q B := by
  classical
  let tag := chosen P a
  have baseSat : satRows Q (batch tag ∅) := by
    obtain ⟨y,hy⟩ := yes
    refine ⟨y,fun i hi => (hy i).resolve_left (chosen_none P a i ?_)⟩
    simpa [batch,tag] using hi
  have blocked (x : X) (hx : x ∈ D) : ¬ satRows Q (batch tag {x}) := by
    rintro ⟨y,hy⟩
    apply no x hx
    refine ⟨y,?_⟩
    intro i
    by_cases inside : i ∈ batch tag {x}
    · exact Or.inr (hy i inside)
    · cases e : tag i with
      | none => exact (inside (by simp [batch,e])).elim
      | some v =>
        have different : v ≠ x := by
          rintro rfl
          exact inside (by simp [batch,e])
        exact Or.inl ⟨(v,a v),chosen_mem P a i v e,by simp [holds,flip,different]⟩
  obtain ⟨B,_,bound⟩ := independent_obstructions Q tag D baseSat blocked
  exact ⟨B,bound⟩

/-- For every inclusion-maximal satisfiable row set, its excluded labels are
bounded by the unsigned deficiency of the complete family. -/
theorem maximal_sat_omissions (Q : Family Y I) (A : Finset I) (sat : satRows Q A)
    (maxi : ∀ i ∉ A, ¬ satRows Q (insert i A)) :
    ∃ B : Finset I, (((univ \ A).card : ℕ) : ℤ) ≤ excess Q B := by
  classical
  let tag := fun i : I => if i ∈ A then none else some i
  have base : batch tag ∅ = A := by ext i; simp [batch,tag]
  have add (i : I) : batch tag {i} = insert i A := by
    ext j
    by_cases hj : j ∈ A
    · simp [batch,tag,hj]
    · simp [batch,tag,hj]
  have blocked (i : I) (hi : i ∈ univ \ A) : ¬ satRows Q (batch tag {i}) := by
    have na := (mem_sdiff.mp hi).2
    rw [add i]
    exact maxi i na
  obtain ⟨B,_,bound⟩ := independent_obstructions Q tag (univ \ A) (base ▸ sat) blocked
  exact ⟨B,bound⟩

omit [Fintype X] in
/-- Every accepting visible input belongs to a subcube with one fixed auxiliary
witness on the whole subcube. Its codimension is bounded by the excess of
one set of auxiliary rows, regardless of how many extensions exist. -/
theorem uniform_certificate (P : Family X I) (Q : Family Y I) (a : Word X)
    (yes : acceptsInput P Q a) :
    ∃ (C : Finset X) (B : Finset I) (y : Word Y), (C.card : ℤ) ≤ excess Q B ∧
      ∀ a' : Word X, (∀ v ∈ C, a' v = a v) → ∀ i, passes (P i) a' ∨ passes (Q i) y := by
  classical
  let H := univ.filter (fun i => ¬ passes (P i) a)
  have satH : satRows Q H := by
    obtain ⟨y,hy⟩ := yes
    exact ⟨y,fun i hi => (hy i).resolve_left (mem_filter.mp hi).2⟩
  let choices := (univ : Finset (Finset I)).filter (fun A => H ⊆ A ∧ satRows Q A)
  have hex : H ∈ choices := mem_filter.mpr ⟨mem_univ _,Subset.rfl,satH⟩
  obtain ⟨A,hA,hmax⟩ := choices.exists_max_image Finset.card ⟨H,hex⟩
  obtain ⟨sub,good⟩ := (mem_filter.mp hA).2
  have maxi (i) (hi : i ∉ A) : ¬ satRows Q (insert i A) := by
    intro larger
    have h := hmax (insert i A) (mem_filter.mpr
      ⟨mem_univ _,sub.trans (subset_insert _ _),larger⟩)
    simp [hi] at h
  obtain ⟨B,bnd⟩ := maximal_sat_omissions Q A good maxi
  obtain ⟨y,hy⟩ := good
  let R := (univ : Finset I) \ A
  have visible (i : ↥R) : passes (P i.val) a := by
    by_contra fail
    exact (mem_sdiff.mp i.property).2 (sub (mem_filter.mpr ⟨mem_univ _,fail⟩))
  choose lit mem hit using visible
  let C := (univ : Finset ↥R).image (fun i => (lit i).1)
  have size : C.card ≤ R.card := by
    simpa [C] using (card_image_le (s:=(univ : Finset ↥R)) (f:=fun i => (lit i).1))
  refine ⟨C,B,y,by change ((R.card : ℕ) : ℤ) ≤ excess Q B at bnd; omega,?_⟩
  intro a' agree i
  by_cases hi : i ∈ A
  · exact Or.inr (hy i hi)
  · let j : ↥R := ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
    have loc : (lit j).1 ∈ C := mem_image.mpr ⟨j,mem_univ _,rfl⟩
    exact Or.inl ⟨lit j,mem j,(agree _ loc).trans (hit j)⟩

def joinRows (P : Family X I) (Q : Family Y I) (E : Family X J) :
    Family (X ⊕ Y) (I ⊕ J)
  | .inl i => ((P i).image fun l => (Sum.inl l.1,l.2)) ∪
               ((Q i).image fun l => (Sum.inr l.1,l.2))
  | .inr j => (E j).image fun l => (Sum.inl l.1,l.2)

omit [DecidableEq I] in
private theorem join_witness_bound (P : Family X I) (Q : Family Y I) (E : Family X J)
    (B : Finset I) (c : ℕ) (hB : (c : ℤ) ≤ excess Q B) :
    Fintype.card J + c ≤ deficit (joinRows P Q E) + Fintype.card X := by
  classical
  let A := B.disjSum (univ : Finset J)
  have incl : neighbors (joinRows P Q E) A ⊆ (univ : Finset X).disjSum (neighbors Q B) := by
    intro v hv
    obtain ⟨i,hi,l,hl,rfl⟩ := (show ∃ i ∈ A, ∃ l ∈ joinRows P Q E i, l.1 = v by
      simpa [neighbors,names] using hv)
    rcases i with i|j
    · rcases mem_union.mp hl with hp|hq
      · obtain ⟨u,_,rfl⟩ := mem_image.mp hp
        simp
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
        have bi : i ∈ B := by simpa [A] using hi
        exact inr_mem_disjSum.mpr (mem_biUnion.mpr ⟨i,bi,mem_image.mpr ⟨u,hu,rfl⟩⟩)
    · obtain ⟨u,_,rfl⟩ := mem_image.mp hl
      simp
  have hc := card_le_card incl
  have low := subset_lower (joinRows P Q E) A
  simp only [A,card_disjSum,card_univ] at hc low
  unfold excess at hB
  omega

/-- With t visible coordinates, d blocked individual flips, and m additional
visible-only rows, the raw labelled maximum deficiency is at least m-(t-d).
The auxiliary witnesses need not be unique, bounded in number, or isolated. -/
theorem projection_barrier (P : Family X I) (Q : Family Y I) (E : Family X J)
    (a : Word X) (D : Finset X) (yes : acceptsInput P Q a)
    (no : ∀ x ∈ D, ¬ acceptsInput P Q (flip a x)) :
    Fintype.card J + D.card ≤ deficit (joinRows P Q E) + Fintype.card X := by
  classical
  obtain ⟨B,hB⟩ := isolated_projection_witness P Q a D yes no
  exact join_witness_bound P Q E B D.card hB

/-- The extra visible-only rows give a lower bound even for a visible relation
whose accepted inputs may have accepted one-bit neighbors. Here c is any
lower bound on the number of bits needed to certify this particular input. -/
theorem certificate_barrier (P : Family X I) (Q : Family Y I) (E : Family X J)
    (a : Word X) (yes : acceptsInput P Q a) (c : ℕ)
    (need : ∀ C : Finset X, (∀ a', (∀ v ∈ C, a' v = a v) → acceptsInput P Q a') →
      c ≤ C.card) :
    Fintype.card J + c ≤ deficit (joinRows P Q E) + Fintype.card X := by
  obtain ⟨C,B,y,bnd,all⟩ := uniform_certificate P Q a yes
  have size := need C (fun a' ok => ⟨y,all a' ok⟩)
  have h := join_witness_bound P Q E B C.card bnd
  omega

theorem isolated_input_barrier (P : Family X I) (Q : Family Y I) (E : Family X J)
    (a : Word X) (yes : acceptsInput P Q a) (no : ∀ x, ¬ acceptsInput P Q (flip a x)) :
    Fintype.card J ≤ deficit (joinRows P Q E) := by
  have h := projection_barrier P Q E a univ yes (fun x _ => no x)
  simpa using h

/-- Retaining the gadget and L visible-only clauses as distinct rows inside
a larger formula forces deficiency at least L, whatever other rows are added. -/
theorem retained_visible_rows {R : Type} [Fintype R] (P : Family X I) (Q : Family Y I)
    (E : Family X J) (F : Family (X ⊕ Y) R) (e : (I ⊕ J) ↪ R)
    (keep : ∀ i, F (e i) = joinRows P Q E i) (a : Word X)
    (yes : acceptsInput P Q a) (no : ∀ x, ¬ acceptsInput P Q (flip a x)) :
    Fintype.card J ≤ deficit F := by
  have bound := deficit_reindex F e
  rw [show (fun i => F (e i)) = joinRows P Q E from funext keep] at bound
  exact (isolated_input_barrier P Q E a yes no).trans bound

/-- At the all-zero input of the at-most-one relation every single flip is
allowed. A certificate still needs all but one bit. This applies to every
existential encoding of the relation, not just its pairwise CNF. -/
theorem at_most_one_barrier (P : Family X I) (Q : Family Y I) (E : Family X J)
    (enc : ∀ a : Word X, acceptsInput P Q a ↔
      ∀ u v, a u = true → a v = true → u = v) :
    Fintype.card J ≤ deficit (joinRows P Q E) + 1 := by
  classical
  let a : Word X := fun _ => false
  have yes : acceptsInput P Q a := (enc a).mpr (by simp [a])
  have need (C : Finset X)
      (cert : ∀ w : Word X, (∀ v ∈ C, w v = a v) → acceptsInput P Q w) :
      Fintype.card X - 1 ≤ C.card := by
    by_contra! small
    have hc := card_sdiff_add_card_eq_card (subset_univ C)
    rw [card_univ] at hc
    have two : 1 < (univ \ C).card := by omega
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp two
    let w : Word X := fun x => decide (x = u ∨ x = v)
    have agree (x) (hx : x ∈ C) : w x = a x := by
      have uout := (mem_sdiff.mp hu).2
      have vout := (mem_sdiff.mp hv).2
      simp [w,a,show x ≠ u from fun eq => uout (eq ▸ hx),
        show x ≠ v from fun eq => vout (eq ▸ hx)]
    exact ne ((enc w).mp (cert w agree) u v (by simp [w]) (by simp [w]))
  have h := certificate_barrier P Q E a yes _ need
  omega

end Encoding

#print axioms excess_supermodular
#print axioms extend_maximizer
#print axioms independent_obstructions
#print axioms isolated_projection_witness
#print axioms maximal_sat_omissions
#print axioms uniform_certificate
#print axioms certificate_barrier
#print axioms projection_barrier
#print axioms isolated_input_barrier
#print axioms retained_visible_rows
#print axioms at_most_one_barrier

end OMA.SATFeedback.Projection
