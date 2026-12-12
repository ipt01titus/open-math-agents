import Parent
import RCSevenData

/-!
Seven base graphs for the degree-two branch of R(3,8).
The hypothesis 'Certificates' is a finite condition, not an axiom.
It is evaluated separately by two external searches.
-/
namespace TwoContacts
open SimpleGraph Finset RamseyCensus
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

abbrev X := Fin 17
abbrev L := Fin 7
abbrev Rows := L → Finset X

def Stable (g : Code) (S : Finset X) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → edge g i j = false

def Avoids (T : Rows) (J : Finset L) (S : Finset X) : Prop :=
  ∀ i ∈ J, Disjoint (T i) S

def Good (g : Code) (T : Rows) : Prop :=
  ∀ (J : Finset L) (S : Finset X), Stable g S → Avoids T J S → J.card + S.card ≤ 7

def cut (T : Rows) (U : Finset X) (A : Finset L) : Rows :=
  fun i => if i ∈ A then T i \ U else T i

/-- U consists of contacts of one neighbour a of the root y in the base.
A indexes the rows containing a. Delete U from those rows, since a row
is independent. In addition to the basic test we may append y to S
when all rows in J contain a, and a when none do and S avoids U. -/
def Feasible (g : Code) (T : Rows) (U : Finset X) (A : Finset L) : Prop :=
  Stable g U ∧ Good g (cut T U A) ∧
  ∀ (J : Finset L) (S : Finset X), Stable g S → Avoids (cut T U A) J S →
    (J ⊆ A ∨ (Disjoint J A ∧ Disjoint S U)) → J.card + S.card ≤ 6

def NoPair (g : Code) : Prop :=
  ∀ T : Rows, (∀ i, Maximal (Stable g) (T i)) → Good g T →
  ∀ (U W : Finset X) (A B : Finset L), Feasible g T U A → Feasible g T W B →
    ∃ S : Finset X, Stable g S ∧ S.card = 5 ∧ Disjoint S U ∧ Disjoint S W

def Certificates : Prop := ∀ j : Fin seven.size, NoPair seven[j]

section
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {D : SimpleGraph V} [DecidableRel D.Adj] {y : V} {M : I → Finset V}
  {g : Code} {e : X ↪ V} {q : L ≃ I}

def Limit (D : SimpleGraph V) (M : I → Finset V) : Prop :=
  ∀ (J : Finset I) (S : Finset V), Dᶜ.IsClique S →
    (∀ i ∈ J, Disjoint (M i) S) → J.card + S.card ≤ 7

def traceRows (M : I → Finset V) (q : L ≃ I) (e : X ↪ V) : Rows :=
  fun i => univ.filter (fun v => e v ∈ M (q i))

def contacts (D : SimpleGraph V) [DecidableRel D.Adj] (e : X ↪ V) (a : V) : Finset X :=
  univ.filter (fun i => D.Adj a (e i))
def contains (M : I → Finset V) (q : L ≃ I) (a : V) : Finset L :=
  univ.filter (fun i => a ∈ M (q i))

def Labels (D : SimpleGraph V) (e : X ↪ V) (g : Code) : Prop :=
  ∀ i j, D.Adj (e i) (e j) ↔ edge g i j = true

lemma mapped (lab : Labels D e g) {S : Finset X} (st : Stable g S) :
    Dᶜ.IsClique (S.map e) := by
  intro u hu v hv ne
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
  refine ⟨ne,fun h => ?_⟩
  exact Bool.noConfusion ((st i hi j hj (fun p => ne (congrArg e p))).symm.trans ((lab i j).mp h))

lemma misses {T : Rows} {J : Finset L} {S : Finset X}
    (sub : ∀ i, traceRows M q e i ⊆ T i) (av : Avoids T J S) :
    ∀ a ∈ J.map q.toEmbedding, Disjoint (M a) (S.map e) := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  apply Finset.disjoint_left.mpr
  intro v hv h
  obtain ⟨x,hx,rfl⟩ := mem_map.mp h
  exact Finset.disjoint_left.mp (av i hi) (sub i (mem_filter.mpr ⟨mem_univ _,hv⟩)) hx

lemma good_of_subset {T : Rows} (lab : Labels D e g) (lim : Limit D M)
    (sub : ∀ i, traceRows M q e i ⊆ T i) : Good g T := by
  intro J S st av
  have h := lim _ _ (mapped lab st) (misses sub av)
  simpa only [card_map] using h

lemma append_one {T : Rows} (lab : Labels D e g) (lim : Limit D M)
    (sub : ∀ i, traceRows M q e i ⊆ T i) {J : Finset L} {S : Finset X}
    (st : Stable g S) (av : Avoids T J S) (a : V)
    (apart : ∀ v ∈ S, Dᶜ.Adj a (e v)) (absent : ∀ i ∈ J, a ∉ M (q i)) :
    J.card + S.card ≤ 6 := by
  have bigger : Dᶜ.IsNClique (S.card+1) (insert a (S.map e)) := by
    have cl : Dᶜ.IsNClique S.card (S.map e) := ⟨mapped lab st,card_map _⟩
    apply cl.insert
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    exact apart v hv
  have h := lim (J.map q.toEmbedding) _ bigger.1 (by
    intro w hw
    apply Finset.disjoint_left.mpr
    intro z hz hmem
    rcases mem_insert.mp hmem with rfl | inS
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
      exact absent i hi hz
    · exact Finset.disjoint_left.mp (misses sub av w hw) hz inS)
  rw [card_map,bigger.card_eq] at h
  omega

lemma outside (base : ∀ i, Dᶜ.Adj y (e i)) {a : V} (ha : D.Adj y a) {S : Finset X}
    (dis : Disjoint S (contacts D e a)) (i : X) (hi : i ∈ S) : Dᶜ.Adj a (e i) := by
  exact ⟨fun h => (base i).2 (h ▸ ha),fun h =>
    Finset.disjoint_left.mp dis hi (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

lemma one_contact {T : Rows} (lab : Labels D e g) (base : ∀ i, Dᶜ.Adj y (e i))
    (lim : Limit D M) (tri : D.CliqueFree 3)
    (ind : ∀ i, Dᶜ.IsClique (M i)) (sub : ∀ i, traceRows M q e i ⊆ T i)
    {a : V} (ha : D.Adj y a) : Feasible g T (contacts D e a) (contains M q a) := by
  have small : ∀ i, traceRows M q e i ⊆ cut T (contacts D e a) (contains M q a) i := by
    intro i v hv
    unfold cut
    split
    · next incl =>
        refine mem_sdiff.mpr ⟨sub i hv,fun bad => ?_⟩
        have h : D.Adj a (e v) := (mem_filter.mp bad).2
        exact (ind (q i) (mem_filter.mp incl).2 (mem_filter.mp hv).2 h.ne).2 h
    · exact sub i hv
  refine ⟨?_,good_of_subset lab lim small,?_⟩
  · intro i hi j hj ne
    apply Bool.eq_false_iff.mpr
    intro b
    exact D.isIndepSet_neighborSet_of_triangleFree tri a (mem_filter.mp hi).2
      (mem_filter.mp hj).2 (e.injective.ne ne) ((lab i j).mpr b)
  · intro J S st av cond
    rcases cond with incl | ⟨dis,sep⟩
    · refine append_one lab lim small st av y (fun i _ => base i) ?_
      intro i hi hy
      exact (ind (q i) hy (mem_filter.mp (incl hi)).2 ha.ne).2 ha
    · refine append_one lab lim small st av a (outside base ha sep) ?_
      intro i hi h
      exact Finset.disjoint_left.mp dis hi (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem exclude {a b : V} (ha : D.Adj y a) (hb : D.Adj y b) (ab : a ≠ b)
    (lab : Labels D e g) (base : ∀ i, Dᶜ.Adj y (e i))
    (lim : Limit D M) (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (ind : ∀ i, Dᶜ.IsClique (M i)) (q' : L ≃ I) (cert : NoPair g) : False := by
  have st (i : L) : Stable g (traceRows M q' e i) := by
    intro x hx z hz ne
    apply Bool.eq_false_iff.mpr
    intro bit
    exact (ind (q' i) (mem_filter.mp hx).2 (mem_filter.mp hz).2
      (e.injective.ne ne)).2 ((lab x z).mpr bit)
  choose T sub mx using fun i => Finite.exists_le_maximal (p := Stable g) (st i)
  have ext := good_of_subset lab lim sub
  have fa := one_contact lab base lim tri ind sub ha
  have fb := one_contact lab base lim tri ind sub hb
  obtain ⟨S,hs,sz,da,db⟩ := cert T mx ext _ _ _ _ fa fb
  have cl : Dᶜ.IsNClique 5 (S.map e) := ⟨mapped lab hs,(card_map _).trans sz⟩
  have addA : Dᶜ.IsNClique 6 (insert a (S.map e)) := by
    apply cl.insert
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    exact outside base ha da i hi
  apply free _ (addA.insert (a := b) ?_)
  intro z hz
  rcases mem_insert.mp hz with rfl | inS
  · exact ⟨ab.symm,D.isIndepSet_neighborSet_of_triangleFree tri y hb ha ab.symm⟩
  · obtain ⟨i,hi,rfl⟩ := mem_map.mp inS
    exact outside base hb db i hi
end

theorem degree_two_of_census (complete : Complete 6 17 seven) (cert : Certificates) : H1 := by
  intro V I fv dv fi di D dec y M _ num tri free _ _ deg _ _ seed maximal _ _
  classical
  by_contra fail
  have lim : Limit D M := by
    intro J S stable miss
    by_contra! h
    exact fail ⟨J,S,stable,miss,h⟩
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set V)
  let f := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans seed.1)).symm
  let G := K.comap f
  let inc : G ↪g K := SimpleGraph.Embedding.comap f.toEmbedding K
  have gt := CliqueFree.comap inc.isContained seed.2.1
  have gf := CliqueFree.comap (SimpleGraph.Embedding.complEquiv inc).isContained seed.2.2.1
  obtain ⟨j,p,eq⟩ := complete G gt gf
  let e : X ↪ V := (p.toEmbedding.trans f.toEmbedding).trans (Function.Embedding.subtype (· ∈ B))
  have lab : Labels D e seven[j] := fun i k => eq i k
  have base (i : X) : Dᶜ.Adj y (e i) := (Dᶜ.mem_neighborFinset ..).mp (f (p i)).property
  have two : (D.neighborFinset y).card = 2 := deg
  obtain ⟨a,b,ab,ns⟩ := card_eq_two.mp two
  have ha : D.Adj y a := (D.mem_neighborFinset ..).mp (by simp [ns])
  have hb : D.Adj y b := (D.mem_neighborFinset ..).mp (by simp [ns])
  exact exclude ha hb ab lab base lim tri free (fun i => (maximal i).1)
    (Fintype.equivFinOfCardEq num).symm (cert j)

#print axioms degree_two_of_census
end TwoContacts

