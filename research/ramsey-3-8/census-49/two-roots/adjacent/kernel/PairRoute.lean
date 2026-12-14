import FullRows

/-! Pair-only certificates for the 36-edge boundary. The list of candidate rows
must cover every independent six. Witnesses may be any collection of independent
sixes. There is no injectivity requirement on the seven rows. -/
open Finset SimpleGraph RamseyNumbers
namespace RootCount

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def misses (P : Finset (Finset V)) (R : Finset V) : Finset (Finset V) :=
  P.filter (fun T => Disjoint R T)

omit [Fintype V] [Fintype I] in
/-- If even a single witness occurs in two masks it gives the required eight. -/
theorem masks (D : SimpleGraph V) (M : I → Finset V) (P : Finset (Finset V))
    (sound : ∀ T ∈ P, Dᶜ.IsClique T ∧ T.card = 6)
    (no : ¬ ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card)
    (i j : I) (ne : i ≠ j) :
    Disjoint (misses P (M i)) (misses P (M j)) := by
  apply Finset.disjoint_left.mpr
  intro T hi hj
  obtain ⟨ht,di⟩ := mem_filter.mp hi
  have dj := (mem_filter.mp hj).2
  obtain ⟨st,sz⟩ := sound T ht
  apply no
  refine ⟨{i,j},T,st,?_,by simp [ne,sz]⟩
  intro a ha
  rcases mem_insert.mp ha with rfl | h
  · exact di
  rw [mem_singleton.mp h]
  exact dj

/-- A finite test. Only the columns with the indicated small capacities need
to be checked. A repeated row is allowed precisely when its mask is empty
and the column bounds allow the repetition. -/
def Blocks (D : SimpleGraph V) [DecidableRel D.Adj]
    (A P : Finset (Finset V)) (k : ℕ) : Prop :=
  ∀ R : Fin 7 → Finset V, (∀ i, R i ∈ A) →
    (∀ i j, i ≠ j → Disjoint (misses P (R i)) (misses P (R j))) →
    (∀ x, 7 ≤ D.degree x + k →
      (univ.filter fun i => x ∈ R i).card + D.degree x ≤ 7) → False

theorem sound_test (D : SimpleGraph V) [DecidableRel D.Adj]
    (A P : Finset (Finset V)) (k : ℕ)
    (cover : ∀ U : Finset V, Dᶜ.IsClique U → U.card = 6 → U ∈ A)
    (sound : ∀ T ∈ P, Dᶜ.IsClique T ∧ T.card = 6)
    (test : Blocks D A P k)
    (M : I → Finset V) (num : Fintype.card I = 7)
    (st : ∀ i, Dᶜ.IsClique (M i)) (rows : ∀ i, (M i).card = 6)
    (col : ∀ x, (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) :
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card := by
  by_contra no
  let f := (Fintype.equivFinOfCardEq num).symm
  apply test (fun i => M (f i)) (fun i => cover _ (st _) (rows _))
  · exact fun i j ne => masks D M P sound no (f i) (f j) (f.injective.ne ne)
  intro x _
  have sub : (univ.filter fun i => x ∈ M (f i)).map f.toEmbedding ⊆
      univ.filter fun i => x ∈ M i := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have le := card_le_card sub
  rw [card_map] at le
  exact (Nat.add_le_add_right le _).trans (col x)

def Below36 : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → 42 ≤ D.edgeFinset.card → D.edgeFinset.card ≤ 49 →
    D.degree y = 3 → (∀ u, D.degree y ≤ D.degree u) →
    (∀ u, D.degree u = D.degree y →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 16 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card ≤ 35) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (48 ≤ D.edgeFinset.card → ∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card


def Pair36 (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V),
    Fintype.card V = 20 → D.CliqueFree 3 → Dᶜ.CliqueFree 7 → D.edgeFinset.card = 48 →
    D.degree y = 3 → (∀ u, D.degree y ≤ D.degree u) →
    (∀ u, D.degree u = D.degree y →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 16 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card = 36) →
    (∀ a b, D.degree a = 3 → D.degree b = 3 → a ≠ b →
      Disjoint (D.neighborFinset a) (D.neighborFinset b)) →
    ∃ A P : Finset (Finset V),
      (∀ U : Finset V, Dᶜ.IsClique U → U.card = 6 → U ∈ A) ∧
      (∀ T ∈ P, Dᶜ.IsClique T ∧ T.card = 6) ∧ Blocks D A P k

theorem combine_tests {k : ℕ} (small : Below36) (pairs : Pair36 k) : Three := by
  intro V I fv dv fi di D dec y M n num tri free lb ub dy mn mx seed maximal sizes column
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set V)
  have h : K.edgeFinset.card ≤ 36 := seed.2.2.2.1
  by_cases e : K.edgeFinset.card = 36
  · obtain ⟨m,_,sep⟩ := seed.2.2.2.2 e
    obtain ⟨A,P,cover,sound,test⟩ := pairs V D y n tri free m dy mn mx
      ⟨seed.1,seed.2.1,seed.2.2.1,e⟩ sep
    exact sound_test D A P k cover sound test M num (fun i => (maximal i).1)
      (sizes m.ge) (fun x => (column x).2)
  exact small V I D y M n num tri free lb ub dy mn mx
    ⟨seed.1,seed.2.1,seed.2.2.1,show K.edgeFinset.card ≤ 35 by omega⟩ maximal sizes column

theorem by_pairs {k : ℕ} (small : Below36) (pairs : Pair36 k) (four : Four) :
    classicalRamsey 3 8 = 28 := remaining (combine_tests small pairs) four

#print axioms masks
#print axioms sound_test
#print axioms combine_tests
#print axioms by_pairs
end RootCount
