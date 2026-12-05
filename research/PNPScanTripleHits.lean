import PNPScanFibers
/-! Exact strong masks for monotone clauses on three distinct coordinates. -/
namespace ScanTripleHits
open ScanMajority ScanFibers
variable {V : Type*} [DecidableEq V]

def accept (edges : Finset (Finset V)) (x : V → Bool) :=
  ∀ e ∈ edges, ∃ v ∈ e, x v = true

private theorem local_vote (a b c : Fin 3 → Bool) :
    (∃ i, a i = true) → (∃ i, b i = true) → (∃ i, c i = true) →
    (∃ i, a i = b i ∧ a i = c i) → ∃ i, maj (a i) (b i) (c i) = true := by
  revert a b c
  decide

theorem hits_iff (edges : Finset (Finset V)) (size : ∀ e ∈ edges, e.card = 3) (s : Finset V) :
    strong (accept edges) s ↔ ∀ e ∈ edges, ∃ v ∈ e, v ∈ s := by
  classical
  rw [triple_test]
  constructor
  · intro test e he
    by_contra! hmiss
    let idx : Fin 3 ≃ ↥e := Fintype.equivOfCardEq (by simpa using (size e he).symm)
    let w (i : Fin 3) (v : V) := decide (v ∉ e ∨ v = (idx i).val)
    have yes (i : Fin 3) : accept edges (w i) := by
      intro d hd
      by_cases sub : d ⊆ e
      · have eq : d = e := Finset.eq_of_subset_of_card_le sub (by rw [size d hd, size e he])
        subst d
        exact ⟨_,(idx i).property,by simp [w]⟩
      · obtain ⟨v,hv,hn⟩ := Finset.not_subset.mp sub
        exact ⟨v,hv,by simp [w,hn]⟩
    have same (i : Fin 3) : sameOn s (w i) (w 0) := by
      intro v hv
      have hn : v ∉ e := fun h => hmiss v h hv
      simp [w,hn]
    obtain ⟨v,hv,hvote⟩ := test _ _ _ (yes 0) (yes 1) (yes 2) (same 1) (same 2) e he
    obtain ⟨j,hj⟩ := idx.surjective (⟨v,hv⟩ : ↥e)
    have eq (i : Fin 3) : v = (idx i).val ↔ j=i := by
      constructor
      · intro h
        apply idx.injective
        exact hj.trans (Subtype.ext h)
      · intro h
        subst i
        exact (congrArg Subtype.val hj).symm
    simp only [vote,w,hv,not_true_eq_false,false_or,eq] at hvote
    fin_cases j <;> simp [maj] at hvote
  · intro hit a b c ha hb hc ba ca e he
    let idx : Fin 3 ≃ ↥e := Fintype.equivOfCardEq (by simpa using (size e he).symm)
    have liftW (w : V → Bool) (hw : accept edges w) : ∃ i, w (idx i).val = true := by
      obtain ⟨v,hv,h⟩ := hw e he
      obtain ⟨i,hi⟩ := idx.surjective (⟨v,hv⟩ : ↥e)
      exact ⟨i,by simpa [hi] using h⟩
    obtain ⟨v,hv,hs⟩ := hit e he
    obtain ⟨i,hi⟩ := idx.surjective (⟨v,hv⟩ : ↥e)
    have same : ∃ i, a (idx i).val = b (idx i).val ∧ a (idx i).val = c (idx i).val :=
      ⟨i, by simpa [hi] using And.intro (ba v hs).symm (ca v hs).symm⟩
    obtain ⟨j,hj⟩ := local_vote _ _ _ (liftW a ha) (liftW b hb) (liftW c hc) same
    exact ⟨_,(idx j).property,hj⟩

#print axioms hits_iff
end ScanTripleHits
