import Mathlib
/-! Exact budget transformations for replacing edges by paths of length three and
padding the graph's edge constraints with private third coordinates. -/
namespace ScanCoverCost
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (left right : E → V)
def cover (x : Finset V) := ∀ e, left e ∈ x ∨ right e ∈ x
def subcover (x : Finset V) (a b : Finset E) :=
  ∀ e, (left e ∈ x ∨ e ∈ a) ∧ (e ∈ a ∨ e ∈ b) ∧ (e ∈ b ∨ right e ∈ x)

omit [DecidableEq E] [Fintype E] in
theorem repair (x : Finset V) (d : Finset E)
    (h : ∀ e, left e ∈ x ∨ right e ∈ x ∨ e ∈ d) :
    ∃ y, cover left right y ∧ y.card ≤ x.card + d.card := by
  refine ⟨x ∪ d.image left, ?_, ?_⟩
  · intro e
    rcases h e with h | h | h
    · exact Or.inl (Finset.mem_union_left _ h)
    · exact Or.inr (Finset.mem_union_left _ h)
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
  · exact (Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _)

theorem subdivision_budget (k : ℕ) :
    (∃ x a b, subcover left right x a b ∧ x.card+a.card+b.card ≤ Fintype.card E+k) ↔
    ∃ x, cover left right x ∧ x.card ≤ k := by
  classical
  constructor
  · rintro ⟨x,a,b,h,cap⟩
    have hu : a ∪ b = Finset.univ := Finset.eq_univ_of_forall (fun e => Finset.mem_union.mpr (h e).2.1)
    have hc := Finset.card_union_add_card_inter a b
    rw [hu,Finset.card_univ] at hc
    obtain ⟨y,hy,hcard⟩ := repair left right x (a ∩ b) (fun e => by
      obtain ⟨h1,_,h2⟩ := h e
      by_cases hl : left e ∈ x
      · exact Or.inl hl
      by_cases hr : right e ∈ x
      · exact Or.inr (Or.inl hr)
      exact Or.inr (Or.inr (Finset.mem_inter.mpr ⟨h1.resolve_left hl,h2.resolve_right hr⟩)))
    exact ⟨y,hy,by omega⟩
  · rintro ⟨x,h,hk⟩
    let a := Finset.univ.filter (fun e => right e ∈ x)
    refine ⟨x,a,aᶜ,?_,?_⟩
    · intro e
      by_cases hr : right e ∈ x
      · have ha : e ∈ a := by simp [a,hr]
        exact ⟨Or.inr ha,Or.inl ha,Or.inr hr⟩
      · have hb : e ∈ aᶜ := by simp [a,hr]
        exact ⟨Or.inl ((h e).resolve_right hr), Or.inr hb, Or.inl hb⟩
    · have hcard := Finset.card_compl_add_card a
      omega

#print axioms repair
#print axioms subdivision_budget
end ScanCoverCost
