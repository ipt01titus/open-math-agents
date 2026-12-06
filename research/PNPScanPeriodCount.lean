import Mathlib

/-! Exact counting by the cosets of the sum of two period groups. -/
namespace ScanPeriodCount
variable {G : Type} [AddCommGroup G]
abbrev Stable (A : G → Prop) (U : AddSubgroup G) := ∀ u ∈ U, ∀ x, A (x+u) ↔ A x
abbrev PairOK (A B : G → Prop) (W : AddSubgroup G) :=
  {p : G × G // A p.1 ∧ B p.2 ∧ p.2 - p.1 ∈ W}
abbrev Joint (A B : G → Prop) := {x : G // A x ∧ B x}

private theorem split (U V : AddSubgroup G) (w : ↥(U ⊔ V)) :
    ∃ u ∈ U, (w:G) - u ∈ V := by
  obtain ⟨u,hu,v,hv,h⟩ := AddSubgroup.mem_sup.mp w.property
  exact ⟨u,hu,by simpa [← h] using hv⟩

noncomputable def commonEquiv (A B : G → Prop) (U V : AddSubgroup G)
    (hA : Stable A U) (hB : Stable B V) :
    PairOK A B (U ⊔ V) ≃ ↥(U ⊔ V) × Joint A B := by
  choose u hu hv using split U V
  let pair (v : ↥(U ⊔ V) × Joint A B) : PairOK A B (U ⊔ V) :=
    ⟨(v.2.val + -(u v.1), v.2.val + ((v.1:G) - u v.1)),
      (hA _ (U.neg_mem (hu v.1)) _).mpr v.2.property.1,
      (hB _ (hv v.1) _).mpr v.2.property.2, by
        change v.2.val + ((v.1:G) - u v.1) - (v.2.val + -(u v.1)) ∈ U ⊔ V
        have h : v.2.val + ((v.1:G) - u v.1) - (v.2.val + -(u v.1)) = v.1 := by abel
        rw [h]
        exact v.1.property⟩
  apply Equiv.symm
  apply Equiv.ofBijective pair
  constructor
  · rintro ⟨w,x⟩ ⟨v,y⟩ e
    have fst := congrArg (fun p : PairOK A B (U ⊔ V) => p.val.1) e
    have snd := congrArg (fun p : PairOK A B (U ⊔ V) => p.val.2) e
    change x.val + -(u w) = y.val + -(u v) at fst
    change x.val + ((w:G)-u w) = y.val + ((v:G)-u v) at snd
    have wv : w = v := Subtype.ext (by
      calc
        (w:G) = (x.val + ((w:G)-u w)) - (x.val + -(u w)) := by abel
        _ = (y.val + ((v:G)-u v)) - (y.val + -(u v)) := by rw [snd,fst]
        _ = v := by abel)
    subst v
    exact Prod.ext rfl (Subtype.ext (add_right_cancel fst))
  · rintro ⟨⟨x,y⟩,hx,hy,hxy⟩
    let w : ↥(U ⊔ V) := ⟨y-x,hxy⟩
    have eq : x + u w + ((w:G)-u w) = y := by dsimp [w]; abel
    have hz : B (x + u w) := (hB _ (hv w) _).mp (eq ▸ hy)
    refine ⟨⟨w, ⟨x + u w,(hA _ (hu w) _).mpr hx,hz⟩⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change x + u w + -(u w) = x
      abel
    · exact eq

abbrev Bin {C : Type} (A : G → Prop) (label : G → C) (c : C) :=
  {x : G // A x ∧ label x = c}

noncomputable def binEquiv {C : Type} (A B : G → Prop) (W : AddSubgroup G)
    (label : G → C) (same : ∀ x y, label x = label y ↔ y-x ∈ W) :
    (Σ c, Bin A label c × Bin B label c) ≃ PairOK A B W := by
  let f : (Σ c, Bin A label c × Bin B label c) → PairOK A B W := fun ⟨_,x,y⟩ =>
    ⟨(x.val,y.val),x.property.1,y.property.1,
      (same _ _).mp (x.property.2.trans y.property.2.symm)⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨c,x,y⟩ ⟨d,v,w⟩ eq
    have hx : x.val=v.val := congrArg (fun p : PairOK A B W => p.val.1) eq
    have hy : y.val=w.val := congrArg (fun p : PairOK A B W => p.val.2) eq
    have cd : c=d := x.property.2.symm.trans ((congrArg label hx).trans v.property.2)
    subst d
    congr 2 <;> apply Subtype.ext <;> assumption
  · rintro ⟨⟨x,y⟩,hx,hy,hw⟩
    exact ⟨⟨label x, ⟨x,hx,rfl⟩, ⟨y,hy,((same x y).mpr hw).symm⟩⟩,rfl⟩

open scoped Classical in
theorem count [Fintype G] {C : Type} [Fintype C] (A B : G → Prop) (U V : AddSubgroup G)
    (hA : Stable A U) (hB : Stable B V) (label : G → C)
    (same : ∀ x y, label x = label y ↔ y-x ∈ U ⊔ V) :
    (∑ c, Fintype.card (Bin A label c) * Fintype.card (Bin B label c)) =
      Fintype.card ↥(U ⊔ V) * Fintype.card (Joint A B) := by
  classical
  simpa only [Fintype.card_sigma, Fintype.card_prod] using Fintype.card_congr
    ((binEquiv A B (U ⊔ V) label same).trans (commonEquiv A B U V hA hB))

#print axioms count
end ScanPeriodCount
