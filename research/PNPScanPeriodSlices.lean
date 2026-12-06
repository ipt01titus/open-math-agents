import Mathlib

/-! Any nonempty intersection of affine cosets is a translate of the
intersection of their direction groups. This also controls repeated pinning. -/
namespace ScanPeriodSlices
variable {G : Type} [AddCommGroup G]

theorem recenter (U : AddSubgroup G) {a x : G} (hx : x-a ∈ U) (z : G) :
    z-a ∈ U ↔ z-x ∈ U := by
  constructor
  · intro h
    convert U.sub_mem h hx using 1
    abel
  · intro h
    convert U.add_mem h hx using 1
    abel

theorem single (U V : AddSubgroup G) {a b x : G} (ha : x-a ∈ U) (hb : x-b ∈ V) (z : G) :
    (z-a ∈ U ∧ z-b ∈ V) ↔ z-x ∈ U ⊓ V := by
  exact and_congr (recenter U ha z) (recenter V hb z)

def fiberEquiv (U V : AddSubgroup G) {a b x : G} (ha : x-a ∈ U) (hb : x-b ∈ V) :
    {z : G // z-a ∈ U ∧ z-b ∈ V} ≃ ↥(U ⊓ V) where
  toFun z := ⟨z.val-x, (single U V ha hb _).mp z.property⟩
  invFun u := ⟨u.val+x, (single U V ha hb _).mpr (by simp)⟩
  left_inv z := Subtype.ext (by simp)
  right_inv u := Subtype.ext (by simp)

theorem centersMeet (U V : AddSubgroup G) (a b : G) :
    (∃ x, x-a ∈ U ∧ x-b ∈ V) ↔ b-a ∈ U ⊔ V := by
  constructor
  · rintro ⟨x,hu,hv⟩
    apply AddSubgroup.mem_sup.mpr
    exact ⟨x-a,hu,-(x-b),V.neg_mem hv,by abel⟩
  · intro h
    obtain ⟨u,hu,v,hv,he⟩ := AddSubgroup.mem_sup.mp h
    refine ⟨a+u,by simpa using hu,?_⟩
    have e : a+u-b = -v := by rw [eq_neg_iff_add_eq_zero]; calc
             a+u-b+v = a+(u+v)-b := by abel
             _ = 0 := by rw [he]; abel
    exact e ▸ V.neg_mem hv

#print axioms fiberEquiv
#print axioms centersMeet
end ScanPeriodSlices
