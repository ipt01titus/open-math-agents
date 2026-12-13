import Mathlib

/-! A designated bit is a period of a guarded, always satisfiable predicate
exactly when the original predicate has no satisfying assignment. -/
namespace ScanPeriodObstruction
variable {X : Type}

def guard (F : X → Prop) (base : X) (t z : Bool) (x : X) : Prop :=
  (t=false ∧ x=base) ∨ (t=true ∧ F x ∧ z=true)

theorem base_words (F : X → Prop) (base : X) (z : Bool) : guard F base false z base :=
  Or.inl ⟨rfl,rfl⟩

theorem flip_iff (F : X → Prop) (base : X) :
    (∀ t z x, guard F base t z x ↔ guard F base t (!z) x) ↔ ¬ ∃ x, F x := by
  constructor
  · intro equiv ⟨x,hx⟩
    have h := (equiv true true x).mp (Or.inr ⟨rfl,hx,rfl⟩)
    simp [guard] at h
  · intro empty t z x
    have hx : ¬ F x := fun h => empty ⟨x,h⟩
    simp [guard,hx]

/-- Pull the result back to occurrence words. Inconsistent words may occur,
but their consistency flag cannot change when the designated bit is flipped. -/
theorem occurrence_flip_iff {W : Type} (ok : W → Prop) (assignment : W → Bool × X)
    (complete : ∀ t x, ∃ w, ok w ∧ assignment w = (t,x)) (F : X → Prop) (base : X) :
    (∀ w z, (ok w ∧ guard F base (assignment w).1 z (assignment w).2) ↔
      (ok w ∧ guard F base (assignment w).1 (!z) (assignment w).2)) ↔ ¬ ∃ x, F x := by
  rw [← flip_iff F base]
  constructor
  · intro h t z x
    obtain ⟨w,ok',he⟩ := complete t x
    simpa [he,ok'] using h w z
  · intro h w z
    exact and_congr_right (fun _ => h _ _ _)

#print axioms occurrence_flip_iff
end ScanPeriodObstruction
