import Mathlib

/-! A known common subcube can be arbitrarily large while one surviving
assignment in the other selector slice breaks every nonzero joint period. -/
namespace ScanHiddenPeriods
variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z] [Nontrivial Z]

def accept (F : X → Prop) (s : Bool) (x : X) (z : Z) :=
  (s=false ∧ x=0) ∨ (s=true ∧ F x ∧ z=0)

theorem classify (F : X → Prop) (b : Bool) (u : X) (v : Z) :
    (∀ s x z, accept F s x z ↔ accept F (xor s b) (x+u) (z+v)) ↔
      b=false ∧ u=0 ∧ (v=0 ∨ ¬∃ x, F x) := by
  constructor
  · intro trans
    have baseline (z : Z) := (trans false 0 z).mp (Or.inl ⟨rfl,rfl⟩)
    cases b with
    | true =>
      have both : F u ∧ v=0 := by simpa [accept] using baseline 0
      have hv := both.2
      obtain ⟨z,hz⟩ := exists_ne (0:Z)
      have abs : F u ∧ z=0 := by simpa [accept,hv] using baseline z
      exact False.elim (hz abs.2)
    | false =>
      have hu : u=0 := by simpa [accept] using baseline 0
      refine ⟨rfl,hu,?_⟩
      by_cases exists' : ∃ x, F x
      · obtain ⟨x,hx⟩ := exists'
        have h := (trans true x 0).mp (Or.inr ⟨rfl,hx,rfl⟩)
        have result : F (x+u) ∧ v=0 := by simpa [accept] using h
        exact Or.inl result.2
      · exact Or.inr exists'
  · rintro ⟨rfl,rfl,hv⟩ s x z
    rcases hv with rfl | emp
    · simp
    · have h : ¬ F x := fun yes => emp ⟨x,yes⟩
      simp [accept,h]

omit [Nontrivial Z] in
/-- Each source solution contributes precisely one accepted point lost under a
fixed nonzero pad translation, even when the baseline subcube is very large. -/
noncomputable def lostEquiv (F : X → Prop) (v : Z) (hv : v ≠ 0) :
    {x : X // F x} ≃ {p : Bool × X × Z // accept F p.1 p.2.1 p.2.2 ∧
        ¬ accept F p.1 p.2.1 (p.2.2+v)} := by
  let f : {x : X // F x} → {p : Bool × X × Z // accept F p.1 p.2.1 p.2.2 ∧
        ¬ accept F p.1 p.2.1 (p.2.2+v)} := fun x => ⟨(true,x.val,0),by simp [accept,x.property,hv]⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    exact Subtype.ext (congrArg (fun p => (Subtype.val p).2.1) he)
  · rintro ⟨⟨s,x,z⟩,ok,miss⟩
    cases s with
    | false =>
      have hx : x=0 := by simpa [accept] using ok
      exact False.elim (miss (Or.inl ⟨rfl,hx⟩))
    | true =>
      have good : F x ∧ z=0 := by simpa [accept] using ok
      obtain ⟨h,rfl⟩ := good
      exact ⟨⟨x,h⟩,rfl⟩

section Image
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def ImagePred (e : G →+ H) (p : G → Prop) (y : H) := ∃ x, p x ∧ e x = y
def Period (p : G → Prop) (t : G) := ∀ x, p x ↔ p (x+t)

theorem period_image (e : G →+ H) (inj : Function.Injective e) (p : G → Prop) (hp : p 0)
    (w : H) :
    Period (ImagePred e p) w ↔ ∃ v, e v=w ∧ Period p v := by
  have inside (x : G) : ImagePred e p (e x) ↔ p x := by
    constructor
    · rintro ⟨y,hy,he⟩
      exact inj he ▸ hy
    · intro h
      exact ⟨x,h,rfl⟩
  constructor
  · intro per
    have h0 : ImagePred e p 0 := ⟨0,hp,map_zero e⟩
    have hw : ImagePred e p w := by simpa using (per 0).mp h0
    obtain ⟨v,_,rfl⟩ := hw
    refine ⟨v,rfl,?_⟩
    intro x
    exact (inside x).symm.trans ((per (e x)).trans (by simpa using inside (x+v)))
  · rintro ⟨v,rfl,hv⟩ y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x+v,(hv x).mp hx,map_add e _ _⟩
    · rintro ⟨x,hx,he⟩
      refine ⟨x-v,(hv (x-v)).mpr (by simpa using hx),?_⟩
      rw [map_sub,he]
      abel
end Image

#print axioms lostEquiv
#print axioms classify
#print axioms period_image
end ScanHiddenPeriods
