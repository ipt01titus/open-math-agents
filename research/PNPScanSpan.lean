import Mathlib

/-! Running a deterministic scanner while retaining the span of reachable
weight vectors per state. Any linear test that is nonzero on that span is
already nonzero on a vector reached by an actual word. -/
namespace ScanSpan

variable {K E Q : Type*} [Field K] [AddCommGroup E] [Module K E]

structure Layer (K E Q : Type*) [Field K] [AddCommGroup E] [Module K E] where
  step : Q → Bool → Q
  update : Bool → E →ₗ[K] E

def move (l : Layer K E Q) (sets : Q → Set E) (q : Q) : Set E :=
  ⋃ (r : Q) (b : Bool) (_ : l.step r b = q), (l.update b) '' sets r

def moveSpan (l : Layer K E Q) (spaces : Q → Submodule K E) (q : Q) : Submodule K E :=
  ⨆ (r : Q) (b : Bool) (_ : l.step r b = q), (spaces r).map (l.update b)

theorem one_layer (l : Layer K E Q) (sets : Q → Set E) (q : Q) :
    Submodule.span K (move l sets q) = moveSpan l (fun r => Submodule.span K (sets r)) q := by
  simp only [move, moveSpan, Submodule.span_iUnion, Submodule.map_span]

def reachable (ls : List (Layer K E Q)) (initial : Q → Set E) : Q → Set E :=
  ls.foldl (fun sets l => move l sets) initial

def spaces (ls : List (Layer K E Q)) (initial : Q → Submodule K E) : Q → Submodule K E :=
  ls.foldl (fun ss l => moveSpan l ss) initial

theorem all_layers (ls : List (Layer K E Q)) (sets : Q → Set E) (q : Q) :
    Submodule.span K (reachable ls sets q) = spaces ls (fun r => Submodule.span K (sets r)) q := by
  induction ls generalizing sets with
  | nil => rfl
  | cons l ls ih =>
    change Submodule.span K (reachable ls (move l sets) q) = spaces ls _ q
    rw [ih]
    simp only [one_layer]

theorem nonzero_test (f : E →ₗ[K] K) (s : Set E) :
    (∃ x ∈ Submodule.span K s, f x ≠ 0) ↔ ∃ x ∈ s, f x ≠ 0 := by
  constructor
  · rintro ⟨x,hx,h⟩
    by_contra! hz
    have le : Submodule.span K s ≤ LinearMap.ker f := Submodule.span_le.mpr hz
    exact h (le hx)
  · rintro ⟨x,hx,h⟩
    exact ⟨x,Submodule.subset_span hx,h⟩

def paths : List (Layer K E Q) → Q → E → Q → E → Prop
  | [], r, v, q, w => r=q ∧ v=w
  | l::ls, r, v, q, w => ∃ b, paths ls (l.step r b) (l.update b v) q w

theorem actual_path (ls : List (Layer K E Q)) (s : Q → Set E) (q : Q) (w : E) :
    w ∈ reachable ls s q ↔ ∃ r v, v ∈ s r ∧ paths ls r v q w := by
  induction ls generalizing s with
  | nil => simp [paths, reachable]
  | cons l ls ih =>
    change w ∈ reachable ls (move l s) q ↔ _
    rw [ih]
    simp only [move, Set.mem_iUnion, Set.mem_image, paths]
    constructor
    · rintro ⟨_,_,⟨r,b,rfl,v,hv,rfl⟩,hp⟩
      exact ⟨r,v,hv,b,hp⟩
    · rintro ⟨r,v,hv,b,hp⟩
      exact ⟨_,_,⟨r,b,rfl,v,hv,rfl⟩,hp⟩

theorem decide_nonzero (ls : List (Layer K E Q)) (s : Q → Set E) (q : Q) (f : E →ₗ[K] K) :
    (∃ w ∈ spaces ls (fun r => Submodule.span K (s r)) q, f w ≠ 0) ↔
    ∃ r v w, v ∈ s r ∧ paths ls r v q w ∧ f w ≠ 0 := by
  rw [← all_layers, nonzero_test]
  constructor
  · rintro ⟨w,hw,hf⟩
    obtain ⟨r,v,hv,hp⟩ := (actual_path ls s q w).mp hw
    exact ⟨r,v,w,hv,hp,hf⟩
  · rintro ⟨r,v,w,hv,hp,hf⟩
    exact ⟨w,(actual_path ls s q w).mpr ⟨r,v,hv,hp⟩,hf⟩

#print axioms decide_nonzero
end ScanSpan
