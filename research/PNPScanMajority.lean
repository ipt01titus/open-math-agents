import Mathlib

/-! Reconstruction of a majority-closed Boolean relation from its unary and
binary projections. Nonemptiness is stated separately for the zero-variable case. -/
namespace ScanMajority
variable {V : Type*}

def maj (a b c : Bool) := (a && b) || (a && c) || (b && c)
def vote (a b c : V → Bool) : V → Bool := fun i => maj (a i) (b i) (c i)
def Closed (R : (V → Bool) → Prop) :=
  ∀ a b c, R a → R b → R c → R (vote a b c)

theorem maj₁ (x y : Bool) : maj x x y = x := by cases x <;> cases y <;> rfl
theorem maj₂ (x y : Bool) : maj x y x = x := by cases x <;> cases y <;> rfl
theorem maj₃ (x y : Bool) : maj y x x = x := by cases x <;> cases y <;> rfl

variable (R : (V → Bool) → Prop) (x : V → Bool)
def PairFits := ∀ i j : V, ∃ y, R y ∧ y i = x i ∧ y j = x j

theorem glue (closed : Closed R) (nonempty : ∃ y, R y) (fits : PairFits R x) (xs : List V) :
    ∃ y, R y ∧ ∀ i ∈ xs, y i = x i := by
  match xs with
  | [] =>
    obtain ⟨y, hy⟩ := nonempty
    exact ⟨y, hy, by simp⟩
  | [a] =>
    obtain ⟨y, hy, ha, _⟩ := fits a a
    exact ⟨y, hy, by simpa using ha⟩
  | [a,b] =>
    obtain ⟨y, hy, ha, hb⟩ := fits a b
    exact ⟨y, hy, by simp [ha, hb]⟩
  | a :: b :: c :: rest =>
    obtain ⟨u, hu, eu⟩ := glue closed nonempty fits (b::c::rest)
    obtain ⟨v, hv, ev⟩ := glue closed nonempty fits (a::c::rest)
    obtain ⟨w, hw, ew⟩ := glue closed nonempty fits (a::b::rest)
    refine ⟨vote u v w, closed _ _ _ hu hv hw, ?_⟩
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | rfl | rfl | hi
    · simp [vote, ev i (by simp), ew i (by simp), maj₃]
    · simp [vote, eu i (by simp), ew i (by simp), maj₂]
    · simp [vote, eu i (by simp), ev i (by simp), maj₁]
    · simp [vote, eu i (by simp [hi]), ev i (by simp [hi]), maj₁]
termination_by xs.length

theorem reconstruct [Fintype V] (closed : Closed R) :
    R x ↔ (∃ y, R y) ∧ PairFits R x := by
  classical
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, fun _ _ => ⟨x, hx, rfl, rfl⟩⟩
  · rintro ⟨hne, fit⟩
    obtain ⟨y, hy, eqn⟩ := glue R x closed hne fit (Finset.univ : Finset V).toList
    have e : y = x := funext (fun i => eqn i (by simp))
    exact e ▸ hy

#print axioms reconstruct
end ScanMajority
