import Mathlib

/-! Exact CNF projection of a disjunction of disjoint pairs, with bounded auxiliary bits. -/
namespace ProjectionTradeoff

abbrev Raw (n : ℕ) := Fin n → Bool → Bool
abbrev Bits (k : ℕ) := Fin k → Bool
abbrev Var (n k : ℕ) := (Fin n × Bool) ⊕ Fin k
abbrev Clause (n k : ℕ) := List (Var n k × Bool)

def Hit (x : Raw n) : Prop := ∃ i, x i false = true ∧ x i true = true
def corner (u : Bits n) : Raw n := fun i b => decide (u i = b)
def mix (x y : Raw n) : Raw n := fun i b => x i b || y i b
def readVar (x : Raw n) (z : Bits k) : Var n k → Bool
  | .inl (i,b) => x i b
  | .inr j => z j

def Holds (c : Clause n k) (x : Raw n) (z : Bits k) : Prop :=
  ∃ l ∈ c, readVar x z l.1 = l.2

def Exact (f : Fin s → Clause n k) : Prop :=
  ∀ x, Hit x ↔ ∃ z, ∀ j, Holds (f j) x z

theorem cornerMiss (u : Bits n) : ¬ Hit (corner u) := by
  rintro ⟨i, h₀, h₁⟩
  simp [corner] at h₀ h₁
  simp_all

theorem mixHits {u v : Bits n} (hne : u ≠ v) : Hit (mix (corner u) (corner v)) := by
  have hd : ∃ i, u i ≠ v i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hd
  refine ⟨i, ?_⟩
  cases hu : u i <;> cases hv : v i <;> simp_all [mix, corner]

theorem readMix (x y : Raw n) (z : Bits k) (v : Var n k) :
    readVar (mix x y) z v = (readVar x z v || readVar y z v) := by
  rcases v with ⟨i,b⟩ | j
  · rfl
  · cases h : z j <;> simp [readVar, h]

theorem mixClause (x y : Raw n) (z : Bits k) (c : Clause n k)
    (hx : ¬ Holds c x z) (hy : ¬ Holds c y z) : ¬ Holds c (mix x y) z := by
  rintro ⟨⟨v,b⟩, hm, hv⟩
  have h₁ : readVar x z v ≠ b := fun h => hx ⟨(v,b), hm, h⟩
  have h₂ : readVar y z v ≠ b := fun h => hy ⟨(v,b), hm, h⟩
  change readVar (mix x y) z v = b at hv
  rw [readMix] at hv
  cases (readVar x z v) <;> cases (readVar y z v) <;> cases b <;> simp_all

/-- At each maximal false input choose a failed clause for each auxiliary assignment.
The complete list of choices determines the false input. -/
theorem clauseBound {f : Fin s → Clause n k} (h : Exact f) : 2^n ≤ s^(2^k) := by
  classical
  have fail (u : Bits n) (z : Bits k) : ∃ j, ¬ Holds (f j) (corner u) z := by
    by_contra! hh
    exact cornerMiss u ((h _).mpr ⟨z, hh⟩)
  let pick (u : Bits n) (z : Bits k) : Fin s := (fail u z).choose
  have hp (u : Bits n) (z : Bits k) : ¬ Holds (f (pick u z)) (corner u) z :=
    (fail u z).choose_spec
  have inject : Function.Injective pick := by
    intro u v he
    by_contra hne
    obtain ⟨z, good⟩ := (h _).mp (mixHits hne)
    have same : pick u z = pick v z := congrFun he z
    have right : ¬ Holds (f (pick u z)) (corner v) z := same ▸ hp v z
    exact mixClause _ _ z _ (hp u z) right (good (pick u z))
  simpa [Bits, Fintype.card_fun] using Fintype.card_le_of_injective pick inject

theorem noAux {f : Fin s → Clause n 0} (h : Exact f) : 2^n ≤ s := by
  simpa using clauseBound h

/-- This is the CNF obtained by distributing OR over the pairs in one selector bucket.
The selector disjunction can be encoded in each clause by mismatching a guard bit. -/
theorem bucketCNF (x : Raw n) (bucket : Fin n → Bits k) (z : Bits k) :
    (∀ choice : Bits n, ∃ i, bucket i = z ∧ x i (choice i) = true) ↔
      ∃ i, bucket i = z ∧ x i false = true ∧ x i true = true := by
  constructor
  · intro h
    let choose (i : Fin n) := x i false
    obtain ⟨i, hi, hx⟩ := h choose
    refine ⟨i, hi, ?_⟩
    cases hf : x i false <;> simp_all [choose]
  · rintro ⟨i, hi, hf, ht⟩ choice
    refine ⟨i, hi, ?_⟩
    cases choice i <;> assumption

theorem selectorProjection (x : Raw n) (bucket : Fin n → Bits k) :
    (∃ z, ∀ choice : Bits n, ∃ i, bucket i = z ∧ x i (choice i) = true) ↔ Hit x := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨i,_,hf,ht⟩ := (bucketCNF x bucket z).mp h
    exact ⟨i,hf,ht⟩
  · rintro ⟨i,hf,ht⟩
    exact ⟨bucket i,(bucketCNF x bucket _).mpr ⟨i,rfl,hf,ht⟩⟩

/-- The undistributed input with existential selectors has exactly the desired projection. -/
theorem sourceProjection (x : Raw n) :
    (∃ z : Bits n, (∃ i, z i = true) ∧
      ∀ i, z i = true → x i false = true ∧ x i true = true) ↔ Hit x := by
  constructor
  · rintro ⟨z, ⟨i,hi⟩,h⟩
    exact ⟨i,h i hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨fun j => decide (j = i), ⟨i, by simp⟩, ?_⟩
    intro j h
    simp at h
    simpa [h] using hi

/-- If the arithmetic cost inequality is valid, a bridge from it to a target
has precisely the truth value of the target itself. -/
theorem bridgeIff {cost target : Prop} (hc : cost) : (cost → target) ↔ target :=
  ⟨fun f => f hc, fun h _ => h⟩

end ProjectionTradeoff
