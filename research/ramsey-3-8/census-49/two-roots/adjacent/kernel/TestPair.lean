import Profile

/-! Finite tests for a pair of independent degree-three vertices. -/
namespace LastPair
open Finset SimpleGraph RamseyCensus Sixteen

def deg (g : Code) (i : V) : Nat := ∑ j : V, if edge g i j = true then 1 else 0

def five (g : Code) : Fin 3 → Fin 5 → V :=
  if edge g 4 11 then ![![5,7,8,10,15], ![1,3,8,11,14], ![2,7,10,12,13]]
  else ![![7,8,9,10,13], ![1,3,8,12,15], ![2,7,10,11,14]]

def shields (g : Code) (i j t : V) : Prop :=
  (∀ r : Fin 3, (∀ k : Fin 5, five g r k ≠ i ∧ five g r k ≠ j ∧ five g r k ≠ t) ∧
    ∀ k l : Fin 5, k ≠ l → five g r k ≠ five g r l ∧ edge g (five g r k) (five g r l) = false) ∧
  (∀ u v : V, edge g t u = false → edge g t v = false → edge g u v = false →
    ∃ r : Fin 3, ∀ k : Fin 5, five g r k ≠ u ∧ five g r k ≠ v)

instance (g : Code) (i j t : V) : Decidable (shields g i j t) := by
  unfold shields
  infer_instance

def passes (g : Code) (i j : V) (f : Fin 3 → V) : Prop :=
  (∀ k l : Fin 3, k ≠ l → f k ≠ f l ∧ edge g (f k) (f l) = false) ∧
  ∀ k : Fin 3, f k ≠ i ∧ f k ≠ j ∧ edge g (f k) i = false ∧ edge g (f k) j = false ∧
    (deg g (f k) = 5 ∨ shields g i j (f k))

instance (g : Code) (i j : V) (f : Fin 3 → V) : Decidable (passes g i j f) := by
  unfold passes
  infer_instance

def valid (g : Code) (p : V → V → Fin 3 → V) : Prop :=
  volume g = 72 → ∀ i : V, deg g i = 3 → ∀ j : V, i < j → deg g j = 3 →
    edge g i j = false → passes g i j (p i j)

instance (g : Code) (p : V → V → Fin 3 → V) : Decidable (valid g p) := by
  unfold valid
  infer_instance

end LastPair
