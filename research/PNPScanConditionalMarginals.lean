import Mathlib

/-! Conditional quarter densities, joint mass, guard rows and the width obstruction. -/
namespace ScanConditionalMarginals
open Finset

def leftTest (a u v : Bool) := (a != u) && !v
def rightTest (b u v : Bool) := (b != v) && !u

theorem joint (a b u v : Bool) :
    (leftTest a u v && rightTest b u v) = (a && b && !u && !v) := by
  cases a <;> cases b <;> cases u <;> cases v <;> decide

/-- For the two free physical bits all other entries, including the old parities,
can depend arbitrarily on the remaining assignment. -/
def blockMass {X : Type*} [Fintype X] (p : X → Bool → Bool → Bool) : ℕ :=
  ∑ x, ∑ s : Bool, ∑ t : Bool, (p x s t).toNat

theorem left_quarter {X : Type*} [Fintype X] (a u v : X → Bool) :
    blockMass (fun x s t => leftTest (a x) (xor (u x) s) (xor (v x) t)) = Fintype.card X := by
  unfold blockMass
  trans ∑ _x : X, 1
  · apply sum_congr rfl
    intro x _
    simp only [Fintype.sum_bool]
    cases a x <;> cases u x <;> cases v x <;> decide
  · simp

theorem right_quarter {X : Type*} [Fintype X] (b u v : X → Bool) :
    blockMass (fun x s t => rightTest (b x) (xor (u x) s) (xor (v x) t)) = Fintype.card X := by
  unfold blockMass
  trans ∑ _x : X, 1
  · apply sum_congr rfl
    intro x _
    simp only [Fintype.sum_bool]
    cases b x <;> cases u x <;> cases v x <;> decide
  · simp

theorem joint_mass {X : Type*} [Fintype X] (a b u v : X → Bool) :
    blockMass (fun x s t => leftTest (a x) (xor (u x) s) (xor (v x) t) &&
      rightTest (b x) (xor (u x) s) (xor (v x) t)) = ∑ x, (a x && b x).toNat := by
  unfold blockMass
  apply sum_congr rfl
  intro x _
  simp only [Fintype.sum_bool, joint]
  cases a x <;> cases b x <;> cases u x <;> cases v x <;> decide

/-- A free bit in a block toggles its parity independently of the fixed bits. -/
theorem parity_free (pre post : List Bool) (s : Bool) :
    (pre ++ s :: post).foldl xor false = xor ((pre ++ false :: post).foldl xor false) s := by
  have fold (l : List Bool) (a b : Bool) :
      l.foldl xor (xor a b) = xor (l.foldl xor a) b := by
    induction l generalizing a with
    | nil => rfl
    | cons c l ih =>
      simp only [List.foldl_cons]
      rw [show xor (xor a b) c = xor (xor a c) b by cases a <;> cases b <;> cases c <;> decide]
      exact ih _
  simp only [List.foldl_append, List.foldl_cons, Bool.xor_false]
  exact fold _ _ _

/-- Row support size times the number of reached states must cover every column. -/
theorem width_cover {Q Y : Type*} [Fintype Q] [Fintype Y] (r : Q → Y → Bool)
    (row : ∀ q, ∑ y, (r q y).toNat ≤ K) (col : ∀ y, ∃ q, r q y = true) :
    Fintype.card Y ≤ Fintype.card Q * K := by
  classical
  calc
    Fintype.card Y = ∑ _y : Y, 1 := by simp
    _ ≤ ∑ y, ∑ q, (r q y).toNat := by
      apply sum_le_sum
      intro y _
      obtain ⟨q,h⟩ := col y
      have hb := Finset.single_le_sum (s := (univ : Finset Q))
        (f := fun q => (r q y).toNat) (fun _ _ => Nat.zero_le _) (mem_univ q)
      simpa [h] using hb
    _ = ∑ q, ∑ y, (r q y).toNat := Finset.sum_comm
    _ ≤ ∑ _q : Q, K := sum_le_sum (fun q _ => row q)
    _ = _ := by simp

theorem quarter_needs_four {Q Y : Type*} [Fintype Q] [Fintype Y] [Nonempty Y]
    (r : Q → Y → Bool) (row : ∀ q, 4 * (∑ y, (r q y).toNat) = Fintype.card Y)
    (col : ∀ y, ∃ q, r q y = true) : 4 ≤ Fintype.card Q := by
  have rb : ∀ q, ∑ y, (r q y).toNat ≤ Fintype.card Y / 4 := by
    intro q
    have := row q
    omega
  have h := width_cover r rb col
  by_contra! small
  have h' := Nat.mul_le_mul_right (Fintype.card Y / 4) (show Fintype.card Q ≤ 3 by omega)
  have pos := Fintype.card_pos (α := Y)
  omega

/-- On successive odd guard parities both sides overwrite with opposite constants. -/
def guard (x : Bool) (gs : List (Bool × Bool)) : Bool :=
  gs.foldl (fun old p => if p.1 then p.2 else old) x

theorem guard_joint (a b : Bool) (gs : List (Bool × Bool)) :
    (guard a gs && guard b (gs.map (fun p => (p.1, !p.2)))) =
      (a && b && !(gs.any Prod.fst)) := by
  induction gs generalizing a b with
  | nil => simp [guard]
  | cons p gs ih =>
    rcases p with ⟨hit, val⟩
    cases hit
    · simpa only [guard, List.map_cons, List.foldl_cons, Bool.false_eq_true, if_false,
        List.any_cons, Bool.false_or] using ih a b
    · change (guard val gs && guard (!val) (gs.map _)) = _
      rw [ih]
      cases val <;> simp

#print axioms joint
#print axioms left_quarter
#print axioms right_quarter
#print axioms joint_mass
#print axioms parity_free
#print axioms width_cover
#print axioms quarter_needs_four
#print axioms guard_joint
end ScanConditionalMarginals
