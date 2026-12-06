import Std

namespace SudokuQuantileTransport

def count (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + count p xs

theorem countAppend (p : Nat → Bool) (xs ys : List Nat) :
    count p (xs ++ ys) = count p xs + count p ys := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih => simp [count, ih, Nat.add_assoc]

theorem countAll (p : Nat → Bool) (xs : List Nat)
    (yes : ∀ y ∈ xs, p y = true) : count p xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := yes x (by simp)
    have ht : ∀ y ∈ xs, p y = true := fun y hy => yes y (by simp [hy])
    simp [count, hx, ih ht, Nat.add_comm]

/-- At a particular sorted allocation, bounds on the two inclusive tail counts
    certify both endpoints of its admissible integer window. -/
theorem quantileWindow (front back : List Nat) (x l h : Nat)
    (left : ∀ y ∈ front, y ≤ x) (right : ∀ y ∈ back, x ≤ y)
    (below : count (fun y => decide (y < l)) (front ++ x :: back) ≤ front.length)
    (above : count (fun y => decide (h < y)) (front ++ x :: back) ≤ back.length) :
    l ≤ x ∧ x ≤ h := by
  constructor
  · apply Nat.le_of_not_gt
    intro hx
    have H := countAll (fun y => decide (y < l)) front
      (fun y hy => decide_eq_true (Nat.lt_of_le_of_lt (left y hy) hx))
    rw [countAppend, H] at below
    simp [count, hx] at below
    omega
  · apply Nat.le_of_not_gt
    intro hx
    have H := countAll (fun y => decide (h < y)) back
      (fun y hy => decide_eq_true (Nat.lt_of_lt_of_le hx (right y hy)))
    rw [countAppend] at above
    simp [count, H, hx] at above
    omega

/-- Adding the largest possible cost on each slab bounds the total actual cost. -/
theorem slabCharge (w : Nat → Nat) (xs : List Nat) (cap : Nat)
    (bounded : ∀ x ∈ xs, w x ≤ cap) : (xs.map w).sum ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun y hy => bounded y (by simp [hy]))
    have hx := bounded x (by simp)
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hx h

/-- An intersection bound can be taken separately in each allocation class. -/
theorem sumLocalMin {α : Type} (p q : α → Nat) (xs : List α) :
    (xs.map (fun x => min (p x) (q x))).sum ≤
      min (xs.map p).sum (xs.map q).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_min.mpr
      ⟨Nat.add_le_add (Nat.min_le_left _ _) (Nat.le_trans ih (Nat.min_le_left _ _)),
       Nat.add_le_add (Nat.min_le_right _ _) (Nat.le_trans ih (Nat.min_le_right _ _))⟩

/-- Rounding the previous reached count down still represents every actual
    next hit count. Its signed reward can only rise when endpoint fees fall. -/
theorem optimisticShadowStep (shadow : Nat → Nat)
    (mono : ∀ a b, a ≤ b → shadow a ≤ shadow b)
    (lo old hits actual cap reward fee : Nat)
    (hlo : lo ≤ old) (hm : hits ≤ cap) (hactual : shadow old + hits ≤ actual) :
    ∃ modeled, modeled ≤ actual ∧ modeled - shadow lo = hits ∧
      modeled ≤ shadow lo + cap ∧ reward * hits + fee * modeled ≤
        reward * hits + fee * actual := by
  let modeled := shadow lo + hits
  have lower : modeled ≤ actual :=
    Nat.le_trans (Nat.add_le_add_right (mono _ _ hlo) hits) hactual
  refine ⟨modeled, lower, ?_, Nat.add_le_add_left hm _, ?_⟩
  · simp [modeled]
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left fee lower) _

end SudokuQuantileTransport
#print axioms SudokuQuantileTransport.quantileWindow
#print axioms SudokuQuantileTransport.slabCharge
#print axioms SudokuQuantileTransport.sumLocalMin
#print axioms SudokuQuantileTransport.optimisticShadowStep
