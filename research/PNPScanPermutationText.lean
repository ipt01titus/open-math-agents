import Mathlib
/-! Pairwise agreement with a matching permutation and disagreement with a second one. -/
namespace ScanPermutationText
inductive S | zero | one | dead deriving DecidableEq

def first : S → Bool → S
  | .dead, _ => .dead
  | _, false => .zero
  | _, true => .one

def last : S → Bool → S
  | .zero, false | .one, true => .zero
  | _, _ => .dead

def pair (s : S) (a b : Bool) := last (first s a) b
theorem pair_zero (a b : Bool) : pair .zero a b = (if a=b then .zero else .dead) := by
  cases a <;> cases b <;> rfl
@[simp] theorem pair_dead (a b : Bool) : pair .dead a b = .dead := rfl
def run {I} (x y : I → Bool) (p : I → I) : List I → S → S
  | [], s => s
  | i::is, s => run x y p is (pair s (x i) (y (p i)))
theorem stuck {I} (x y : I → Bool) (p : I → I) (is : List I) :
    run x y p is .dead = .dead := by induction is <;> simp_all [run]
theorem run_eq {I} (x y : I → Bool) (p : I → I) (is : List I) :
    run x y p is .zero = if ∀ i ∈ is, x i = y (p i) then .zero else .dead := by
  induction is with
  | nil => simp [run]
  | cons i is ih =>
    by_cases h : x i = y (p i) <;> simp [run,pair_zero,h,ih,stuck]

theorem joint_iff {I} [DecidableEq I] (p q : Equiv.Perm I) (is : List I) (all : ∀ i, i ∈ is) :
    (∃ x y : I → Bool, run x y p is .zero = .zero ∧ run x y q is .zero = .dead) ↔ p ≠ q := by
  classical
  constructor
  · rintro ⟨x,y,h,j⟩ rfl
    simp [h] at j
  · intro neq
    obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
      by_contra! h
      exact neq (Equiv.ext h)
    let y : I → Bool := fun j => decide (j = p i)
    refine ⟨fun j => y (p j),y,?_,?_⟩
    · simp [run_eq]
    · have h : ¬ ∀ j ∈ is, y (p j) = y (q j) := by
        intro same
        simpa [y,Ne.symm hi] using same i (all i)
      simp [run_eq,h]

def swapFinal : S → S | .dead => .zero | .zero => .dead | .one => .one
theorem same_accept (s : S) : swapFinal s = .zero ↔ s = .dead := by cases s <;> decide

#print axioms joint_iff
end ScanPermutationText
