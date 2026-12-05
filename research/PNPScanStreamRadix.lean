import Mathlib

/-! A stable radix pass lifts sortedness from the old low digits to the next
digit. The compact tape length fits logarithmically many passes in wire time. -/
namespace ScanStreamRadix

def partitionDigit {α : Type} (bit : α → Bool) (xs : List α) :=
  xs.filter (fun x => !bit x) ++ xs.filter bit

def nextKey {α : Type} (low : α → ℕ) (bit : α → Bool) (place : ℕ) (x : α) :=
  low x + if bit x then place else 0

theorem sorted_pass {α : Type} (low : α → ℕ) (bit : α → Bool) (place : ℕ)
    (xs : List α) (small : ∀ x ∈ xs, low x < place)
    (sorted : xs.Pairwise (fun a b => low a ≤ low b)) :
    (partitionDigit bit xs).Pairwise (fun a b => nextKey low bit place a ≤ nextKey low bit place b) := by
  rw [partitionDigit, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · have h := sorted.filter (fun x => !bit x)
    refine h.imp_of_mem ?_
    intro x y hx hy le
    have x0 : bit x = false := by simpa using (List.mem_filter.mp hx).2
    have y0 : bit y = false := by simpa using (List.mem_filter.mp hy).2
    simpa [nextKey, x0, y0] using le
  · have h := sorted.filter bit
    refine h.imp_of_mem ?_
    intro x y hx hy le
    have x1 := (List.mem_filter.mp hx).2
    have y1 := (List.mem_filter.mp hy).2
    simpa [nextKey, x1, y1] using le
  · intro x hx y hy
    have x0 : bit x = false := by simpa using (List.mem_filter.mp hx).2
    have y1 := (List.mem_filter.mp hy).2
    have h := small x (List.mem_filter.mp hx).1
    simp [nextKey, x0, y1]
    omega

/-- Two full transfers of each compact record per phase fit in the original wire volume. -/
theorem volume (m b k w : ℕ) (kb : k ≤ b) (kw : k ≤ w) :
    2 * k * (m * (k + b)) ≤ 2 * (2 * w + 1 + 2 * (m*b+3) * (w+12)) := by
  calc
    _ ≤ 2 * w * (m * (b + b)) := by gcongr
    _ ≤ _ := by ring_nf; omega

#print axioms sorted_pass
#print axioms volume
end ScanStreamRadix
