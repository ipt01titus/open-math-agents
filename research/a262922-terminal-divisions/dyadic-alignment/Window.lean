import Mathlib

/-! Local estimates for a window without even gcds in the signed word. -/
namespace A262922.Window

/-- After an ordinary division and at most three additions this bound
is recovered. L bounds the size of all increments in the block. -/
theorem restart {y z L : ℕ} (hy : y ≤ 7*L) (hz : z ≤ y / 2 + 3*L) :
    z ≤ 7*L := by omega

theorem pair {a b c L : ℕ}
    (h : (b ≤ a / 3 + L ∧ c ≤ b / 5 + L) ∨
         (b ≤ a / 5 + L ∧ c ≤ b / 3 + L)) :
    15*c ≤ a + 20*L := by
  rcases h with ⟨h,k⟩ | ⟨h,k⟩ <;> omega

/-- The final update before the test position either adds or divides.
The previous designated position divides in both cases. -/
theorem squeeze {a b c d y i R L : ℕ} (large : 100*R ≤ i) (hi : 0 < i)
    (size : L = i+R) (start : a ≤ 7*L)
    (ab : b ≤ a/3+L) (bc : c ≤ b/3+L) (cd : d ≤ c/3+L)
    (ac : 15*c ≤ a + 20*L) (cy : 15*y ≤ c + 20*L)
    (last : i < y ∨ 9*y ≤ d) :
    2*y < i ∨ (i < y ∧ 2*y < 3*i) := by
  rcases last with h | h <;> omega

theorem no_multiple {i p y : ℕ} (hp : 0 < p) (hy : 0 < y)
    (pos : i = p ∨ (i = 2*p ∧ y%2 = 1))
    (bounds : 2*y < i ∨ (i < y ∧ 2*y < 3*i)) :
    ¬ p ∣ y := by
  rintro ⟨k, rfl⟩
  have kk : k < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  interval_cases k <;> simp only [mul_zero,mul_one,mul_two] at * <;> omega

/-- The possible target indices within a twelve-place interval. -/
theorem count_window {s : Finset ℕ} {h : ℕ} (hs : ∀ i ∈ s, i ≤ h+9 ∧ h ≤ i+2) :
    s.card ≤ 12 := by
  have ss : s ⊆ Finset.Icc (h-2) (h+9) := by
    intro i hi
    have := hs i hi
    rw [Finset.mem_Icc]
    omega
  have := Finset.card_le_card ss
  rw [Nat.card_Icc] at this
  omega

#print axioms restart
#print axioms pair
#print axioms squeeze
#print axioms no_multiple
#print axioms count_window
end A262922.Window
