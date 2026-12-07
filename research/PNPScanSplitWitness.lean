import Mathlib

/-! Finite components of the counting argument for split scanner witnesses. -/
namespace ScanSplitWitness

/-- Every contiguous alternating block has at least floor(length/2) bits on the other side. -/
theorem phase_loss (chunks : List ℕ) :
    chunks.sum ≤ 2*(chunks.map (fun s => s/2)).sum + chunks.length := by
  induction chunks with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    omega

theorem one_direction (k a b q : ℕ) (h : 2*k ≤ 2*(a+b) + (q+1)) :
    2*k ≤ 4*max a b + (q+1) := by
  have h1 := le_max_left a b
  have h2 := le_max_right a b
  omega

/-- A walk cannot cross every one of D boundaries more than q times in D*q steps. -/
theorem quiet_cut (D q : ℕ) (hD : 0 < D) (cross : Fin D → ℕ)
    (work : ∑ i, cross i ≤ D*q) : ∃ i, cross i ≤ q := by
  by_contra! h
  have hs : (∑ _i : Fin D, (q+1)) ≤ ∑ i, cross i :=
    Finset.sum_le_sum (fun i _ => h i)
  simp at hs
  rw [Nat.mul_add, Nat.mul_one] at hs
  omega

/-- Once one side's input and the remote unfixed bits are known, a record
predicting all other bits admits at most one choice of the missing block. -/
theorem predicted_bits {X R F : Type*} [Fintype X] [Fintype F]
    (seeds : Finset (X × (R × F))) (guess : X → R)
    (valid : ∀ z ∈ seeds, z.2.1 = guess z.1) :
    seeds.card ≤ Fintype.card X * Fintype.card F := by
  let keep : {z // z ∈ seeds} → X × F := fun z => (z.val.1, z.val.2.2)
  have hi : Function.Injective keep := by
    rintro ⟨⟨x,r,a⟩,hx⟩ ⟨⟨y,s,b⟩,hy⟩ he
    change (x,a) = (y,b) at he
    injection he with h1 h2
    subst y
    subst b
    have hr : r = s := (valid _ hx).trans (valid _ hy).symm
    subst s
    rfl
  simpa using Fintype.card_le_of_injective keep hi

theorem cheap_labels (l q k : ℕ) (h : 1024*q*2^l ≤ k) : 1024*(l*q) ≤ k := by
  have hl : l ≤ 2^l := Nat.le_of_lt (Nat.lt_two_pow_self)
  calc
    1024*(l*q) = 1024*q*l := by ring
    _ ≤ 1024*q*2^l := Nat.mul_le_mul_left _ hl
    _ ≤ k := h

theorem weighted_crossings (D l t q k : ℕ) (hd : 0 < D) (hq : q*D ≤ t)
    (ht : 1024*t*2^l ≤ k*D) : 1024*q*2^l ≤ k := by
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    1024*q*2^l*D = (1024*2^l)*(q*D) := by ring
    _ ≤ (1024*2^l)*t := Nat.mul_le_mul_left _ hq
    _ = 1024*t*2^l := by ring
    _ ≤ k*D := ht

def exampleWord := "10011100010100100000000000".toList

theorem example_no_period : ∀ p : Fin 19, ¬ (∀ i : Fin 26,
    exampleWord[i.val]? = exampleWord[i.val % (p.val+1)]?) := by decide

theorem example_literal : 1+exampleWord.length+5 = 32 := by decide

#print axioms phase_loss
#print axioms one_direction
#print axioms quiet_cut
#print axioms predicted_bits
#print axioms cheap_labels
#print axioms weighted_crossings
#print axioms example_no_period
#print axioms example_literal
end ScanSplitWitness
