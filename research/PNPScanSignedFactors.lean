import Mathlib
/-! Suffix tests for ternary reset blocks and local identities in their matching
reduction. Mask bit d says whether signed degree d is allowed. -/
namespace ScanSignedFactors
def bit (m : Fin 16) (n : Nat) := m.val.testBit n
def tails (m : Fin 16) : Finset (Bool × Bool) :=
  (([0,1,2].map (fun i => (bit m i,bit m (i+1)))).toFinset).erase (false,false)

theorem live_masks : ∀ m : Fin 16, (tails m).card ≤ 2 ↔ m.val ≠ 6 ∧ m.val ≠ 11 ∧ m.val ≠ 13 := by decide

def allowable (m : Fin 16) := ∃ low high : Fin 4, ∃ stepTwo : Bool,
  ∀ x : Fin 4, bit m x.val = decide (low.val ≤ x.val ∧ x.val ≤ high.val ∧
                                            (stepTwo = false ∨ (x.val-low.val)%2=0))
theorem factor_masks : ∀ m : Fin 16, (tails m).card ≤ 2 → m.val ≠ 9 → allowable m := by unfold allowable; decide

/-- Different nonempty residual languages must land in different live states. -/
theorem residual_count {S : Type} [Fintype S] [DecidableEq S]
    (states : Finset S) (languages : S → Bool × Bool) (m : Fin 16)
    (bound : states.card ≤ 2) (cover : tails m ⊆ states.image languages) : (tails m).card ≤ 2 :=
  (Finset.card_le_card cover).trans ((Finset.card_image_le).trans bound)

theorem optional_slots (d low high : Nat) (h : low ≤ high) :
    (low ≤ d ∧ d ≤ high) ↔ ∃ extra, extra ≤ high-low ∧ d+extra=high := by
  constructor
  · intro ⟨hl,hh⟩; exact ⟨high-d,by omega,by omega⟩
  · rintro ⟨extra,hx,he⟩; omega

theorem private_pairs (d low high : Nat) (h : low ≤ high) (par : (high-low)%2=0) :
    (low ≤ d ∧ d ≤ high ∧ (d-low)%2=0) ↔
      ∃ pairs, 2*pairs ≤ high-low ∧ d+2*pairs=high := by
  constructor
  · rintro ⟨hl,hh,hp⟩
    exact ⟨(high-d)/2,by omega,by omega⟩
  · rintro ⟨pairs,hp,he⟩; omega

theorem signed_edge : ∀ x y s t : Bool,
    (xor x s = xor y t) ↔ (if s=t then x=y else x=(!y)) := by decide

theorem fan_offsets : ∀ a b s t : Bool,
    xor a s = xor b t ↔ b = xor a (xor s t) := by decide

theorem clause_switch : ∀ left right : Bool, (left || right) = true ↔
    ∃ carry : Bool, (left || carry) = true ∧ ((!carry) || right) = true := by decide

/-- Each interior link uses one carry positively and then negatively. -/
def chain (incoming : Bool) : List Bool → Bool → Prop
  | [], right => (incoming || right) = true
  | x::xs, right => ∃ carry : Bool, (incoming || x || carry) = true ∧ chain (!carry) xs right

theorem chain_iff (xs : List Bool) (incoming right : Bool) :
    chain incoming xs right ↔ (incoming || xs.any id || right) = true := by
  induction xs generalizing incoming with
  | nil => simp [chain]
  | cons x xs ih =>
    simp only [chain,ih,List.any_cons,id_eq,Bool.or_assoc]
    simpa only [Bool.or_assoc] using (clause_switch (incoming || x) (xs.any id || right)).symm

theorem consistency_along (v : ℕ → Bool) (delta : ℕ → Bool) (l : List ℕ)
    (start : ℕ) (h : ∀ i j, j=i+1 → v j = xor (v i) (delta i)) :
    l = List.range' start l.length →
    v (start+l.length) = l.foldl (fun x i => xor x (delta i)) (v start) := by
  induction l generalizing start with
  | nil => simp
  | cons i t ih =>
    intro H
    simp only [List.length_cons,List.range'_succ,List.cons.injEq] at H
    obtain ⟨rfl,ht⟩ := H
    rw [List.foldl_cons,← h _ _ rfl,← ih (i+1) ht]
    congr 1; simp; omega

#print axioms live_masks
#print axioms factor_masks
#print axioms private_pairs
#print axioms clause_switch
#print axioms chain_iff
end ScanSignedFactors
