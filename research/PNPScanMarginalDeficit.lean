import Mathlib

/-! Finite counting lemmas for two scans, their disagreements with complement,
and end selectors. The complexity analysis is in the accompanying note. -/
namespace ScanMarginalDeficit
open Finset

def count {α : Type*} [Fintype α] (f : α → Bool) : ℕ :=
  ∑ x, (f x).toNat

theorem mass {α : Type*} [Fintype α] (f g : α → Bool) :
    count f + count g + count (fun x => !(f x || g x)) =
      Fintype.card α + count (fun x => f x && g x) := by
  unfold count
  rw [← sum_add_distrib, ← sum_add_distrib]
  have hc : Fintype.card α = ∑ _ : α, (1 : ℕ) := by simp
  rw [hc, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  cases h : f x <;> cases k : g x <;> simp [h, k]

theorem excess_forces_common {α : Type*} [Fintype α] (f g : α → Bool) (h : ℕ)
    (valid : h ≤ count (fun x => !(f x || g x)))
    (excess : Fintype.card α < count f + count g + h) :
    ∃ x, (f x && g x) = true := by
  by_contra! no
  have zero : count (fun x => f x && g x) = 0 := by
    unfold count
    apply Finset.sum_eq_zero
    intro x _
    simp [no x]
  have eqn := mass f g
  omega

def flip {α : Type*} (f : α → Bool) (p : α × Bool) := xor (f p.1) p.2

theorem flip_balanced {α : Type*} [Fintype α] (f : α → Bool) :
    count (flip f) = Fintype.card α := by
  classical
  unfold count
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, flip]
  trans ∑ _ : α, 1
  · apply sum_congr rfl
    intro x _
    cases f x <;> decide
  · simp

theorem flip_joint {α : Type*} [Fintype α] (f g : α → Bool) :
    count (fun p => flip f p && flip g p) =
      count (fun x => f x && g x) + count (fun x => !(f x || g x)) := by
  classical
  unfold count
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [Fintype.sum_bool, flip]
  cases f x <;> cases g x <;> decide

theorem decode_balanced_count {α : Type*} [Fintype α] (f g : α → Bool) :
    count (fun p => flip f p && flip g p) + count f + count g =
      2 * count (fun x => f x && g x) + Fintype.card α := by
  rw [flip_joint]
  have eqn := mass f g
  omega

def padded {α Z : Type*} [Zero Z] [DecidableEq Z] (f : α → Bool)
    (choice : Z → Bool) (p : α × Z) : Bool :=
  if p.2 = 0 then f p.1 else choice p.2

theorem padded_joint {α Z : Type*} [Zero Z] [DecidableEq Z] (f g : α → Bool)
    (choice : Z → Bool) (p : α × Z) :
    (padded f choice p && padded g (fun z => !(choice z)) p) =
      (decide (p.2 = 0) && (f p.1 && g p.1)) := by
  by_cases h : p.2 = 0 <;> simp [padded, h]

theorem padded_joint_count {α Z : Type*} [Fintype α] [Fintype Z] [Zero Z] [DecidableEq Z]
    (f g : α → Bool) (choice : Z → Bool) :
    count (fun p => padded f choice p && padded g (fun z => !(choice z)) p) =
    count (fun x => f x && g x) := by
  classical
  unfold count
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simp_rw [padded_joint]
  trans ∑ z : Z, if z = 0 then (f x && g x).toNat else 0
  · apply sum_congr rfl
    intro z _
    by_cases hz : z = 0 <;> simp [hz]
  · simp

def gate {α : Type*} (f : α → Bool) (p : α × Bool) : Bool :=
  f p.1 && !p.2

theorem gate_joint_count {α : Type*} [Fintype α] (f g : α → Bool) :
    count (fun p => gate f p && gate g p) = count (fun x => f x && g x) := by
  unfold count
  rw [Fintype.sum_prod_type]
  simp [gate]

theorem known_quarter {α : Type*} (f g : α → Bool) (x : α) :
    (flip (gate f) ((x, true), true) && flip (gate g) ((x, true), true)) = true := by
  simp [flip, gate]

/-- Exact certificate tested on the representative edges of the first scan.
Only reached states have obligations. A state may include its layer index. -/
theorem complement_iff_edges {σ β : Type*} (step : σ → β → σ) (root : σ)
    (accept : σ → Bool) (other : List β → Bool) (m : ℕ)
    (rep : ℕ → σ → List β) (empty : rep 0 root = [])
    (valid : ∀ u : List β, (rep u.length (u.foldl step root)).length = u.length ∧
      (rep u.length (u.foldl step root)).foldl step root = u.foldl step root) :
    (∀ w : List β, w.length = m → other w = !(accept (w.foldl step root))) ↔
    ((∀ (u : List β) (b : β) (v : List β), u.length + 1 + v.length = m →
        other (rep u.length (u.foldl step root) ++ b :: v) =
        other (rep (u.length + 1) (step (u.foldl step root) b) ++ v)) ∧
     (∀ u : List β, u.length = m →
        other (rep u.length (u.foldl step root)) = !(accept (u.foldl step root)))) := by
  constructor
  · intro correct
    constructor
    · intro u b v len
      obtain ⟨len₁, st₁⟩ := valid u
      have h := valid (u ++ [b])
      simp only [List.length_append, List.length_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil] at h
      obtain ⟨len₂, st₂⟩ := h
      rw [correct _ (by simp [len₁]; omega), correct _ (by simpa [len₂] using len)]
      simp [List.foldl_append, st₁, st₂]
    · intro u len
      obtain ⟨len₁, st₁⟩ := valid u
      rw [correct _ (len₁.trans len), st₁]
  · rintro ⟨edge, leaf⟩ w hw
    have inv (u v : List β) (len : u.length + v.length = m) :
        other (u ++ v) = other (rep u.length (u.foldl step root) ++ v) := by
      induction u using List.reverseRecOn generalizing v with
      | nil => simp [empty]
      | append_singleton u b ih =>
        simp only [List.length_append, List.length_singleton] at len
        simp only [List.length_append, List.length_singleton, List.foldl_append,
          List.foldl_cons, List.foldl_nil, List.append_assoc, List.singleton_append]
        exact (ih (b :: v) (by simp; omega)).trans (edge u b v len)
    simpa using (inv w [] (by simpa using hw)).trans (by simpa using leaf w hw)

#print axioms mass
#print axioms excess_forces_common
#print axioms flip_balanced
#print axioms flip_joint
#print axioms decode_balanced_count
#print axioms padded_joint
#print axioms padded_joint_count
#print axioms gate_joint_count
#print axioms known_quarter
#print axioms complement_iff_edges
end ScanMarginalDeficit
