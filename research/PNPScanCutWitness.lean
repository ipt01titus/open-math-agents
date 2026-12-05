import Mathlib

/-! A matching across a cut can encode distinct residual functions for graph covers.
The same graph has a direct extension test for arbitrary pins. -/
namespace ScanCutWitness

variable {V : Type*} (G : SimpleGraph V)
def Safe (Z : Set V) := ∀ u ∈ Z, ∀ v ∈ Z, ¬ G.Adj u v

theorem extend_pins (off on_ : Set V) :
    (∃ z, off ⊆ z ∧ Disjoint z on_ ∧ Safe G z) ↔ Disjoint off on_ ∧ Safe G off := by
  constructor
  · rintro ⟨z, sub, hdis, hsafe⟩
    exact ⟨hdis.mono_left sub, fun a ha b hb => hsafe a (sub ha) b (sub hb)⟩
  · rintro ⟨hd, hs⟩
    exact ⟨off, Set.Subset.rfl, hd, hs⟩

variable {J : Type*}
def offBits (a : J → V) (w : J → Bool) : Set V := {v | ∃ j, w j = true ∧ a j = v}

theorem probe_decodes (a b : J → V) (ha : ∀ i j, ¬ G.Adj (a i) (a j))
    (cross : ∀ i j, G.Adj (a i) (b j) ↔ i = j) (w : J → Bool) (j : J) :
    Safe G (offBits a w ∪ {b j}) ↔ w j = false := by
  constructor
  · intro hs
    cases hw : w j with
    | false => rfl
    | true =>
      exact False.elim (hs (a j) (Or.inl ⟨j, hw, rfl⟩) (b j) (Or.inr rfl) ((cross j j).mpr rfl))
  · intro hw x hx y hy
    rcases hx with ⟨i, hi, rfl⟩ | hx <;> rcases hy with ⟨k, hk, rfl⟩ | hy
    · exact ha i k
    · change y = b j at hy
      subst y
      intro he
      have eq := (cross i j).mp he
      subst i
      simp [hw] at hi
    · change x = b j at hx
      subst x
      intro he
      have hh := (cross k j).mp he.symm
      subst k
      simp [hw] at hk
    · change x = b j at hx
      change y = b j at hy
      subst x; subst y
      exact G.loopless.irrefl _

/-- A deterministic summary that answers all suffix probes has a distinct state
for each prefix pattern. This statement puts no limit on how transition tables
were preprocessed. The factorization through the cut is the model restriction. -/
theorem state_bound {k : ℕ} {S : Type*} [Fintype S] (a b : Fin k → V)
    (ha : ∀ i j, ¬ G.Adj (a i) (a j)) (cross : ∀ i j, G.Adj (a i) (b j) ↔ i = j)
    (state : (Fin k → Bool) → S) (test : S → Fin k → Prop)
    (works : ∀ w j, test (state w) j ↔ Safe G (offBits a w ∪ {b j})) :
    2^k ≤ Fintype.card S := by
  have inj : Function.Injective state := by
    intro w w' he
    funext j
    have e : (w j = false) ↔ (w' j = false) := by
      rw [← probe_decodes G a b ha cross w j, ← works,
          ← probe_decodes G a b ha cross w' j, ← works, he]
    cases hw : w j <;> cases hw' : w' j <;> simp_all
  simpa using Fintype.card_le_of_injective state inj

#print axioms state_bound
#print axioms extend_pins
end ScanCutWitness
