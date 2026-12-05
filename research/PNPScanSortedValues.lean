import Mathlib

/-! A sequence of key/value pairs is globally consistent when each adjacent
pair is either strictly increasing in key or identical. The order can be
obtained by routing full records through switches. -/
namespace ScanSortedValues
variable {K V : Type*} [LinearOrder K]

def Precedes (a b : K × V) : Prop := a.1 < b.1 ∨ a = b

theorem precedes_trans (a b c : K × V) (hab : Precedes a b) (hbc : Precedes b c) :
    Precedes a c := by
  rcases hab with hab|rfl
  · rcases hbc with hbc|rfl
    · exact Or.inl (lt_trans hab hbc)
    · exact Or.inl hab
  · exact hbc

def Adj : List (K × V) → Prop
  | [] | [_] => True
  | a::b::t => Precedes a b ∧ Adj (b::t)

theorem all_pairs (xs : List (K × V)) (h : Adj xs) : xs.Pairwise Precedes := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b t =>
      obtain ⟨ab,hb⟩ := h
      have bt := ih hb
      refine List.pairwise_cons.mpr ⟨?_,bt⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|ht
      · exact ab
      · exact precedes_trans a b c ab ((List.pairwise_cons.mp bt).1 c ht)

def Consistent (xs : List (K × V)) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, a.1=b.1 → a.2=b.2

theorem pairwise_consistent (xs : List (K × V)) (h : xs.Pairwise Precedes) :
    Consistent xs := by
  induction xs with
  | nil => simp [Consistent]
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := List.pairwise_cons.mp h
    have head (b : K × V) (hb : b ∈ xs) (e : a.1=b.1) : a.2=b.2 := by
      rcases ha b hb with lt|rfl
      · exact ((ne_of_lt lt) e).elim
      · rfl
    intro b hb c hc eqn
    rcases List.mem_cons.mp hb with eb | hbt
    · subst b
      rcases List.mem_cons.mp hc with ec | hct
      · subst c; rfl
      · exact head c hct eqn
    · rcases List.mem_cons.mp hc with ec | hct
      · subst c; exact (head b hbt eqn.symm).symm
      · exact ih hx b hbt c hct eqn

theorem sort_certificate (source out : List (K × V)) (hp : source.Perm out)
    (adj : Adj out) : Consistent source := by
  intro a ha b hb e
  exact pairwise_consistent out (all_pairs out adj) a (hp.mem_iff.mp ha)
    b (hp.mem_iff.mp hb) e

omit [LinearOrder K] in
theorem assignment [Nonempty V] (xs : List (K × V)) :
    Consistent xs ↔ ∃ x : K → V, ∀ a ∈ xs, x a.1 = a.2 := by
  classical
  constructor
  · intro hc
    let x (k : K) := if h : ∃ v, (k,v) ∈ xs then Classical.choose h else Classical.ofNonempty
    refine ⟨x,?_⟩
    rintro ⟨k,v⟩ hv
    have hex : ∃ v, (k,v) ∈ xs := ⟨v,hv⟩
    simpa [x,hex] using hc (k,Classical.choose hex) (Classical.choose_spec hex) (k,v) hv rfl
  · rintro ⟨x,h⟩ a ha b hb e
    simp only [← h a ha, ← h b hb, e]

#print axioms sort_certificate
#print axioms assignment
end ScanSortedValues
