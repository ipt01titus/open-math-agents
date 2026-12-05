import Std

namespace SudokuChainThreshold

def Included {α : Type} (s t : α → Prop) : Prop := ∀ x, s x → t x

def Minimal {α : Type} (proper : (α → Prop) → Prop) (s : α → Prop) : Prop :=
  proper s ∧ ∀ t, Included t s → proper t → Included s t

theorem noSecondMinimal {α : Type} {proper : (α → Prop) → Prop}
    {s t : α → Prop} (prev : Minimal proper s)
    (sub : Included s t) (strict : ¬ Included t s) : ¬ Minimal proper t :=
  fun later => strict (later.2 s sub prev.1)

def Agrees {α β : Type} (native other : α → β) (clues : α → Prop) : Prop :=
  ∀ c, clues c → other c = native c

/-- Two legal grids agreeing on a chain member agree on every earlier member. -/
theorem witnessForPrefix {α β : Type} {native other : α → β} {small big : α → Prop}
    (sub : Included small big) (h : Agrees native other big) : Agrees native other small :=
  fun c hc => h c (sub c hc)

/-- A clue implied by the rest of a puzzle is also implied in every extension. -/
theorem impliedForSuffix {α β : Type} (legal : (α → β) → Prop)
    (g : α → β) (s t : α → Prop) (x : α) (sub : Included s t)
    (forced : ∀ a, legal a → Agrees g a (fun c => s c ∧ c ≠ x) → a x = g x) :
    ∀ a, legal a → Agrees g a (fun c => t c ∧ c ≠ x) → a x = g x := by
  intro a ha agree
  exact forced a ha (fun c h => agree c ⟨sub c h.1, h.2⟩)

/-- If a disjoint list partition has at most one hit per block, counting
    hits in its concatenation equals counting blocks with any hit. -/
theorem hitBlocks {α : Type} (p : α → Bool) (blocks : List (List α))
    (thin : ∀ b ∈ blocks, b.countP p ≤ 1) :
    blocks.flatten.countP p = blocks.countP (fun b => 0 < b.countP p) := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    have hb := thin b (by simp)
    have ht : ∀ t ∈ bs, t.countP p ≤ 1 := fun t h => thin t (by simp [h])
    simp only [List.flatten_cons, List.countP_append, List.countP_cons, ih ht]
    by_cases h : 0 < b.countP p
    · have h1 : b.countP p = 1 := by omega
      simp only [h1, decide_true, Nat.zero_lt_one, if_true]
      omega
    · have h0 : b.countP p = 0 := by omega
      simp only [h0, Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, Nat.add_zero, Nat.zero_add]

/-- If there are m certified empty choices per draw, the number of ordered
    n-tuples consisting only of these choices is m^n. -/
theorem emptyTuples (m : Nat) (ways : Nat → Nat) (base : ways 0 = 1)
    (step : ∀ n, ways (n+1) = ways n * m) (n : Nat) : ways n = m^n := by
  induction n with
  | zero => simpa using base
  | succ k ih => rw [step, ih, Nat.pow_succ]

/-- The native grid is understood to be legal. A mask determines it when
    every legal completion agreeing on that mask equals the native grid. -/
def Determines {α β : Type} (legal : (α → β) → Prop) (g : α → β) (s : α → Prop) : Prop :=
  ∀ a, legal a → Agrees g a s → a = g

theorem notMinimalOfForced {α β : Type} (legal : (α → β) → Prop)
    (g : α → β) (s : α → Prop) (x : α) (hx : s x)
    (forced : ∀ a, legal a → Agrees g a (fun c => s c ∧ c ≠ x) → a x = g x) :
    ¬ Minimal (Determines legal g) s := by
  intro minimal
  have det : Determines legal g (fun c => s c ∧ c ≠ x) := by
    intro a ha agree
    apply minimal.1 a ha
    intro c hc
    by_cases eq : c = x
    · subst c
      exact forced a ha agree
    · exact agree c ⟨hc, eq⟩
  exact (minimal.2 _ (fun _ h => h.1) det x hx).2 rfl

/-- A competing grid through the last prefix member and a forced clue
    in the first suffix member certify every member covered by the split. -/
theorem certifiedEmpty {α β : Type} (legal : (α → β) → Prop) (g a : α → β)
    (lastBefore firstAfter member : α → Prop) (x : α) (hx : firstAfter x)
    (split : Included member lastBefore ∨ Included firstAfter member)
    (ha : legal a) (distinct : a ≠ g) (alt : Agrees g a lastBefore)
    (forced : ∀ b, legal b → Agrees g b (fun c => firstAfter c ∧ c ≠ x) → b x = g x) :
    ¬ Minimal (Determines legal g) member := by
  rcases split with before | after
  · intro hm
    exact distinct (hm.1 a ha (witnessForPrefix before alt))
  · exact notMinimalOfForced legal g member x (after x hx)
      (impliedForSuffix legal g firstAfter member x after forced)

end SudokuChainThreshold

#print axioms SudokuChainThreshold.noSecondMinimal
#print axioms SudokuChainThreshold.witnessForPrefix
#print axioms SudokuChainThreshold.impliedForSuffix
#print axioms SudokuChainThreshold.hitBlocks
#print axioms SudokuChainThreshold.emptyTuples

#print axioms SudokuChainThreshold.notMinimalOfForced
#print axioms SudokuChainThreshold.certifiedEmpty
