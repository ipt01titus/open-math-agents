import Mathlib

/-! A sequence of transformations of a two-element state space has at most
one feasible last-reset case for each input word. Steps are listed newest first. -/
namespace ClockTwoStates

def reset (f : Bool → Bool) := f false == f true

theorem flip_form (f : Bool → Bool) (q : Bool) :
    f q = if reset f then f false else (q ^^ f false) := by
  cases q <;> cases h0 : f false <;> cases h1 : f true <;> simp [reset, h0, h1]

def output (start : Bool) : List (Bool → Bool) → Bool
  | [] => start
  | f :: fs => f (output start fs)

/-- First candidate selects the current transition as last reset. All other
candidates can survive only when the current transition is a permutation. -/
def candidates (start : Bool) : List (Bool → Bool) → List (Option Bool)
  | [] => [some start]
  | f :: fs =>
    (if reset f then some (f false) else none) ::
      (candidates start fs).map (fun c =>
        if reset f then none else c.map (fun q => q ^^ f false))

theorem number_of_cases (start : Bool) (fs : List (Bool → Bool)) :
    (candidates start fs).length = fs.length + 1 := by
  induction fs <;> simp [candidates, *]

theorem exact_candidate (start : Bool) (fs : List (Bool → Bool)) (b : Bool) :
    some b ∈ candidates start fs ↔ b = output start fs := by
  induction fs generalizing b with
  | nil => simp [candidates, output]
  | cons f fs ih =>
    rw [output, flip_form f]
    cases hr : reset f with
    | true => simp [candidates, hr, eq_comm]
    | false =>
      simp only [candidates, hr, Bool.false_eq_true, if_false, List.mem_cons,
        Option.some_ne_none, false_or, List.mem_map]
      constructor
      · rintro ⟨c, hc, he⟩
        cases c with
        | none => simp at he
        | some a =>
          have ha := (ih a).mp hc
          simpa [ha, eq_comm] using he
      · intro he
        exact ⟨some (output start fs), (ih _).mpr rfl, by simp [he]⟩

/-- Unary effects may rule out a bit value. Admissible contributions add modulo two. -/
def addEffect : Option Bool → Option Bool → Option Bool
  | some a, some b => some (a ^^ b)
  | _, _ => none

theorem swapEffect (a b c : Option Bool) :
    addEffect a (addEffect b c) = addEffect b (addEffect a c) := by
  cases a with
  | none => cases b <;> cases c <;> rfl
  | some a =>
    cases b with
    | none => cases c <;> rfl
    | some b =>
      cases c with
      | none => rfl
      | some c => cases a <;> cases b <;> cases c <;> rfl

theorem reorder_effects {xs ys : List (Option Bool)} (h : xs.Perm ys) (base : Option Bool) :
    xs.foldr addEffect base = ys.foldr addEffect base := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, ih]
  | swap => exact swapEffect _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

variable {V : Type*}
structure Instruction (V : Type*) where
  var : V
  step : Bool → Bool → Bool   -- input, then current state

structure LastCase (V : Type*) where
  base : Bool
  effects : List (V × (Bool → Option Bool))

def LastCase.eval (w : V → Bool) (c : LastCase V) :=
  (c.effects.map (fun (v, f) => f (w v))).foldr addEffect (some c.base)

def term (f : Instruction V) (isLast : Bool) : V × (Bool → Option Bool) :=
  (f.var, fun b => if reset (f.step b) == isLast then some (f.step b false) else none)

/-- Construct the cases from instructions alone, before choosing a word. -/
def split (start : Bool) : List (Instruction V) → List (LastCase V)
  | [] => [⟨start, []⟩]
  | f :: fs => ⟨false, [term f true]⟩ ::
      (split start fs).map (fun c => ⟨c.base, term f false :: c.effects⟩)

theorem split_length (start : Bool) (fs : List (Instruction V)) :
    (split start fs).length = fs.length + 1 := by induction fs <;> simp [split, *]

theorem split_correct (w : V → Bool) (start : Bool) (fs : List (Instruction V)) :
    (split start fs).map (LastCase.eval w) =
    candidates start (fs.map (fun f => f.step (w f.var))) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [split, List.map_cons, candidates, List.map_map, ← ih]
    congr 1
    · cases h : reset (f.step (w f.var)) <;> simp [LastCase.eval, term, h, addEffect]
    · apply List.map_congr_left
      intro c _
      simp only [Function.comp_apply, LastCase.eval, List.map_cons, List.foldr_cons, term]
      cases h : reset (f.step (w f.var)) <;>
        cases e : (List.map (fun (v, g) => g (w v)) c.effects).foldr addEffect (some c.base) <;>
        simp [addEffect, Bool.xor_comm]

theorem symbolic_solution (w : V → Bool) (start : Bool) (fs : List (Instruction V)) (b : Bool) :
    (∃ c ∈ split start fs, c.eval w = some b) ↔
      b = output start (fs.map (fun f => f.step (w f.var))) := by
  rw [← exact_candidate, ← split_correct]
  exact List.mem_map.symm

#print axioms split_length
#print axioms reorder_effects
#print axioms symbolic_solution
#print axioms flip_form
#print axioms number_of_cases
#print axioms exact_candidate
end ClockTwoStates
