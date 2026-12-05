import Mathlib

/-! Exact state updates for the clause and equality scans. A live state carries
one Boolean bit. Both scans start in live false and accept exactly live false.
The third state is an absorbing failure. -/
namespace ScanThreeStates

abbrev Q := Option Bool

def mark (q : Q) (hit : Bool) : Q := q.map (fun x => x || hit)

def delimiter : Q → Q
  | some true => some false
  | _ => none

def clauseStep (q : Q) (l : List Bool) := delimiter (l.foldl mark q)

theorem marked (l : List Bool) (x : Bool) :
    l.foldl mark (some x) = some (x || l.any id) := by
  induction l generalizing x with
  | nil => simp
  | cons b l ih =>
    simp [List.foldl_cons, mark, ih, Bool.or_assoc]

theorem deadMark (l : List Bool) : l.foldl mark none = none := by
  induction l with
  | nil => rfl
  | cons b l ih => exact ih

theorem clauseBlock (l : List Bool) :
    clauseStep (some false) l = (if l.any id then some false else none) := by
  rw [clauseStep, marked]
  cases l.any id <;> rfl

def keep (q : Q) (b : Bool) : Q := q.bind (fun x => if x = b then some x else none)

def groupStep (q : Q) (g : Bool × List Bool × Bool) : Q :=
  let first := q.map (fun _ => g.1)
  (keep (g.2.1.foldl keep first) g.2.2).map (fun _ => false)

theorem deadKeep (l : List Bool) : l.foldl keep none = none := by
  induction l with
  | nil => rfl
  | cons b l ih => exact ih

theorem kept (l : List Bool) (x : Bool) :
    l.foldl keep (some x) = if ∀ b ∈ l, x = b then some x else none := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases h : x=b
    · simp [List.foldl_cons, keep, h] at ih ⊢
      exact ih
    · simp [List.foldl_cons, keep, h, deadKeep]

def coherent (g : Bool × List Bool × Bool) : Prop :=
  (∀ b ∈ g.2.1, g.1 = b) ∧ g.1 = g.2.2

instance (g : Bool × List Bool × Bool) : Decidable (coherent g) := by
  unfold coherent
  infer_instance

theorem groupBlock (g : Bool × List Bool × Bool) :
    groupStep (some false) g = if coherent g then some false else none := by
  rcases g with ⟨x,l,z⟩
  simp only [groupStep,Option.map_some,kept,coherent]
  split_ifs <;> simp_all [keep]

theorem allBlocks {α : Type*} (step : Q → α → Q) (ok : α → Prop)
    [DecidablePred ok] (bad : ∀ a, step none a = none)
    (live : ∀ a, step (some false) a = if ok a then some false else none)
    (blocks : List α) :
    blocks.foldl step (some false) = some false ↔ ∀ a ∈ blocks, ok a := by
  have stuck (l : List α) : l.foldl step none = none := by
    induction l with
    | nil => rfl
    | cons h t ih => simpa [List.foldl_cons,bad] using ih
  induction blocks with
  | nil => simp
  | cons h t ih =>
    by_cases hh : ok h <;> simp [List.foldl_cons,live,hh,ih,stuck]

theorem clauseScan (blocks : List (List Bool)) :
    blocks.foldl clauseStep (some false) = some false ↔ ∀ l ∈ blocks, l.any id = true := by
  apply allBlocks
  · intro l; simp [clauseStep, deadMark, delimiter]
  · intro l; exact clauseBlock l

theorem equalityScan (groups : List (Bool × List Bool × Bool)) :
    groups.foldl groupStep (some false) = some false ↔ ∀ g ∈ groups, coherent g := by
  apply allBlocks
  · intro g; simp [groupStep,deadKeep,keep]
  · exact groupBlock

#print axioms clauseScan
#print axioms equalityScan
end ScanThreeStates
