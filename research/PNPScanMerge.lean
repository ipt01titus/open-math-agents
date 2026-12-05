import Mathlib

/-! Clause evaluation with three column maps. The scan starts pending. Each
completed clause either restores the pending state or leaves permanent failure. -/
namespace ScanMerge

inductive State where | dead | pending | satisfied
  deriving DecidableEq
open State

def cycle : State → State
  | dead => pending | pending => satisfied | satisfied => dead

def merge : State → State
  | dead => dead | pending => satisfied | satisfied => satisfied

def literal (s : State) (bit : Bool) : State :=
  if bit then merge s else s

def delimiter (s : State) : State := cycle (merge (cycle s))

theorem delimiter_table :
    delimiter dead = dead ∧ delimiter pending = dead ∧ delimiter satisfied = pending := by decide

theorem clause (bits : List Bool) :
    (bits.foldl literal dead = dead) ∧ (bits.foldl literal satisfied = satisfied) ∧
    (bits.foldl literal pending = if bits.any id then satisfied else pending) := by
  induction bits with
  | nil => simp
  | cons b bs ih =>
    rcases ih with ⟨hd,hs,hp⟩
    cases b <;> simp [List.foldl_cons, literal, merge, List.any_cons, hd, hs, hp]

def run : State → List (List Bool) → State
  | s, [] => s
  | s, c :: cs => run (delimiter (c.foldl literal s)) cs

theorem formula (cs : List (List Bool)) :
    run dead cs = dead ∧ run pending cs =
      (if cs.all (fun bs => bs.any id) then pending else dead) := by
  induction cs with
  | nil => simp [run]
  | cons c cs ih =>
    obtain ⟨hd,_,hp⟩ := clause c
    cases e : c.any id <;> simp [run, hd, hp, delimiter, cycle, merge, ih, List.all_cons, e]

/-- Every singular column with two images can serve as the merging primitive,
after permuting state labels on the input and output sides. -/
def distinct (a b c : Fin 3) : Bool := decide (a ≠ b ∧ a ≠ c ∧ b ≠ c)
def select (a b c x : Fin 3) : Fin 3 := if x = 0 then a else if x = 1 then b else c

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem normalize_merge : ∀ a b c : Fin 3, distinct a b c = false → ¬(a=b ∧ b=c) →
    ∃ i j k u v w : Fin 3, distinct i j k = true ∧ distinct u v w = true ∧
      select u v w (select a b c i) = 0 ∧
      select u v w (select a b c j) = 2 ∧
      select u v w (select a b c k) = 2 := by decide

#print axioms formula
#print axioms normalize_merge
end ScanMerge
