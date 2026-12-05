import Mathlib
/-! Pairwise OR rows, capped equal incidence groups, and freshness at a DAG merge. -/
namespace ScanReadCaps
inductive S | yes | no | dead deriving DecidableEq

def store : Bool → S | true => .yes | false => .no
def reset : S → S | .dead => .dead | _ => .yes
def openBit (cap b : Bool) : S := if b && !cap then .dead else store b
def follow (s : S) (b : Bool) := if s = store b then s else .dead
def groupRun (cap b : Bool) (tail : List Bool) := reset (tail.foldl follow (openBit cap b))
theorem die (xs : List Bool) : xs.foldl follow .dead = .dead := by
  induction xs with
  | nil => rfl
  | cons h t ih => cases h <;> simpa [follow,store] using ih
theorem agree (b : Bool) (xs : List Bool) : xs.foldl follow (store b) =
    if ∀ y ∈ xs, y = b then store b else .dead := by
  induction xs with
  | nil => simp
  | cons h xs ih =>
    cases b <;> cases h <;> simp [follow,store,die] at ih ⊢ <;> assumption
theorem group_ok (cap b : Bool) (xs : List Bool) : groupRun cap b xs = .yes ↔
    (b=true → cap=true) ∧ ∀ y ∈ xs, y=b := by
  unfold groupRun openBit
  split
  · rw [die]
    cases b <;> cases cap <;> simp_all [reset]
  · rw [agree]
    split <;> cases b <;> cases cap <;> simp_all [store,reset]

variable {I E : Type} (src dst : E → I)
def Cover (p : I → Bool) := ∀ e, p (src e) = true ∨ p (dst e) = true

theorem raw_relation (p : I → Bool) :
    (∃ w : E → Bool × Bool, (∀ e, (w e).1 = true ∨ (w e).2 = true) ∧
      ∀ i, ∃ b : Bool, (b=true → p i=true) ∧
        ∀ e, (src e=i → (w e).1=b) ∧ (dst e=i → (w e).2=b)) ↔ Cover src dst p := by
  constructor
  · rintro ⟨w,ok,groups⟩ e
    rcases ok e with l | r
    · obtain ⟨b,h,g⟩ := groups (src e)
      exact Or.inl (h (((g e).1 rfl).symm.trans l))
    · obtain ⟨b,h,g⟩ := groups (dst e)
      exact Or.inr (h (((g e).2 rfl).symm.trans r))
  · intro h
    exact ⟨fun e => (p (src e),p (dst e)),h,fun i =>
      ⟨p i,id,fun _ => ⟨congrArg p,congrArg p⟩⟩⟩

/-- A new entry into the future/past intersection has not been read or prefetched.
At each original node every bit already probed belongs to its syntactic past. -/
theorem fresh_cache {P F P' F' : Set I} {x q : I} (future : F' ⊆ F)
    (hx : x ∈ P' ∩ F') (newBit : x ∉ P ∩ F) (different : x ≠ q) :
    x ∉ P ∪ {q} := by
  rintro (old | same)
  · exact newBit ⟨old,future hx.2⟩
  · exact different same

theorem uncached_query {P F : Set I} {q : I} (future : q ∈ F) (fresh : q ∉ P ∩ F) :
    q ∉ P := fun old => fresh ⟨old,future⟩

#print axioms group_ok
#print axioms raw_relation
#print axioms fresh_cache
end ScanReadCaps
