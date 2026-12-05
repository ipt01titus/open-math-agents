import Mathlib

/-! Inspectable guards for a clock that raises an alarm at an accepting assignment.
The first theorem evaluates satisfiability of decomposable NNF. The second construction
uses an acyclic program with explicit, shared numerical references. -/
namespace ClockPrograms
universe u
variable {V : Type u} [DecidableEq V]

inductive Formula (V : Type u) where
  | constant (b : Bool)
  | literal (v : V) (b : Bool)
  | both (a b : Formula V)
  | either (a b : Formula V)

namespace Formula
def vars : Formula V → Finset V
  | .constant _ => ∅
  | .literal v _ => {v}
  | .both a b | .either a b => vars a ∪ vars b

def eval (x : V → Bool) : Formula V → Bool
  | .constant b => b
  | .literal v b => x v == b
  | .both a b => eval x a && eval x b
  | .either a b => eval x a || eval x b

theorem agree (x y : V → Bool) (f : Formula V)
    (h : ∀ v ∈ f.vars, x v = y v) : f.eval x = f.eval y := by
  induction f with
  | constant => rfl
  | literal v b => simp [eval, h v (by simp [vars])]
  | both a b ha hb | either a b ha hb =>
    simp [eval, ha (fun v hv => h v (Finset.mem_union_left _ hv)),
      hb (fun v hv => h v (Finset.mem_union_right _ hv))]

def decomp : Formula V → Prop
  | .constant _ | .literal .. => True
  | .either a b => decomp a ∧ decomp b
  | .both a b => decomp a ∧ decomp b ∧ Disjoint a.vars b.vars

def satFlag : Formula V → Bool
  | .constant b => b
  | .literal .. => true
  | .both a b => satFlag a && satFlag b
  | .either a b => satFlag a || satFlag b

theorem satFlag_correct (f : Formula V) (h : f.decomp) :
    f.satFlag = true ↔ ∃ x : V → Bool, f.eval x = true := by
  induction f with
  | constant b => cases b <;> simp [satFlag, eval]
  | literal v b => exact ⟨fun _ => ⟨fun _ => b, by simp [eval]⟩, fun _ => rfl⟩
  | either a b ha hb =>
    simp only [satFlag, eval, Bool.or_eq_true, ha h.1, hb h.2, exists_or]
  | both a b ha hb =>
    simp only [satFlag, eval, Bool.and_eq_true, ha h.1, hb h.2.1]
    constructor
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      let z : V → Bool := fun v => if v ∈ a.vars then x v else y v
      refine ⟨z, (agree z x a ?_).trans hx, (agree z y b ?_).trans hy⟩
      · intro v hv; simp [z, hv]
      · intro v hv
        have hn : v ∉ a.vars := fun hv' => Finset.disjoint_left.mp h.2.2 hv' hv
        simp [z, hn]
    · rintro ⟨x, hx, hy⟩
      exact ⟨⟨x, hx⟩, ⟨x, hy⟩⟩
end Formula

omit [DecidableEq V]

structure Lit (V : Type u) where
  var : V
  sign : Bool

def Lit.holds (x : V → Bool) (l : Lit V) := x l.var == l.sign

structure Test (V : Type u) where
  guard : Lit V
  yes : Nat
  no : Nat

abbrev Prog (V : Type u) := List (Test V)
abbrev CNF (V : Type u) := List (List (Lit V))
def nextId (p : Prog V) := p.length + 2

/-- Nodes are added at the head. All older identifiers remain stable. -/
def value (x : V → Bool) : Prog V → Nat → Bool
  | [], i => decide (i = 1)
  | h :: p, i =>
    if i = nextId p then
      if h.guard.holds x then value x p h.yes else value x p h.no
    else value x p i

theorem stable (x : V → Bool) (p : Prog V) (h : Test V) {i : Nat} (hi : i < nextId p) :
    value x (h :: p) i = value x p i := by simp [value, Nat.ne_of_lt hi]

def wellFormed : Prog V → Prop
  | [] => True
  | h :: p => wellFormed p ∧ h.yes < nextId p ∧ h.no < nextId p

/-- Compile a clause with continuation dest, and reference 0 for failure. -/
def clause (p : Prog V) (dest : Nat) : List (Lit V) → Prog V × Nat
  | [] => (p, 0)
  | l :: ls =>
    let (tailProg, tailRoot) := clause p dest ls
    (⟨l, dest, tailRoot⟩ :: tailProg, nextId tailProg)

theorem clause_spec (x : V → Bool) (p : Prog V) (dest : Nat) (ls : List (Lit V))
    (hw : wellFormed p) (hd : dest < nextId p) (hz : value x p 0 = false) :
    let (q, root) := clause p dest ls
    q.length = p.length + ls.length ∧ wellFormed q ∧ root < nextId q ∧
    (∀ i < nextId p, value x q i = value x p i) ∧
    value x q root = (ls.any (Lit.holds x) && value x p dest) := by
  induction ls with
  | nil => simp [clause, hw, nextId, hz]
  | cons l ls ih =>
    generalize hqr : clause p dest ls = pair at *
    obtain ⟨q, r⟩ := pair
    rcases ih with ⟨hlen, hwq, hr, old, heval⟩
    have grow : nextId p ≤ nextId q := by simp [nextId, hlen]
    have dst := lt_of_lt_of_le hd grow
    simp only [clause, hqr, List.length_cons, wellFormed, List.any_cons]
    refine ⟨by omega, ⟨hwq, dst, hr⟩, ?_, ?_, ?_⟩
    · simp [nextId]
    · intro i hi
      exact (stable x q _ (lt_of_lt_of_le hi grow)).trans (old i hi)
    · simp only [value, if_true, old dest hd, heval]
      cases l.holds x <;> simp

def compile : CNF V → Prog V × Nat
  | [] => ([], 1)
  | c :: cs =>
    let (p, dest) := compile cs
    clause p dest c

def countLits (cs : CNF V) := (cs.map List.length).sum

theorem compile_spec (x : V → Bool) (cs : CNF V) :
    let (p, root) := compile cs
    p.length = countLits cs ∧ wellFormed p ∧ root < nextId p ∧ value x p 0 = false ∧
    value x p root = cs.all (fun c => c.any (Lit.holds x)) := by
  induction cs with
  | nil => simp [compile, countLits, wellFormed, nextId, value]
  | cons c cs ih =>
    generalize hp : compile cs = pair at *
    obtain ⟨p, dest⟩ := pair
    rcases ih with ⟨hlen, hw, hd, hz, he⟩
    have hc := clause_spec x p dest c hw hd hz
    generalize hq : clause p dest c = pair at hc
    obtain ⟨q, root⟩ := pair
    rcases hc with ⟨hqlen, hwq, hr, keep, hval⟩
    simp only [compile, hp, hq, List.all_cons]
    exact ⟨by simp [countLits, hqlen, hlen, Nat.add_comm], hwq, hr,
      (keep 0 (by simp [nextId])).trans hz, by rw [hval, he]⟩

/-- The gate expansion of a decision node uses disjoint OR branches. -/
theorem gate_expansion (l yes no : Bool) :
    ((l && yes) || (!l && no)) = (if l then yes else no) ∧
    ((l && yes) && (!l && no)) = false := by cases l <;> simp

#print axioms Formula.satFlag_correct
#print axioms compile_spec
#print axioms gate_expansion
end ClockPrograms
