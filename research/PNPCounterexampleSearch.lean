import FormalConjectures.Millennium.PvsNP
import Mathlib.Computability.Halting
import Std.Sat.CNF.Basic

/-!
# Testing a proposed decider by looking for its first wrong answer

Credit: @ipt01titus. The raw-code example uses Kleene's second recursion theorem.
Clocked and unclocked counterexample functions are distinguished, for example,
by F. A. Doria, "Fast-Growing Functions and the P vs. NP Question" (2007).
The SAT component formalizes the usual binary self-reduction, executable local
fault certificates, and two explicit test families. In particular
`SAT.plain_exact_iff_no_violation` refers to an arbitrary ordinary CNF decision
candidate. The clocked bridge to the pinned class has explicit presentation
and computability premises. No running-time lower bound for SAT is proved.
-/

namespace OMA.CounterexampleSearch
open Nat.Partrec
open ComplexityTheory

/-- A header is a program run once on the fixed input zero to return a threshold.
A bound proposed for this header can itself be its output. -/
theorem self_budget (bound : Code → ℕ) (hb : Computable bound) :
    ∃ header : Code, Code.eval header 0 = Part.some (bound header) := by
  have hc : Computable (fun z : Code × ℕ => bound z.1) := hb.comp Computable.fst
  obtain ⟨header, eq⟩ := Code.fixed_point₂ (f := fun h _ => Part.some (bound h)) hc.partrec
  exact ⟨header, congrFun eq 0⟩

/-- On bitstrings, the candidate rejects just the all-zero word one bit longer than its header value.
Its target in this test is the constant-true language. -/
def thresholdAnswer (cutoff : ℕ) (x : List Bool) : Bool :=
  decide (x ≠ List.replicate (cutoff + 1) false)

/-- This wrapper first runs its header on the fixed empty numerical input.
Once the header returns, deciding the example requires only the bitstring length. -/
def rawAnswer (header : Code) (x : List Bool) : Part Bool :=
  (Code.eval header 0).map fun cutoff => thresholdAnswer cutoff x

theorem raw_tests_evaded (bound : Code → ℕ) (hb : Computable bound) :
    ∃ h : Code, Code.eval h 0 = Part.some (bound h) ∧
      (∀ x, rawAnswer h x = Part.some (thresholdAnswer (bound h) x)) ∧
      (∀ x : List Bool, x.length ≤ bound h → rawAnswer h x = Part.some true) ∧
      rawAnswer h (List.replicate (bound h + 1) false) = Part.some false := by
  obtain ⟨h,hh⟩ := self_budget bound hb
  refine ⟨h,hh,?_,?_,?_⟩
  · intro x
    simp [rawAnswer,hh]
  · intro x hx
    have ne : x ≠ List.replicate (bound h + 1) false := by
      intro eq
      rw [eq,List.length_replicate] at hx
      omega
    simp [rawAnswer,hh,thresholdAnswer,ne]
  · simp [rawAnswer,hh,thresholdAnswer]

/-- The unique word on which this candidate gives the wrong answer. -/
theorem raw_first_error (bound : Code → ℕ) (hb : Computable bound) :
    ∃ h : Code, ∀ x : List Bool,
      rawAnswer h x = Part.some false ↔ x = List.replicate (bound h + 1) false := by
  obtain ⟨h,hh,_,_,_⟩ := raw_tests_evaded bound hb
  exact ⟨h,fun x => by simp [rawAnswer,hh,thresholdAnswer]⟩

/-- For an effective, total error test, finding an error for every index is
equivalent to computing the least error for every index, without any time bound. -/
theorem least_error_iff (wrong : ℕ → ℕ → Prop) [DecidableRel wrong]
    (effective : ComputablePred (fun z : ℕ × ℕ => wrong z.1 z.2)) :
    (∀ i, ∃ n, wrong i n) ↔
      ∃ first : ℕ → ℕ, Computable first ∧
        ∀ i, wrong i (first i) ∧ ∀ n < first i, ¬ wrong i n := by
  constructor
  · intro all
    exact ⟨fun i => Nat.find (all i), Computable.find effective all,
      fun i => ⟨Nat.find_spec (all i),fun _ hn => Nat.find_min (all i) hn⟩⟩
  · rintro ⟨first,_,h⟩ i
    exact ⟨first i,(h i).1⟩

/-- Mathematical interface for a clocked presentation of the pinned class P.
Coverage and soundness concern the actual complexity class on binary strings.
Computability of the error test is a separate premise in the bridge below. -/
structure Presentation where
  run : ℕ → DecisionProblem
  sound : ∀ i, run i ∈ P
  cover : ∀ L ∈ P, ∃ i, run i = L

def wrongAt (A : Presentation) (L : DecisionProblem) (word : ℕ → List Bool)
    (i n : ℕ) : Prop := A.run i (word n) ≠ L (word n)

instance (A : Presentation) (L : DecisionProblem) (word : ℕ → List Bool) :
    DecidableRel (wrongAt A L word) := fun i n => inferInstanceAs (Decidable (A.run i (word n) ≠ L (word n)))

theorem outside_iff_all_fail (A : Presentation) (L : DecisionProblem)
    (word : ℕ → List Bool) (onto : Function.Surjective word) :
    L ∉ P ↔ ∀ i, ∃ n, wrongAt A L word i n := by
  constructor
  · intro out i
    by_contra! h
    apply out
    have he : A.run i = L := by
      funext x
      obtain ⟨n,rfl⟩ := onto x
      exact of_not_not (h n)
    exact he ▸ A.sound i
  · intro bad yes
    obtain ⟨i,hi⟩ := A.cover L yes
    obtain ⟨n,hn⟩ := bad i
    exact hn (congrFun hi (word n))

theorem outside_iff_computable_first (A : Presentation) (L : DecisionProblem)
    (word : ℕ → List Bool) (onto : Function.Surjective word)
    (eff : ComputablePred (fun z : ℕ × ℕ => wrongAt A L word z.1 z.2)) :
    L ∉ P ↔ ∃ first : ℕ → ℕ, Computable first ∧
      ∀ i, wrongAt A L word i (first i) ∧ ∀ n < first i, ¬ wrongAt A L word i n :=
  (outside_iff_all_fail A L word onto).trans (least_error_iff _ eff)

/-- A bridge to the exact root, with the presentation and effective tests explicit. -/
theorem separation_iff_first (forward : P ⊆ NP) (A : Presentation)
    (word : ℕ → List Bool) (onto : Function.Surjective word)
    (eff : ∀ L ∈ NP, ComputablePred (fun z : ℕ × ℕ => wrongAt A L word z.1 z.2)) :
    P ≠ NP ↔ ∃ L ∈ NP, ∃ first : ℕ → ℕ, Computable first ∧
      ∀ i, wrongAt A L word i (first i) ∧ ∀ n < first i, ¬ wrongAt A L word i n := by
  constructor
  · intro h
    have hrev : ¬ NP ⊆ P := fun rev => h (Set.Subset.antisymm forward rev)
    obtain ⟨L,hn,hp⟩ := Set.not_subset.mp hrev
    exact ⟨L,hn,(outside_iff_computable_first A L word onto (eff L hn)).mp hp⟩
  · rintro ⟨L,hn,h⟩ he
    exact (outside_iff_computable_first A L word onto (eff L hn)).mpr h (he ▸ hn)

/- A counterexample that can be checked using one satisfying assignment

For a fixed proposed SAT decider, ask only whether setting the next variable
to false leaves a satisfiable formula. Record every actual query. This standard
search-to-decision reduction never asks for a certificate of unsatisfiability.
-/
namespace SAT
open Std.Sat

def feasible {α : Type} (F : CNF α) : Prop := ∃ a : α → Bool, F.eval a = true

structure Walk (α : Type) where
  assignment : α → Bool
  queries : List (CNF α)

/-- Work with a finite variable list. The result also records all calls to D. -/
def walk {α : Type} [DecidableEq α] (D : CNF α → Bool) :
    List α → CNF α → Walk α
  | [], _ => ⟨fun _ => false, []⟩
  | i :: rest, F =>
    let query := F.add [(i,false)]
    let b := !(D query)
    let tail := walk D rest (F.add [(i,b)])
    ⟨fun j => if j=i then b else tail.assignment j, query :: tail.queries⟩

theorem query_count {α : Type} [DecidableEq α] (D : CNF α → Bool)
    (vars : List α) (F : CNF α) : (walk D vars F).queries.length = vars.length := by
  induction vars generalizing F with
  | nil => rfl
  | cons i rest ih => simp [walk,ih]

theorem query_size {α : Type} [DecidableEq α] (D : CNF α → Bool)
    (vars : List α) (F Q : CNF α) (mem : Q ∈ (walk D vars F).queries) :
    Q.clauses.size ≤ F.clauses.size + vars.length := by
  induction vars generalizing F with
  | nil => simp [walk] at mem
  | cons i rest ih =>
    simp only [walk,List.mem_cons] at mem
    rcases mem with rfl|hm
    · simp [CNF.add]
    · have h := ih _ hm
      simp only [CNF.add,Array.size_push] at h
      simpa only [List.length_cons] using (show Q.clauses.size ≤ F.clauses.size + (rest.length+1) by omega)

private theorem add_sat {α : Type} (F : CNF α) (i : α) (b : Bool) (a : α → Bool) :
    (F.add [(i,b)]).eval a = true ↔ a i = b ∧ F.eval a = true := by simp

private theorem next_feasible {α : Type} (F : CNF α) (i : α) (D : CNF α → Bool)
    (sat : feasible F) (ok : D (F.add [(i,false)]) = true ↔ feasible (F.add [(i,false)])) :
    feasible (F.add [(i,!(D (F.add [(i,false)])))]) := by
  cases h : D (F.add [(i,false)]) with
  | true => simpa [h] using ok.mp h
  | false =>
    obtain ⟨a,ha⟩ := sat
    have hi : a i = true := by
      cases hb : a i with
      | true => rfl
      | false =>
        have yes := ok.mpr ⟨a,(add_sat F i false a).mpr ⟨hb,ha⟩⟩
        simp [h] at yes
    exact ⟨a,(add_sat F i true a).mpr ⟨hi,ha⟩⟩

private theorem consistent {α : Type} [DecidableEq α] (D : CNF α → Bool)
    (vars : List α) (F : CNF α) (sat : feasible F)
    (ok : ∀ Q ∈ (walk D vars F).queries, D Q = true ↔ feasible Q) :
    ∃ a : α → Bool, F.eval a = true ∧ ∀ j ∈ vars, (walk D vars F).assignment j = a j := by
  induction vars generalizing F with
  | nil => obtain ⟨a,ha⟩ := sat; exact ⟨a,ha,by simp⟩
  | cons i rest ih =>
    let query := F.add [(i,false)]
    let b := !(D query)
    let child := F.add [(i,b)]
    have base := next_feasible F i D sat (ok query (by simp [walk,query]))
    have tail : ∀ Q ∈ (walk D rest child).queries, D Q = true ↔ feasible Q :=
      fun Q h => ok Q (List.mem_cons_of_mem _ h)
    obtain ⟨a,ha,hagree⟩ := ih child base tail
    obtain ⟨hi,hF⟩ := (add_sat F i b a).mp ha
    refine ⟨a,hF,?_⟩
    intro j hj
    by_cases h : j=i
    · subst j; simpa [walk,b,query] using hi.symm
    · have hm := (List.mem_cons.mp hj).resolve_left h
      simpa [walk,h,child,b,query] using hagree j hm

/-- A supplied satisfying assignment and a failed search yield an error on one
of the actual queries. The trace contains exactly n calls, each adding at most
n unit clauses to the input. -/
theorem failed_search_locates_error {n : ℕ} (D : CNF (Fin n) → Bool)
    (F : CNF (Fin n)) (w : Fin n → Bool) (valid : F.eval w = true)
    (failed : F.eval (walk D (List.finRange n) F).assignment = false) :
    ∃ Q ∈ (walk D (List.finRange n) F).queries,
      ¬ (D Q = true ↔ feasible Q) := by
  classical
  by_contra! h
  obtain ⟨a,ha,agree⟩ := consistent D (List.finRange n) F ⟨w,valid⟩ h
  have eq : (walk D (List.finRange n) F).assignment = a :=
    funext fun i => agree i (by simp)
  simp [eq,ha] at failed

/-- Variables are assigned in order. A certificate is a formula and a prefix
of at most n bits. At a full prefix, evaluation is completely explicit. -/
def valueAt {n : ℕ} (F : CNF (Fin n)) (p : List Bool) : Bool :=
  F.eval fun i => p[i.val]?.getD false

def completion {n : ℕ} (F : CNF (Fin n)) (p : List Bool) (remaining : ℕ) : Prop :=
  ∃ tail : List Bool, tail.length = remaining ∧ valueAt F (p ++ tail) = true

private theorem completion_leaf {n : ℕ} (F : CNF (Fin n)) (p : List Bool) :
    completion F p 0 ↔ valueAt F p = true := by simp [completion]

private theorem completion_split {n : ℕ} (F : CNF (Fin n)) (p : List Bool) (k : ℕ) :
    completion F p (k+1) ↔ completion F (p ++ [false]) k ∨ completion F (p ++ [true]) k := by
  constructor
  · rintro ⟨tail,hlen,ok⟩
    cases tail with
    | nil => simp at hlen
    | cons b tail =>
      have ht : tail.length=k := by simpa using hlen
      cases b
      · exact Or.inl ⟨tail,ht,by simpa using ok⟩
      · exact Or.inr ⟨tail,ht,by simpa using ok⟩
  · rintro (⟨tail,hl,hw⟩ | ⟨tail,hl,hw⟩)
    · exact ⟨false::tail,by simp [hl],by simpa using hw⟩
    · exact ⟨true::tail,by simp [hl],by simpa using hw⟩

theorem completion_root {n : ℕ} (F : CNF (Fin n)) : completion F [] n ↔ feasible F := by
  constructor
  · rintro ⟨tail,_,ok⟩
    exact ⟨_,by simpa [valueAt] using ok⟩
  · rintro ⟨a,ok⟩
    refine ⟨List.ofFn a,by simp,?_⟩
    simpa [valueAt] using ok

/-- On valid prefixes the test uses three calls at a branch or one at a leaf.
The meaning of the candidate's answers is never queried by this test. -/
def violation {n : ℕ} (F : CNF (Fin n)) (answer : List Bool → Bool) (p : List Bool) : Bool :=
  if p.length < n then
    answer p != (answer (p ++ [false]) || answer (p ++ [true]))
  else if p.length = n then answer p != valueAt F p else false

/-- Local checking is complete for a candidate claiming to decide SAT with
partial assignments: a globally wrong answer forces a finite, checkable violation. -/
theorem local_checks_complete {n : ℕ} (F : CNF (Fin n)) (answer : List Bool → Bool) :
    (∀ p, violation F answer p = false) ↔
      ∀ p : List Bool, p.length ≤ n → (answer p = true ↔ completion F p (n-p.length)) := by
  constructor
  · intro no
    have aux (k : ℕ) (p : List Bool) (hk : n=p.length+k) :
        answer p = true ↔ completion F p k := by
      induction k generalizing p with
      | zero =>
        have hl : p.length=n := by omega
        have h := no p
        simp [violation,hl] at h
        rw [completion_leaf,h]
      | succ k ih =>
        have hl : p.length<n := by omega
        have h := no p
        simp [violation,hl] at h
        have h0 := ih (p++[false]) (by simp; omega)
        have h1 := ih (p++[true]) (by simp; omega)
        rw [h,Bool.or_eq_true,completion_split,h0,h1]
    exact fun p hp => aux _ p (by omega)
  · intro exactAt p
    by_cases small : p.length<n
    · have h0 := exactAt (p++[false]) (by simp; omega)
      have h1 := exactAt (p++[true]) (by simp; omega)
      have h := exactAt p small.le
      have hk : n-p.length=(n-(p.length+1))+1 := by omega
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at h0 h1
      rw [hk,completion_split,←h0,←h1,←Bool.or_eq_true] at h
      simpa [violation,small] using (Bool.eq_iff_iff.mpr h)
    · by_cases eq : p.length=n
      · have h := exactAt p eq.le
        rw [eq,Nat.sub_self,completion_leaf] at h
        simpa [violation,small,eq] using (Bool.eq_iff_iff.mpr h)
      · simp [violation,small,eq]

theorem wrong_root_has_local_witness {n : ℕ} (F : CNF (Fin n)) (answer : List Bool → Bool)
    (wrong : ¬ (answer [] = true ↔ feasible F)) :
    ∃ p : List Bool, p.length ≤ n ∧ violation F answer p = true := by
  by_contra! h
  have all : ∀ p, violation F answer p = false := by
    intro p
    by_cases good : p.length ≤ n
    · simpa using h p good
    · simp [violation,show ¬ p.length<n by omega,show p.length≠n by omega]
  have atRoot := (local_checks_complete F answer).mp all [] (by simp)
  exact wrong (by simpa [completion_root] using atRoot)

/-- One unit clause per variable; this benchmark has a unique satisfying assignment. -/
def units {n : ℕ} (w : Fin n → Bool) : List (Fin n) → CNF (Fin n)
  | [] => .empty
  | i::rest => (units w rest).add [(i,w i)]

private theorem units_eval {n : ℕ} (w a : Fin n → Bool) (vars : List (Fin n)) :
    (units w vars).eval a = true ↔ ∀ i ∈ vars, a i = w i := by
  induction vars with
  | nil => simp [units]
  | cons i rest ih => simp [units,ih]

def planted {n : ℕ} (w : Fin n → Bool) : CNF (Fin n) := units w (List.finRange n)

theorem planted_eval {n : ℕ} (w a : Fin n → Bool) :
    (planted w).eval a = true ↔ a=w := by
  rw [planted,units_eval]
  simp [funext_iff]

/-- On these easy formulas the always-negative candidate has exactly one local
violation among all prefixes, even though its root answer is wrong. -/
theorem planted_unique_violation {n : ℕ} (w : Fin n → Bool) (p : List Bool) :
    violation (planted w) (fun _ => false) p = true ↔ p = List.ofFn w := by
  by_cases eq : p.length=n
  · have ev : violation (planted w) (fun _ => false) p = valueAt (planted w) p := by
      simp [violation,eq]
    rw [ev,valueAt,planted_eval]
    constructor
    · intro he
      apply List.ext_getElem (by simpa using eq)
      intro i hi _
      have h := congrFun he (⟨i,by omega⟩ : Fin n)
      simpa [List.getElem?_eq_getElem hi] using h
    · rintro rfl
      funext i
      simp
  · have diff : p ≠ List.ofFn w := fun h => eq (by simp [h])
    simp [violation,eq,diff]

/-- Feed an ordinary SAT candidate an ordinary CNF with the prefix attached
as unit clauses. An overlong prefix is represented by adding an empty clause. -/
def restrictPrefix {α : Type} : List α → List Bool → CNF α → CNF α
  | _, [], F => F
  | [], _::_, F => F.add []
  | i::vars, b::bits, F => restrictPrefix vars bits (F.add [(i,b)])

theorem restrict_size {α : Type} (vars : List α) (p : List Bool) (F : CNF α)
    (h : p.length ≤ vars.length) :
    (restrictPrefix vars p F).clauses.size = F.clauses.size + p.length := by
  induction vars generalizing p F with
  | nil => cases p <;> simp_all [restrictPrefix]
  | cons i vars ih =>
    cases p with
    | nil => simp [restrictPrefix]
    | cons b bits =>
      rw [restrictPrefix,ih bits _ (by simpa using h)]
      simp only [CNF.add,Array.size_push,List.length_cons]
      omega

private theorem restrict_eval {α : Type} (a : α → Bool) (vars : List α)
    (p : List Bool) (F : CNF α) :
    (restrictPrefix vars p F).eval a = true ↔
      F.eval a = true ∧ ∃ t : List Bool, p++t = vars.map a := by
  induction vars generalizing p F with
  | nil => cases p <;> simp [restrictPrefix]
  | cons i vars ih =>
    cases p with
    | nil => simp [restrictPrefix]
    | cons b bits =>
      rw [restrictPrefix,ih,add_sat]
      simp only [List.map_cons,List.cons_append,List.cons.injEq]
      constructor
      · rintro ⟨⟨he,hF⟩,t,ht⟩
        exact ⟨hF,t,he.symm,ht⟩
      · rintro ⟨hF,t,he,ht⟩
        exact ⟨⟨he.symm,hF⟩,t,ht⟩

private theorem list_from_values {n : ℕ} (bits : List Bool) (hlen : bits.length=n) :
    List.ofFn (fun i : Fin n => bits[i.val]?.getD false) = bits := by
  apply List.ext_getElem (by simpa using hlen.symm)
  intro i _ hi
  simp [List.getElem?_eq_getElem hi]

private theorem map_all_vars {n : ℕ} (a : Fin n → Bool) :
    (List.finRange n).map a = List.ofFn a := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

/-- Conversion from a bare decision candidate to a prefix candidate preserves
the intended truth value on every valid prefix. -/
theorem restrict_correct {n : ℕ} (F : CNF (Fin n)) (p : List Bool) (hp : p.length ≤ n) :
    feasible (restrictPrefix (List.finRange n) p F) ↔ completion F p (n-p.length) := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨hF,t,ht⟩ := (restrict_eval a _ _ F).mp ok
    rw [map_all_vars] at ht
    have hl := congrArg List.length ht
    simp only [List.length_append,List.length_ofFn] at hl
    exact ⟨t,by omega,by simpa [ht,valueAt] using hF⟩
  · rintro ⟨t,hl,ok⟩
    let bits := p++t
    let a := fun i : Fin n => bits[i.val]?.getD false
    have hlen : bits.length=n := by simp [bits,hl]; omega
    refine ⟨a,(restrict_eval a _ _ F).mpr ⟨ok,t,?_⟩⟩
    rw [map_all_vars]
    exact (list_from_values bits hlen).symm

/-- This predicate runs only the proposed plain CNF decider and direct evaluation. -/
def plainViolation {n : ℕ} (D : CNF (Fin n) → Bool) (F : CNF (Fin n)) (p : List Bool) : Bool :=
  violation F (fun bits => D (restrictPrefix (List.finRange n) bits F)) p

/-- No restriction on the strategy of D. Exactness for all formulas is
equivalent to passing every local CNF test, for each variable count n. -/
theorem plain_exact_iff_no_violation {n : ℕ} (D : CNF (Fin n) → Bool) :
    (∀ F, D F = true ↔ feasible F) ↔
      ∀ F p, plainViolation D F p = false := by
  constructor
  · intro correct F
    exact (local_checks_complete F _).mpr (fun p hp => (correct _).trans (restrict_correct F p hp))
  · intro clean F
    have ht := (local_checks_complete F _).mp (clean F) [] (by simp)
    simpa [restrictPrefix,completion_root] using ht

theorem plain_wrong_has_witness {n : ℕ} (D : CNF (Fin n) → Bool)
    (F : CNF (Fin n)) (h : ¬ (D F = true ↔ feasible F)) :
    ∃ p : List Bool, p.length ≤ n ∧ plainViolation D F p = true := by
  apply wrong_root_has_local_witness
  simpa [restrictPrefix] using h

/-- A direct candidate reads positive unit clauses and verifies its resulting assignment. -/
def unitSolver {α : Type} [DecidableEq α] (F : CNF α) : Bool :=
  F.eval fun i => decide ([(i,true)] ∈ F.clauses)

def onlyUnits {α : Type} (F : CNF α) : Prop :=
  ∀ c ∈ F.clauses, ∃ i b, c = [(i,b)]

private theorem only_add {α : Type} {F : CNF α} (hu : onlyUnits F) (i : α) (b : Bool) :
    onlyUnits (F.add [(i,b)]) := by
  intro c hc
  change c ∈ F.clauses.push [(i,b)] at hc
  rcases Array.mem_push.mp hc with hm|he
  · exact hu c hm
  · exact ⟨i,b,he⟩

theorem unitSolver_correct {α : Type} [DecidableEq α] (F : CNF α) (unitsOnly : onlyUnits F) :
    unitSolver F = true ↔ feasible F := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨a,h⟩
    rw [CNF.eval,Array.all_eq_true_iff_forall_mem] at h
    rw [unitSolver,CNF.eval,Array.all_eq_true_iff_forall_mem]
    intro c hc
    obtain ⟨i,b,rfl⟩ := unitsOnly c hc
    cases b with
    | true => simpa using hc
    | false =>
      have neg : a i = false := by simpa using h _ hc
      have missing : [(i,true)] ∉ F.clauses := by
        intro yes
        have pos : a i = true := by simpa using h _ yes
        simp [pos] at neg
      simp [missing]

private theorem units_only {n : ℕ} (w : Fin n → Bool) (vars : List (Fin n)) :
    onlyUnits (units w vars) := by
  induction vars with
  | nil => simp [units,onlyUnits,CNF.empty]
  | cons i rest ih => exact only_add ih i (w i)

private theorem restrict_units {α : Type} (vars : List α) (p : List Bool) (F : CNF α)
    (hu : onlyUnits F) (hp : p.length ≤ vars.length) : onlyUnits (restrictPrefix vars p F) := by
  induction vars generalizing p F with
  | nil => cases p <;> simp_all [restrictPrefix]
  | cons i vars ih =>
    cases p with
    | nil => exact hu
    | cons b bits => exact ih bits _ (only_add hu i b) (by simpa using hp)

/-- The same entire family that hides a unique failure of the constant-false
candidate has no failure anywhere for the unit-clause candidate. -/
theorem planted_defeated {n : ℕ} (w : Fin n → Bool) :
    ∀ p, plainViolation unitSolver (planted w) p = false := by
  apply (local_checks_complete _ _).mpr
  intro p hp
  have good := restrict_units (List.finRange n) p (planted w) (units_only w _) (by simpa using hp)
  exact (unitSolver_correct _ good).trans (restrict_correct _ p hp)

/-- Starting at a YES answer, follow an accepting child or stop at the current fork. -/
def followYes (answer : List Bool → Bool) : ℕ → List Bool → List Bool
  | 0, p => p
  | k+1, p =>
    if answer (p++[false]) then followYes answer k (p++[false])
    else if answer (p++[true]) then followYes answer k (p++[true])
    else p

/-- Starting at a NO answer, follow the supplied model until a child says YES. -/
def followNo (answer : List Bool → Bool) : List Bool → List Bool → List Bool
  | [], p => p
  | b::tail, p => if answer (p++[b]) then p else followNo answer tail (p++[b])

theorem followYes_spec {n : ℕ} (F : CNF (Fin n)) (answer : List Bool → Bool)
    (k : ℕ) (p : List Bool) (len : p.length+k=n) (yes : answer p = true) :
    let q := followYes answer k p
    q.length ≤ n ∧ ((q.length=n ∧ valueAt F q=true) ∨ violation F answer q=true) := by
  induction k generalizing p with
  | zero =>
    have eq : p.length=n := by omega
    cases hv : valueAt F p <;> simp [followYes,eq,violation,yes,hv]
  | succ k ih =>
    have small : p.length<n := by omega
    cases h0 : answer (p++[false]) with
    | true => simpa [followYes,h0] using ih (p++[false]) (by simp; omega) h0
    | false =>
      cases h1 : answer (p++[true]) with
      | true => simpa [followYes,h0,h1] using ih (p++[true]) (by simp; omega) h1
      | false => simp [followYes,h0,h1,small.le,violation,small,yes]

theorem followNo_spec {n : ℕ} (F : CNF (Fin n)) (answer : List Bool → Bool)
    (tail p : List Bool) (len : p.length+tail.length=n) (no : answer p = false)
    (model : valueAt F (p++tail) = true) :
    let q := followNo answer tail p
    q.length ≤ n ∧ violation F answer q = true := by
  induction tail generalizing p with
  | nil =>
    have eq : p.length=n := by simpa using len
    simp_all [followNo,violation]
  | cons b tail ih =>
    have small : p.length<n := by simp at len; omega
    cases hb : answer (p++[b]) with
    | false => simpa [followNo,hb] using ih (p++[b]) (by simp; simp at len; omega) hb (by simpa using model)
    | true =>
      cases b <;> simp [followNo,hb,small.le,violation,small,no]

/-- Every false YES on an unsatisfiable formula yields a locally verifiable
fault by a single descent. No proof of unsatisfiability is input to followYes. -/
theorem false_positive_certificate {n : ℕ} (F : CNF (Fin n)) (answer : List Bool → Bool)
    (yes : answer [] = true) (unsat : ¬ feasible F) :
    let p := followYes answer n []
    p.length ≤ n ∧ violation F answer p = true := by
  obtain ⟨hl,good|fault⟩ := followYes_spec F answer n [] (by simp) yes
  · exact False.elim (unsat ⟨_,good.2⟩)
  · exact ⟨hl,fault⟩

/-- Every false NO yields a local fault on the path prescribed by any satisfying model. -/
theorem false_negative_certificate {n : ℕ} (F : CNF (Fin n)) (answer : List Bool → Bool)
    (no : answer [] = false) (a : Fin n → Bool) (model : F.eval a = true) :
    let p := followNo answer (List.ofFn a) []
    p.length ≤ n ∧ violation F answer p = true :=
  followNo_spec F answer (List.ofFn a) [] (by simp) no (by simpa [valueAt] using model)

/-- Replace a required bit by two binary clauses with opposite helper literals.
No unit clause occurs, and the same helper can be reused for all variables. -/
def paired {n : ℕ} (w : Fin n → Bool) : List (Fin n) → CNF (Option (Fin n))
  | [] => .empty
  | i::rest => ((paired w rest).add [(some i,w i),(none,false)]).add [(some i,w i),(none,true)]

theorem paired_eval {n : ℕ} (w : Fin n → Bool) (a : Option (Fin n) → Bool)
    (vars : List (Fin n)) : (paired w vars).eval a = true ↔ ∀ i ∈ vars, a (some i)=w i := by
  induction vars with
  | nil => simp [paired]
  | cons i rest ih =>
    cases h : a none <;> simp [paired,h,ih]

theorem paired_width {n : ℕ} (w : Fin n → Bool) (vars : List (Fin n)) :
    (paired w vars).clauses.size = 2*vars.length ∧
      ∀ c ∈ (paired w vars).clauses, c.length=2 := by
  induction vars with
  | nil => simp [paired,CNF.empty]
  | cons i rest ih =>
    constructor
    · simp [paired,CNF.add,ih.1]; omega
    · intro c hc
      simp only [paired,CNF.add,Array.mem_push] at hc
      rcases hc with (h|rfl)|rfl
      · exact ih.2 c h
      · rfl
      · rfl

/-- Adversarial construction against any n candidates that each return a fixed
assignment. The formula has n+1 variables and 2n binary clauses. Its satisfying
real bits are the coordinatewise diagonal complement; the helper bit is free. -/
theorem fixed_guesses_fail {n : ℕ} (guess : Fin n → Option (Fin n) → Bool) :
    ∃ F : CNF (Option (Fin n)), feasible F ∧ F.clauses.size=2*n ∧
      (∀ c ∈ F.clauses, c.length=2) ∧ ∀ i, F.eval (guess i) = false := by
  let w := fun i : Fin n => !(guess i (some i))
  let vars := List.finRange n
  let F := paired w vars
  have hw := paired_width w vars
  refine ⟨F,⟨fun x => x.elim false w,(paired_eval w _ vars).mpr (by simp)⟩,
    by simpa [F,vars] using hw.1,hw.2,?_⟩
  intro i
  cases h : F.eval (guess i) with
  | false => rfl
  | true =>
    have bad := (paired_eval w _ vars).mp h i (by simp [vars])
    simp [w] at bad

/-- A direct solver for this same family reads the required polarity from the
first literal of each "helper=false" clause and verifies the recovered answer. -/
def pairSolver {n : ℕ} (F : CNF (Option (Fin n))) : Bool :=
  F.eval (fun v => v.elim false (fun i => decide ([(some i,true),(none,false)] ∈ F.clauses)))

private theorem paired_mem {n : ℕ} (w : Fin n → Bool) (i : Fin n) (vars : List (Fin n)) :
    [(some i,true),(none,false)] ∈ (paired w vars).clauses ↔ i ∈ vars ∧ w i=true := by
  induction vars with
  | nil => simp [paired,CNF.empty]
  | cons j rest ih =>
    by_cases h : i=j
    · subst j; simp [paired,CNF.add,ih]
    · simp [paired,CNF.add,ih,h]

theorem pairSolver_succeeds {n : ℕ} (w : Fin n → Bool) :
    pairSolver (paired w (List.finRange n)) = true := by
  apply (paired_eval w _ _).mpr
  intro i _
  simp [paired_mem]

end SAT

private def twoClause : Std.Sat.CNF (Fin 2) :=
  ⟨#[[(0,true),(1,true)],[(0,true),(1,false)]]⟩

private def contradictory : Std.Sat.CNF (Fin 1) := ⟨#[[(0,true)],[(0,false)]]⟩

#guard twoClause.eval (fun _ => true)
#guard !SAT.unitSolver twoClause
#guard SAT.plainViolation SAT.unitSolver twoClause []
#guard SAT.followNo (fun p => SAT.unitSolver (SAT.restrictPrefix (List.finRange 2) p twoClause))
    [true,false] [] == []
#guard SAT.followYes (fun _ => true) 1 [] == [false]
#guard SAT.violation contradictory (fun _ => true) [false]

#guard thresholdAnswer 8 (List.replicate 8 true)
#guard !(thresholdAnswer 8 (List.replicate 9 false))
#guard thresholdAnswer 8 (List.replicate 10 false)
#guard thresholdAnswer 8 (List.replicate 9 true)

#print axioms self_budget
#print axioms raw_tests_evaded
#print axioms raw_first_error
#print axioms least_error_iff
#print axioms outside_iff_computable_first
#print axioms separation_iff_first
#print axioms SAT.query_count
#print axioms SAT.query_size
#print axioms SAT.failed_search_locates_error
#print axioms SAT.local_checks_complete
#print axioms SAT.wrong_root_has_local_witness
#print axioms SAT.planted_unique_violation
#print axioms SAT.restrict_size
#print axioms SAT.plain_exact_iff_no_violation
#print axioms SAT.plain_wrong_has_witness
#print axioms SAT.unitSolver_correct
#print axioms SAT.planted_defeated
#print axioms SAT.false_positive_certificate
#print axioms SAT.false_negative_certificate
#print axioms SAT.fixed_guesses_fail
#print axioms SAT.pairSolver_succeeds

end OMA.CounterexampleSearch
