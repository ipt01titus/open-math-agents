import PNPCounterexampleSearch
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Adversarial feedback for hidden unit clauses

Credit: @ipt01titus. The trial model and candidate elimination follow Bei, Chen
and Zhang, "On the Complexity of Trial and Error", Theorem 8 (arXiv:1205.1183).
Ivanyos et al., "On the complexity of trial and error for constraint satisfaction
problems", Example 1.1 (arXiv:1406.5336), distinguish hidden 1SAT with and without
repeated literals. We give an explicit bounded-multiplicity simulation, using
cyclic copies of variables, and track the budgets of the finite protocols.
-/

namespace OMA.SATFeedback
open Finset
abbrev Word (V : Type) := V → Bool
abbrev Lit (V : Type) := V × Bool
abbrev Family (V I : Type) := I → Finset (Lit V)
def holds {V : Type} (a : Word V) (l : Lit V) : Prop := a l.1 = l.2
def passes {V : Type} (C : Finset (Lit V)) (a : Word V) : Prop := ∃ l ∈ C, holds a l
def models {V I : Type} (F : Family V I) (a : Word V) : Prop := ∀ i, passes (F i) a
def hasModel {V I : Type} (F : Family V I) : Prop := ∃ a, models F a

def readCNF {n : ℕ} (F : Std.Sat.CNF (Fin n)) : Family (Fin n) (Fin F.clauses.size) :=
  fun i => F.clauses[i.val].toFinset

theorem readCNF_spec {n : ℕ} (F : Std.Sat.CNF (Fin n)) (a : Word (Fin n)) :
    models (readCNF F) a ↔ F.eval a = true := by
  simp [models,passes,holds,readCNF,Std.Sat.CNF.eval,Std.Sat.CNF.Clause.eval,Array.all_eq_true]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i i.isLt⟩

/-- The oracle returns only an index. The correctness proof allows every
truthful rejection at every node, including history-dependent choices. -/
inductive Tree (V I : Type) where
  | stop
  | output (a : Word V)
  | ask (a : Word V) (reject : I → Tree V I)

def wins {V I : Type} (hidden : I → Lit V) : Tree V I → Prop
  | .stop => False
  | .output a => ∀ i, holds a (hidden i)
  | .ask a next => ∀ i, ¬ holds a (hidden i) → wins hidden (next i)

def simulate {V I : Type} (check : Word V → Option I) : Tree V I → Option (Word V)
  | .stop => none
  | .output a => if (check a).isNone then some a else none
  | .ask a next => match check a with
    | none => some a
    | some i => simulate check (next i)

structure Checker {V I : Type} (F : Family V I) where
  call : Word V → Option I
  accepts : ∀ a, call a = none ↔ models F a
  rejects : ∀ a i, call a = some i → ¬ passes (F i) a

theorem simulate_sound {V I : Type} {F : Family V I} (C : Checker F)
    (T : Tree V I) {a : Word V} (out : simulate C.call T = some a) : models F a := by
  induction T with
  | stop => simp [simulate] at out
  | output x =>
    cases h : C.call x with
    | none => simp [simulate,h] at out; exact out ▸ (C.accepts x).mp h
    | some i => simp [simulate,h] at out
  | ask x next ih =>
    cases h : C.call x with
    | none => simp [simulate,h] at out; exact out ▸ (C.accepts x).mp h
    | some i => exact ih i (by simpa [simulate,h] using out)

theorem simulate_complete {V I : Type} {F : Family V I} (C : Checker F)
    (h : I → Lit V) (contained : ∀ i, h i ∈ F i) (T : Tree V I) (ok : wins h T) :
    ∃ a, simulate C.call T = some a := by
  induction T with
  | stop => exact ok.elim
  | output a =>
    have yes := (C.accepts a).mpr (fun i => ⟨h i,contained i,ok i⟩)
    exact ⟨a,by simp [simulate,yes]⟩
  | ask a next ih =>
    cases e : C.call a with
    | none => exact ⟨a,by simp [simulate,e]⟩
    | some i =>
      have bad : ¬ holds a (h i) := fun good => C.rejects a i e ⟨_,contained i,good⟩
      simpa [simulate,e] using ih i (ok i bad)

section Copies
variable {n m : ℕ}
abbrev Copy (n m : ℕ) := Fin (m+1) × Fin n
abbrev Row (n m : ℕ) := Fin m ⊕ Copy n m
def next {m : ℕ} (i : Fin (m+1)) := finRotate (m+1) i

/-- One layer for every original clause and one reference layer. A cycle of
implications forces all copies of a variable to agree in every model. -/
def expand (F : Family (Fin n) (Fin m)) : Family (Copy n m) (Row n m)
  | .inl j => (F j).image (fun l => ((j.succ,l.1),l.2))
  | .inr (j,v) => {((j,v),false),((next j,v),true)}

def liftWord (a : Word (Fin n)) : Word (Copy n m) := fun v => a v.2

private theorem agrees_cycle (f : Fin (m+1) → Bool)
    (step : ∀ i, f i = true → f (next i) = true) : ∀ i, f i = f 0 := by
  let weight := fun i => (f i).toNat
  have monotone (i) : weight i ≤ weight (next i) := by
    cases h : f i with
    | false => simp [weight,h]
    | true => simp [weight,h,step i h]
  have equal (i) : weight i = weight (next i) := by
    by_contra he
    have lt := Finset.sum_lt_sum (s:=univ) (fun j _ => monotone j)
      ⟨i,mem_univ _,lt_of_le_of_ne (monotone i) he⟩
    have perm := Equiv.sum_comp (finRotate (m+1)) weight
    exact (Nat.ne_of_lt lt) perm.symm
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have h := equal j.castSucc
    have rot : next j.castSucc = j.succ := finRotate_of_lt j.isLt
    rw [rot] at h
    have hb : f j.succ = f j.castSucc := by
      cases h1 : f j.succ <;> cases h0 : f j.castSucc <;> first | rfl | simp [weight,h0,h1] at h
    exact hb.trans ih

theorem project_model (F : Family (Fin n) (Fin m)) (x : Word (Copy n m))
    (ok : models (expand F) x) : models F (fun v => x (0,v)) := by
  have same (v : Fin n) : ∀ j, x (j,v) = x (0,v) := by
    apply agrees_cycle
    intro i hi
    obtain ⟨l,hl,hit⟩ := ok (.inr (i,v))
    simp only [expand,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · simp [holds,hi] at hit
    · exact hit
  intro j
  obtain ⟨_,hl,hit⟩ := ok (.inl j)
  obtain ⟨l,mem,rfl⟩ := mem_image.mp hl
  exact ⟨l,mem,by simpa [holds,same] using hit⟩

/-- A satisfying word selects one true literal per original clause. On a
link select the destination for a true bit, the source for a false bit. -/
def select (a : Word (Fin n)) (pick : Fin m → Lit (Fin n)) : Row n m → Lit (Copy n m)
  | .inl j => ((j.succ,(pick j).1),(pick j).2)
  | .inr (j,v) => if a v then ((next j,v),true) else ((j,v),false)

private theorem selected_valid (F : Family (Fin n) (Fin m)) (a : Word (Fin n))
    (pick : Fin m → Lit (Fin n)) (hp : ∀ i, pick i ∈ F i ∧ holds a (pick i)) :
    ∀ i, select a pick i ∈ expand F i ∧ holds (liftWord a) (select a pick i) := by
  rintro (j|⟨j,v⟩)
  · exact ⟨mem_image.mpr ⟨_,(hp j).1,rfl⟩,(hp j).2⟩
  · cases e : a v <;> simp [select,expand,e,holds,liftWord]

def atMostTwo {V I : Type} [Fintype I] [DecidableEq V] (h : I → Lit V) : Prop :=
  ∀ v, (univ.filter fun i => (h i).1 = v).card ≤ 2

private def groupTag : Row n m → Bool
  | .inl _ => false
  | .inr _ => true

private theorem tagged_injective (a : Word (Fin n)) (pick : Fin m → Lit (Fin n)) :
    Function.Injective (fun i => (groupTag i,(select a pick i).1)) := by
  rintro (i|⟨i,v⟩) (j|⟨j,u⟩) eq
  · have h := congrArg (fun z => z.2.1) eq
    exact congrArg Sum.inl (Fin.succ_injective _ h)
  · simp [groupTag] at eq
  · simp [groupTag] at eq
  · have h : v=u := by
      have hh := congrArg (fun z => z.2.2) eq
      cases hv : a v <;> cases hu : a u <;> simpa [select,hv,hu] using hh
    subst u
    have hh := congrArg (fun z => z.2.1) eq
    have hi : i=j := by
      cases hv : a v with
      | false => simpa [select,hv] using hh
      | true => exact (finRotate (m+1)).injective (by simpa [select,hv,next] using hh)
    subst j; rfl

theorem selected_atMostTwo (a : Word (Fin n)) (pick : Fin m → Lit (Fin n)) :
    atMostTwo (select a pick) := by
  intro v
  let s := univ.filter (fun i : Row n m => (select a pick i).1=v)
  have inject : Set.InjOn groupTag (s : Set (Row n m)) := by
    intro i hi j hj eq
    apply tagged_injective a pick
    exact Prod.ext eq ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have card := card_image_of_injOn inject
  calc
    s.card = (s.image groupTag).card := card.symm
    _ ≤ (univ : Finset Bool).card := card_le_card (subset_univ _)
    _ = 2 := by decide

/-- Completeness needs only a promise on satisfiable hidden unit instances
with at most two labels per variable. On a NO formula the wrapper checks
every output; its clocked tree may then stop without producing a model. -/
theorem hidden_two_transfer (F : Family (Fin n) (Fin m)) (C : Checker (expand F))
    (T : Tree (Copy n m) (Row n m))
    (guarantee : ∀ h : Row n m → Lit (Copy n m), atMostTwo h →
      (∃ x, ∀ i, holds x (h i)) → wins h T) :
    hasModel F ↔ ∃ x, simulate C.call T = some x := by
  constructor
  · rintro ⟨a,ha⟩
    choose pick hp hit using ha
    have valid := selected_valid F a pick (fun i => ⟨hp i,hit i⟩)
    exact simulate_complete C _ (fun i => (valid i).1) T
      (guarantee _ (selected_atMostTwo a pick) ⟨liftWord a,fun i => (valid i).2⟩)
  · rintro ⟨x,hx⟩
    exact ⟨_,project_model F x (simulate_sound C T hx)⟩

end Copies
section Learner
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

instance decidePass (C : Finset (Lit V)) (a : Word V) : Decidable (passes C a) :=
  inferInstanceAs (Decidable (∃ l ∈ C, a l.1=l.2))

def firstFailure (F : Family V I) (order : List I) (a : Word V) : Option I :=
  order.find? fun i => !decide (passes (F i) a)

def orderedChecker (F : Family V I) (order : List I) (covers : ∀ i, i ∈ order) : Checker F where
  call := firstFailure F order
  accepts := by
    intro a
    simp [firstFailure,List.find?_eq_none,models,covers]
  rejects := by
    intro a i hi
    have := List.find?_some hi
    simpa using this

def consistent (F S : Family V I) : Prop := ∀ i, F i ⊆ S i
def initial : Family V I := fun _ => univ

def shrink (C : Finset (Lit V)) (a : Word V) : Finset (Lit V) :=
  C.filter fun l => a l.1 ≠ l.2

def refineAt (S : Family V I) (i : I) (a : Word V) : Family V I :=
  Function.update S i (shrink (S i) a)

omit [Fintype V] [DecidableEq V] [Fintype I] in
theorem refine_safe {F S : Family V I} (incl : consistent F S) {a : Word V} {i : I}
    (bad : ¬ passes (F i) a) : consistent F (refineAt S i a) := by
  intro j l hl
  by_cases eq : j=i
  · subst j
    simp only [refineAt,Function.update_self,shrink,mem_filter]
    exact ⟨incl i hl,fun hit => bad ⟨l,hl,hit⟩⟩
  · simpa [refineAt,eq] using incl j hl

private theorem shrink_size (C : Finset (Lit V)) (a : Word V) :
    (shrink C a).card ≤ Fintype.card V := by
  have inj : Set.InjOn Prod.fst (shrink C a : Set (Lit V)) := by
    rintro ⟨v,b⟩ h1 ⟨u,c⟩ h2 eq
    change v=u at eq
    subst u
    have hb := (mem_filter.mp h1).2
    have hc := (mem_filter.mp h2).2
    have unique : ∀ x y z : Bool, x ≠ y → x ≠ z → y=z := by decide
    exact Prod.ext rfl (unique (a v) b c hb hc)
  calc
    (shrink C a).card = ((shrink C a).image Prod.fst).card := (card_image_of_injOn inj).symm
    _ ≤ (univ : Finset V).card := card_le_card (subset_univ _)
    _ = _ := card_univ

omit [Fintype V] [DecidableEq V] in
private theorem strict_shrink {C : Finset (Lit V)} {a : Word V} (ok : passes C a) :
    (shrink C a).card < C.card := by
  obtain ⟨l,mem,hit⟩ := ok
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
  intro eq
  have hm : l ∈ shrink C a := by rw [eq]; exact mem
  exact (mem_filter.mp hm).2 hit

def rowCost (C S : Finset (Lit V)) : ℕ := min S.card (Fintype.card V+1) - C.card
def budget (F S : Family V I) : ℕ := ∑ i, rowCost (F i) (S i)

theorem refine_progress {F S : Family V I} (incl : consistent F S) {a : Word V} {i : I}
    (good : models S a) (bad : ¬ passes (F i) a) :
    budget F (refineAt S i a) < budget F S := by
  have sz := shrink_size (S i) a
  have lt := strict_shrink (good i)
  have keep := card_le_card (refine_safe incl bad i)
  simp only [refineAt,Function.update_self] at keep
  have lower : rowCost (F i) (shrink (S i) a) < rowCost (F i) (S i) := by
    unfold rowCost
    omega
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j=i
    · subst j; simpa [refineAt] using lower.le
    · simp [refineAt,hj]
  · exact ⟨i,mem_univ _,by simpa [refineAt] using lower⟩

omit [DecidableEq V] [DecidableEq I] in
theorem initial_bound (F : Family V I) :
    budget F initial ≤ ∑ i, (Fintype.card V+1-(F i).card) := by
  exact Finset.sum_le_sum fun i _ => Nat.sub_le_sub_right (min_le_right _ _) _

omit [DecidableEq V] [DecidableEq I] in
theorem width_bound (F : Family V I) (k : ℕ) (width : ∀ i, k ≤ (F i).card) :
    budget F initial ≤ Fintype.card I * (Fintype.card V+1-k) := by
  apply (initial_bound F).trans
  simpa using Finset.sum_le_sum (s:=univ) (fun i _ =>
    Nat.sub_le_sub_left (width i) (Fintype.card V+1))

inductive Verdict (V : Type) where
  | model (a : Word V)
  | unsat
  | timeout

def validVerdict (F : Family V I) : Verdict V → Prop
  | .model a => models F a
  | .unsat => ¬ hasModel F
  | .timeout => False

/-- Only indices are learned. The proposal routine gets the current explicit
weaker formula. Fuel is spent only after a rejected proposal. -/
def drive (propose : Family V I → Option (Word V)) (check : Word V → Option I) :
    ℕ → Family V I → Verdict V
  | fuel, S => match propose S with
    | none => .unsat
    | some a => match check a with
      | none => .model a
      | some i => match fuel with
        | 0 => .timeout
        | k+1 => drive propose check k (refineAt S i a)

def proposalSpec (p : Family V I → Option (Word V)) : Prop :=
  (∀ S a, p S = some a → models S a) ∧ (∀ S, p S = none → ¬ hasModel S)

theorem drive_correct_on {F : Family V I} (C : Checker F) {p : Family V I → Option (Word V)}
    (hp : ∀ S, consistent F S → (∀ a, p S = some a → models S a) ∧
      (p S = none → ¬ hasModel S)) (fuel : ℕ) (S : Family V I) (incl : consistent F S)
    (enough : budget F S ≤ fuel) : validVerdict F (drive p C.call fuel S) := by
  induction fuel generalizing S with
  | zero =>
    cases h : p S with
    | none =>
      simpa [drive,h,validVerdict] using
        (show ¬ hasModel F from fun ⟨a,ha⟩ => (hp S incl).2 h ⟨a,fun i =>
          let ⟨l,hl,hit⟩ := ha i; ⟨l,incl i hl,hit⟩⟩)
    | some a =>
      cases e : C.call a with
      | none => simpa [drive,h,e,validVerdict] using (C.accepts a).mp e
      | some i => have := refine_progress incl ((hp S incl).1 a h) (C.rejects a i e); omega
  | succ k ih =>
    cases h : p S with
    | none =>
      simpa [drive,h,validVerdict] using
        (show ¬ hasModel F from fun ⟨a,ha⟩ => (hp S incl).2 h ⟨a,fun i =>
          let ⟨l,hl,hit⟩ := ha i; ⟨l,incl i hl,hit⟩⟩)
    | some a =>
      cases e : C.call a with
      | none => simpa [drive,h,e,validVerdict] using (C.accepts a).mp e
      | some i =>
        have bad := C.rejects a i e
        have lt := refine_progress incl ((hp S incl).1 a h) bad
        rw [drive,h]
        simp only [e]
        exact ih (refineAt S i a) (refine_safe incl bad) (by omega)

theorem full_protocol (F : Family V I) (C : Checker F) {p : Family V I → Option (Word V)}
    (hp : proposalSpec p) (k : ℕ) (width : ∀ i, k ≤ (F i).card) :
    validVerdict F (drive p C.call (Fintype.card I * (Fintype.card V+1-k)) initial) :=
  drive_correct_on C (fun S _ => ⟨hp.1 S,hp.2 S⟩) _ _ (fun _ => subset_univ _) (width_bound F k width)

end Learner

section Plain
variable {n m : ℕ}

def labels (n m : ℕ) : List (Row n m) :=
  (List.finRange m).map Sum.inl ++
    (List.finRange (m+1)).flatMap (fun j => (List.finRange n).map (fun v => Sum.inr (j,v)))

theorem labels_cover (i : Row n m) : i ∈ labels n m := by
  rcases i with j|⟨j,v⟩ <;> simp [labels]

theorem expansion_size (n m : ℕ) :
    Fintype.card (Copy n m)=(m+1)*n ∧ Fintype.card (Row n m)=m+(m+1)*n := by
  simp [Copy,Row]

inductive Move (V I S : Type) where
  | stop
  | output (a : Word V)
  | ask (a : Word V) (resume : I → S)

def unroll {V I S : Type} (step : S → Move V I S) : ℕ → S → Tree V I
  | q, s => match step s with
    | .stop => .stop
    | .output a => .output a
    | .ask a k => match q with
      | 0 => .stop
      | t+1 => .ask a (fun i => unroll step t (k i))

/-- This interpreter evaluates only the continuation selected by actual feedback. -/
def execute {V I S : Type} (check : Word V → Option I) (step : S → Move V I S) :
    ℕ → S → Option (Word V)
  | q, s => match step s with
    | .stop => none
    | .output a => if (check a).isNone then some a else none
    | .ask a k => match q with
      | 0 => none
      | t+1 => match check a with
        | none => some a
        | some i => execute check step t (k i)

theorem execute_eq {V I S : Type} (check : Word V → Option I) (step : S → Move V I S)
    (q : ℕ) (s : S) : execute check step q s = simulate check (unroll step q s) := by
  induction q generalizing s with
  | zero => cases h : step s <;> simp [execute,unroll,h,simulate]
  | succ q ih =>
    cases h : step s with
    | stop => simp [execute,unroll,h,simulate]
    | output a => simp [execute,unroll,h,simulate]
    | ask a k =>
      rw [execute,unroll]
      cases hc : check a with
      | none => simp [h,simulate,hc]
      | some i => simpa [h,simulate,hc] using ih (k i)

/-- End-to-end reduction on the standard library CNF type. The witness selecting
the hidden unit literals occurs only in the proof, never in the simulator. -/
theorem ordinary_SAT_transfer {n : ℕ} (F : Std.Sat.CNF (Fin n)) {S : Type}
    (step : S → Move (Copy n F.clauses.size) (Row n F.clauses.size) S) (q : ℕ) (s : S)
    (success : ∀ h : Row n F.clauses.size → Lit (Copy n F.clauses.size), atMostTwo h →
      (∃ x, ∀ i, holds x (h i)) → wins h (unroll step q s)) :
    (∃ a, F.eval a = true) ↔
      (execute (firstFailure (expand (readCNF F)) (labels n F.clauses.size)) step q s).isSome := by
  let C := orderedChecker (expand (readCNF F)) (labels _ _) labels_cover
  have bridge := hidden_two_transfer (readCNF F) C (unroll step q s) success
  rw [execute_eq,Option.isSome_iff_exists]
  exact (show (∃ a, F.eval a = true) ↔ hasModel (readCNF F) from
    exists_congr fun a => (readCNF_spec F a).symm).trans bridge

end Plain

section Matching
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def unitFamily (h : I → Lit V) : Family V I := fun i => {h i}

def fits (S : Family V I) (f : I → V) : Prop :=
  Function.Injective f ∧ ∀ i, ∃ b, (f i,b) ∈ S i

def fromMatching (S : Family V I) (f : I → V) : Word V :=
  fun v => decide (∃ i : I, f i = v ∧ (v,true) ∈ S i)

omit [Fintype V] [DecidableEq I] in
theorem fromMatching_ok {S : Family V I} {f : I → V} (good : fits S f) :
    models S (fromMatching S f) := by
  intro i
  by_cases pos : (f i,true) ∈ S i
  · exact ⟨_,pos,by simp [holds,fromMatching,show ∃ j, f j=f i ∧ (f i,true) ∈ S j from ⟨i,rfl,pos⟩]⟩
  · obtain ⟨b,hb⟩ := good.2 i
    have neg : b=false := by cases b <;> simp_all
    subst b
    have none : ¬ ∃ j, f j=f i ∧ (f i,true) ∈ S j := by
      rintro ⟨j,eq,hj⟩
      exact pos (good.1 eq ▸ hj)
    exact ⟨_,hb,by simp [holds,fromMatching,none]⟩

/-- An ordinary bipartite matcher on label-variable edges. It need only
return a matching saturating the labels when one exists. -/
structure Matcher (V I : Type) where
  find : Family V I → Option (I → V)
  sound : ∀ S f, find S = some f → fits S f
  complete : ∀ S, (∃ f, fits S f) → ∃ f, find S = some f

def matchingProposal (M : Matcher V I) (S : Family V I) : Option (Word V) :=
  (M.find S).map (fromMatching S)

theorem injective_protocol (h : I → Lit V) (uniq : Function.Injective (fun i => (h i).1))
    (M : Matcher V I) (C : Checker (unitFamily h)) :
    ∃ a, drive (matchingProposal M) C.call (Fintype.card I * Fintype.card V) initial = .model a ∧
      ∀ i, holds a (h i) := by
  let F := unitFamily h
  have possible (S : Family V I) (incl : consistent F S) : ∃ f, fits S f :=
    ⟨fun i => (h i).1,uniq,fun i => ⟨(h i).2,incl i (mem_singleton_self _)⟩⟩
  have hp (S : Family V I) (incl : consistent F S) :
      (∀ a, matchingProposal M S = some a → models S a) ∧
      (matchingProposal M S = none → ¬ hasModel S) := by
    obtain ⟨f,hf⟩ := M.complete S (possible S incl)
    have ok := fromMatching_ok (M.sound S f hf)
    simp [matchingProposal,hf,ok]
  have width : ∀ i, 1 ≤ (F i).card := by simp [F,unitFamily]
  have en : budget F initial ≤ Fintype.card I * Fintype.card V := by simpa using width_bound F 1 width
  have proof := drive_correct_on C hp _ _ (fun _ => subset_univ _) en
  change validVerdict F (drive (matchingProposal M) C.call (Fintype.card I * Fintype.card V) initial) at proof
  have sol : hasModel F := by
    have fitsH := (show fits F (fun i => (h i).1) from
      ⟨uniq,fun i => ⟨(h i).2,mem_singleton_self _⟩⟩)
    exact ⟨_,fromMatching_ok fitsH⟩
  cases eq : drive (matchingProposal M) C.call (Fintype.card I * Fintype.card V) initial with
  | timeout => rw [eq] at proof; exact proof.elim
  | unsat => rw [eq] at proof; exact (proof sol).elim
  | model a =>
    rw [eq] at proof
    exact ⟨a,rfl,fun i => by simpa [F,unitFamily,passes] using proof i⟩

end Matching

section Algorithms
variable {n m : ℕ}

def litList (C : Finset (Lit (Fin n))) : List (Lit (Fin n)) :=
  ((List.finRange n).flatMap (fun i => [(i,false),(i,true)])).filter (fun l => l ∈ C)

@[simp] theorem mem_litList (C : Finset (Lit (Fin n))) (l : Lit (Fin n)) :
    l ∈ litList C ↔ l ∈ C := by
  obtain ⟨i,b⟩ := l
  cases b <;> simp [litList]

def writeCNF (S : Family (Fin n) (Fin m)) : Std.Sat.CNF (Fin n) :=
  ⟨(List.ofFn (fun j => litList (S j))).toArray⟩

theorem writeCNF_spec (S : Family (Fin n) (Fin m)) (a : Word (Fin n)) :
    (writeCNF S).eval a = true ↔ models S a := by
  simp [writeCNF,Std.Sat.CNF.eval,Std.Sat.CNF.Clause.eval,models,passes,holds]

open OMA.CounterexampleSearch.SAT in
def satProposal (D : Std.Sat.CNF (Fin n) → Bool) (S : Family (Fin n) (Fin m)) :
    Option (Word (Fin n)) :=
  let F := writeCNF S
  if D F then some (walk D (List.finRange n) F).assignment else none

open OMA.CounterexampleSearch.SAT in
theorem satProposal_spec (D : Std.Sat.CNF (Fin n) → Bool)
    (correct : ∀ F, D F=true ↔ feasible F) :
    proposalSpec (satProposal (m:=m) D) := by
  constructor
  · intro S a out
    cases hv : D (writeCNF S) with
    | false => simp [satProposal,hv] at out
    | true =>
      simp [satProposal,hv] at out
      subst a
      apply (writeCNF_spec _ _).mp
      obtain ⟨w,ok⟩ := (correct _).mp hv
      cases res : (writeCNF S).eval (walk D (List.finRange n) (writeCNF S)).assignment with
      | true => rfl
      | false =>
        obtain ⟨Q,_,bad⟩ := failed_search_locates_error D (writeCNF S) w ok res
        exact (bad (correct Q)).elim
  · rintro S out ⟨a,ok⟩
    have yes := (correct _).mpr ⟨a,(writeCNF_spec _ _).mpr ok⟩
    simp [satProposal,yes] at out

open OMA.CounterexampleSearch.SAT in
/-- A common application of the refined budget to the standard SAT decider. -/
theorem general_to_hidden (D : Std.Sat.CNF (Fin n) → Bool) (correct : ∀ F, D F=true ↔ feasible F)
    (F : Family (Fin n) (Fin m)) (C : Checker F) (k : ℕ) (width : ∀ i, k ≤ (F i).card) :
    validVerdict F (drive (satProposal D) C.call (m*(n+1-k)) initial) := by
  simpa using full_protocol F C (satProposal_spec D correct) k width
end Algorithms

section Relaxation
/-- Each triangle edge receives a pair of binary clauses. In one triangle
all pairs enforce opposite bits. In the other, edge 2 enforces equal bits. -/
def triangle (flipEdge : Bool) : Family (Fin 3) (Fin 3 × Bool) :=
  fun (i,b) => {(i,b),(finRotate 3 i, if flipEdge && (i==2) then !b else b)}

def names {V : Type} [DecidableEq V] (C : Finset (Lit V)) := C.image Prod.fst

private def halfUnits (F : Family (Fin 3) (Fin 3 × Bool))
    (i : Fin 3 × Bool) (l : Lit (Fin 3)) : ℕ := if l ∈ F i then 1 else 0

/-- Integer units are halves. A variable splits its orientation budget equally
between its signs. Each clause receives two halves. At multiplicity two, each
signed variable has capacity two halves, and every edge carries at most one. -/
def halfFlow (F : Family (Fin 3) (Fin 3 × Bool)) : Prop :=
  (∀ i, ∑ l, halfUnits F i l = 2) ∧
  (∀ l, ∑ i, halfUnits F i l = 2) ∧
  (∀ i l, halfUnits F i l ≤ 1) ∧
  (∀ i l, l ∉ F i → halfUnits F i l=0)

instance triModels (F : Family (Fin 3) (Fin 3 × Bool)) (a : Word (Fin 3)) : Decidable (models F a) :=
  inferInstanceAs (Decidable (∀ i, passes (F i) a))
instance triHas (F : Family (Fin 3) (Fin 3 × Bool)) : Decidable (hasModel F) :=
  inferInstanceAs (Decidable (∃ a : Word (Fin 3), models F a))
instance triFlow (F : Family (Fin 3) (Fin 3 × Bool)) : Decidable (halfFlow F) := by
  unfold halfFlow
  infer_instance

set_option maxRecDepth 8192 in
theorem triangle_pair :
    (∀ i, names (triangle false i) = names (triangle true i)) ∧
    halfFlow (triangle false) ∧ halfFlow (triangle true) ∧
    ¬ hasModel (triangle false) ∧ hasModel (triangle true) := by decide

/-- The six-clause bad instance is minimally unsatisfiable. -/
theorem triangle_minimal (i : Fin 3 × Bool) :
    ∃ a : Word (Fin 3), ∀ j, j ≠ i → passes (triangle false j) a := by
  revert i
  decide

end Relaxation

section Fractional
variable {n m : ℕ}

private theorem layer_of_member {F : Family (Fin n) (Fin m)} {l : Lit (Copy n m)} {i : Fin m}
    (mem : l ∈ expand F (.inl i)) : l.1.1=i.succ := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp mem
  rfl

private theorem eq_link_for_lit {F : Family (Fin n) (Fin m)} {l : Lit (Copy n m)}
    {u v : Copy n m} (hu : l ∈ expand F (.inr u)) (hv : l ∈ expand F (.inr v)) : u=v := by
  obtain ⟨i,x⟩ := u
  obtain ⟨j,y⟩ := v
  simp only [expand,mem_insert,mem_singleton] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact congrArg Prod.fst (hu.symm.trans hv)
  · have := congrArg Prod.snd (hu.symm.trans hv); contradiction
  · have := congrArg Prod.snd (hu.symm.trans hv); contradiction
  · have he := congrArg Prod.fst (hu.symm.trans hv)
    change (next i,x) = (next j,y) at he
    obtain ⟨hl,hr⟩ := Prod.mk.inj he
    exact Prod.ext ((finRotate (m+1)).injective hl) hr

theorem expanded_frequency (F : Family (Fin n) (Fin m)) (l : Lit (Copy n m)) :
    (univ.filter fun i => l ∈ expand F i).card ≤ 2 := by
  let s := univ.filter (fun i : Row n m => l ∈ expand F i)
  have inj : Set.InjOn groupTag (s : Set (Row n m)) := by
    rintro (i|u) hi (j|v) hj same
    · exact congrArg Sum.inl (Fin.succ_injective _
        ((layer_of_member (mem_filter.mp hi).2).symm.trans (layer_of_member (mem_filter.mp hj).2)))
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (eq_link_for_lit (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  calc
    s.card = (s.image groupTag).card := (card_image_of_injOn inj).symm
    _ ≤ (univ : Finset Bool).card := card_le_card (subset_univ _)
    _ = 2 := by decide

theorem expanded_width (F : Family (Fin n) (Fin m)) (wide : ∀ i, 2 ≤ (F i).card) :
    ∀ j, 2 ≤ (expand F j).card := by
  rintro (j|⟨j,v⟩)
  · have inj : Function.Injective (fun l : Lit (Fin n) => ((j.succ,l.1),l.2)) :=
      fun x y h => Prod.ext (congrArg (fun z => z.1.2) h) (congrArg (fun z : Lit (Copy n m) => z.2) h)
    simpa [expand,card_image_of_injective _ inj] using wide j
  · simp [expand]

/-- At each variable give each of its two signs weight 1/2. For each row
give half a unit to both literals in the chosen pair. Each sign can support
at most two half-units under the orientation-conditioned capacity of two. -/
def halfAllocation {V I : Type} [Fintype I] [DecidableEq V] (F : Family V I) : Prop :=
  ∃ support : Family V I, (∀ i, support i ⊆ F i ∧ (support i).card = 2) ∧
    ∀ l, (univ.filter (fun i => l ∈ support i)).card ≤ 2

/-- This particular relaxation is feasible on the whole embedded class
(as long as the original input has at least two distinct literals per clause),
independently of satisfiability. -/
theorem expanded_half_allocation (F : Family (Fin n) (Fin m)) (wide : ∀ i, 2 ≤ (F i).card) :
    halfAllocation (expand F) := by
  classical
  have two (i) := Finset.exists_subset_card_eq (expanded_width F wide i)
  choose support sub card using two
  refine ⟨support,fun i => ⟨sub i,card i⟩,?_⟩
  intro l
  apply (card_le_card ?_).trans (expanded_frequency F l)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,sub i (mem_filter.mp hi).2⟩

end Fractional

section Fault
variable {n m : ℕ}

/-- On a known satisfying input, one failed simulated run supplies a genuine
promised hidden counterinstance for the search strategy. -/
theorem hidden_counterinstance (F : Family (Fin n) (Fin m)) (w : Word (Fin n)) (hw : models F w)
    (C : Checker (expand F)) (T : Tree (Copy n m) (Row n m))
    (miss : simulate C.call T = none) :
    ∃ h : Row n m → Lit (Copy n m), atMostTwo h ∧
      (∀ i, h i ∈ expand F i ∧ holds (liftWord w) (h i)) ∧ ¬ wins h T := by
  choose pick mem hit using hw
  let h := select w pick
  have good := selected_valid F w pick (fun i => ⟨mem i,hit i⟩)
  refine ⟨h,selected_atMostTwo w pick,good,?_⟩
  intro correct
  obtain ⟨a,ok⟩ := simulate_complete C h (fun i => (good i).1) T correct
  simp [miss] at ok

/-- Turn any bounded interactive candidate into a one-sided ordinary SAT tester. -/
def candidate (program : (m : ℕ) → Tree (Copy n m) (Row n m)) (F : Std.Sat.CNF (Fin n)) : Bool :=
  (simulate (firstFailure (expand (readCNF F)) (labels n F.clauses.size)) (program F.clauses.size)).isSome

theorem candidate_sound (program : (m : ℕ) → Tree (Copy n m) (Row n m))
    (F : Std.Sat.CNF (Fin n)) (yes : candidate program F=true) :
    ∃ a : Word (Fin n), F.eval a = true := by
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp yes
  let C := orderedChecker (expand (readCNF F)) (labels _ _) labels_cover
  exact ⟨_,(readCNF_spec F _).mp (project_model _ a (simulate_sound C _ ha))⟩

open OMA.CounterexampleSearch.SAT in
/-- The prior local SAT audit applies to this candidate. On a missed known model
it constructs a local violation on a single path of at most n variable settings. -/
theorem audit_missed_model (program : (m : ℕ) → Tree (Copy n m) (Row n m))
    (F : Std.Sat.CNF (Fin n)) (w : Word (Fin n)) (ok : F.eval w=true)
    (miss : candidate program F=false) :
    let D := candidate program
    let answer := fun p => D (restrictPrefix (List.finRange n) p F)
    let p := followNo answer (List.ofFn w) []
    p.length ≤ n ∧ plainViolation D F p=true := by
  exact false_negative_certificate F _ (by simpa [restrictPrefix] using miss) w ok

end Fault

section Examples

/-- All four binary clauses on two variables, excluding each assignment once. -/
def square : Family (Fin 2) (Fin 4) :=
  fun i => {(0,decide (i.val<2)),(1,decide (i.val%2=0))}

private theorem square_wide : ∀ i, 2 ≤ (square i).card := by decide
private theorem square_no : ¬ ∃ a : Word (Fin 2), ∀ i, ∃ l ∈ square i, a l.1=l.2 := by decide

/-- A concrete unsatisfiable image of the reduction passes the orientation
and load test. Its fourteen rows use ten copied variables. -/
theorem relaxed_unsat_example :
    halfAllocation (expand square) ∧ ¬ hasModel (expand square) :=
  ⟨expanded_half_allocation _ square_wide,fun ⟨a,ok⟩ => square_no ⟨fun v => a (0,v),project_model _ a ok⟩⟩

private def unaryProposal {m : ℕ} (S : Family (Fin 1) (Fin m)) : Option (Word (Fin 1)) :=
  if (List.finRange m).all (fun i => decide (passes (S i) (fun _ => false))) then some (fun _ => false)
  else if (List.finRange m).all (fun i => decide (passes (S i) (fun _ => true))) then some (fun _ => true)
  else none

private def opposite : Family (Fin 1) (Fin 2) := fun i => {(0,decide (i.val=0))}
private def same : Family (Fin 1) (Fin 2) := fun _ => {(0,true)}

#guard (labels 2 4).length == 14
#guard Fintype.card (Copy 2 4) == 10
#guard budget square initial == 4
#guard (writeCNF square).clauses.size == 4
#guard firstFailure opposite (List.finRange 2) (fun _ => false) == some 0
#guard match drive unaryProposal (firstFailure opposite (List.finRange 2)) 2 initial with
  | .unsat => true | _ => false
#guard match drive unaryProposal (firstFailure same (List.finRange 2)) 2 initial with
  | .model a => a 0 | _ => false
#guard match drive unaryProposal (firstFailure same (List.finRange 2)) 0 initial with
  | .timeout => true | _ => false

end Examples

#print axioms readCNF_spec
#print axioms simulate_complete
#print axioms project_model
#print axioms selected_atMostTwo
#print axioms hidden_two_transfer
#print axioms ordinary_SAT_transfer
#print axioms hidden_counterinstance
#print axioms candidate_sound
#print axioms audit_missed_model
#print axioms refine_progress
#print axioms width_bound
#print axioms full_protocol
#print axioms satProposal_spec
#print axioms general_to_hidden
#print axioms injective_protocol
#print axioms triangle_pair
#print axioms triangle_minimal
#print axioms expanded_frequency
#print axioms expanded_half_allocation
#print axioms relaxed_unsat_example

end OMA.SATFeedback
