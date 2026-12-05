import PNPSATJointEncoding
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Joint rectangle factoring with at most two selected occurrences per variable

A full product of p left literals and q right literals expresses that either
all left literals or all right literals hold. The usual one-selector rectangle
rewrite is bounded variable addition (Manthey, Heule, Biere 2012). Here we use
p+q ordered flags linked by one-way implications so the hidden unit witness
can use each name at most twice. The exact parameter is p+q-1.
-/
namespace OMA.SATFeedback.Rectangle
open Finset Deficiency Joint
variable {k : ℕ} {V : Type} [DecidableEq V]
abbrev Port (k : ℕ) := Fin (k+1)
abbrev Copies (k : ℕ) (V : Type) := Port k × V
abbrev Ext (k : ℕ) := Port k ⊕ Fin k
abbrev Var (k : ℕ) (V : Type) := Copies k V ⊕ Port k
abbrev Label (k : ℕ) (V : Type) := Copies k V ⊕ Ext k

def side (cut : ℕ) (i : Port k) := decide (i.val < cut)
def block (cut : ℕ) (lit : Port k → Lit V) (a : Word V) : Prop :=
  ∀ i j, side cut i = true → side cut j = false → holds a (lit i) ∨ holds a (lit j)

omit [DecidableEq V] in
private theorem chooseFlag (cut : ℕ) (lit : Port k → Lit V) (a : Word V) (ok : block cut lit a) :
    ∃ b : Bool, ∀ i, b ≠ side cut i → holds a (lit i) := by
  classical
  by_cases all : ∀ i, side cut i = true → holds a (lit i)
  · exact ⟨false,fun i h => all i (by cases e : side cut i <;> simp_all)⟩
  · push Not at all
    obtain ⟨i,left,miss⟩ := all
    exact ⟨true,fun j h => (ok i j left (by cases e : side cut j <;> simp_all)).resolve_left miss⟩

def guards : Family (Copies k V) (Copies k V)
  | (i,v) => {((i,v),false),((next i,v),true)}
def visible (lit : Port k → Lit V) : Family (Copies k V) (Ext k)
  | .inl i => {((i,(lit i).1),(lit i).2)}
  | .inr _ => ∅
def flags (cut : ℕ) : Family (Port k) (Ext k)
  | .inl i => {(i,side cut i)}
  | .inr j => {(j.castSucc,false),(j.succ,true)}
def encode (cut : ℕ) (lit : Port k → Lit V) : Family (Var k V) (Label k V) :=
  anchored guards (visible lit) (flags cut)

theorem encoded_deficit [Fintype V] (cut : ℕ) (lit : Port k → Lit V) :
    deficit (encode cut lit) = k := by
  rw [encode,anchored_deficit _ _ _ (by rintro ⟨i,v⟩; simp [guards,names])]
  apply le_antisymm
  · apply (deficit_le_iff _ _).mpr
    intro A
    have incl : A.toLeft ⊆ neighbors (flags cut) A := by
      intro i hi
      exact mem_biUnion.mpr ⟨.inl i,mem_toLeft.mp hi,mem_image.mpr ⟨(i,side cut i),by simp [flags],rfl⟩⟩
    have h := card_toLeft_add_card_toRight (u:=A)
    have l := card_le_card incl
    have r : A.toRight.card ≤ k := by simpa using card_le_card (subset_univ A.toRight)
    omega
  · have l := subset_lower (flags (k:=k) cut) univ
    have u := card_le_card (subset_univ (neighbors (flags (k:=k) cut) univ))
    simp only [card_univ,Fintype.card_sum,Fintype.card_fin,Ext,Port] at l u
    omega

private theorem implication (x y : Bool) (ok : x=false ∨ y=true) : x ≤ y := by
  revert x y
  decide

private theorem cycle_agrees {w : Port k → Bool} (edges : ∀ i, w i ≤ w (next i)) (i : Port k) :
    w i = w 0 := by
  have order : Monotone w := Fin.monotone_iff_le_succ.mpr (fun j => by
    simpa [next,finRotate_of_lt j.isLt] using edges j.castSucc)
  have last : w (Fin.last k) ≤ w 0 := by simpa [next,finRotate_last] using edges (Fin.last k)
  exact le_antisymm ((order (Fin.le_last i)).trans last) (order (Fin.zero_le i))

/-- Any model including a nonconstant sequence of flags projects correctly. -/
theorem project (cut : ℕ) (lit : Port k → Lit V) (a : Word (Var k V)) (ok : models (encode cut lit) a) :
    block cut lit (fun v => a (.inl (0,v))) := by
  let x := fun v : Copies k V => a (.inl v)
  let z := fun i : Port k => a (.inr i)
  have split : Sum.elim x z = a := funext (fun t => by cases t <;> rfl)
  have test (r) := ok r
  rw [← split] at test
  have same (i : Port k) (v : V) : x (i,v)=x (0,v) := by
    apply cycle_agrees (w:=fun j => x (j,v))
    intro j
    have good := (merge_passes _ _ x z).mp (test (.inl (j,v)))
    apply implication
    simpa [passes,guards,holds] using good
  have monot : Monotone z := by
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    have good := (merge_passes _ _ x z).mp (test (.inr (.inr j)))
    apply implication
    simpa [passes,visible,flags,holds] using good
  have port (i : Port k) : holds (fun v => a (.inl (0,v))) (lit i) ∨ z i = side cut i := by
    have good := (merge_passes _ _ x z).mp (test (.inr (.inl i)))
    change x (0,(lit i).1)=(lit i).2 ∨ z i=side cut i
    simpa [passes,visible,flags,holds,same] using good
  intro i j hi hj
  by_contra! h
  have left := (port i).resolve_left h.1
  have right := (port j).resolve_left h.2
  have ij : i ≤ j := by
    change i.val ≤ j.val
    simp [side] at hi hj
    omega
  have m := monot ij
  rw [left,right,hi,hj] at m
  contradiction

def selection (cut : ℕ) (lit : Port k → Lit V) (a : Word V) (b : Bool) :
    Label k V → Lit (Var k V)
  | .inl (i,v) => if a v then (.inl (next i,v),true) else (.inl (i,v),false)
  | .inr (.inl i) => if b = side cut i then (.inr i,b) else (.inl (i,(lit i).1),(lit i).2)
  | .inr (.inr j) => if b then (.inr j.succ,true) else (.inr j.castSucc,false)

def word (a : Word V) (b : Bool) : Word (Var k V) := Sum.elim (fun v => a v.2) (fun _ => b)

private theorem selected_valid (cut : ℕ) (lit : Port k → Lit V) (a : Word V) (b : Bool)
    (needed : ∀ i, b ≠ side cut i → holds a (lit i)) (r : Label k V) :
    selection cut lit a b r ∈ encode cut lit r ∧ holds (word a b) (selection cut lit a b r) := by
  rcases r with ⟨i,v⟩|i|j
  · cases e : a v <;> simp [selection,e,encode,anchored,merge,guards,word,holds]
  · by_cases eq : b=side cut i
    · simp [selection,eq,encode,anchored,merge,flags,word,holds]
    · simpa [selection,eq,encode,anchored,merge,visible,word,holds] using needed i eq
  · cases b <;> simp [selection,encode,anchored,merge,flags,word,holds]

private def portTag : Label k V → Bool
  | .inr (.inl _) => true
  | _ => false

omit [DecidableEq V] in
private theorem tagged_inj (cut : ℕ) (lit : Port k → Lit V) (a : Word V) (b : Bool) :
    Function.Injective (fun r => (portTag r,(selection cut lit a b r).1)) := by
  rintro (⟨i,v⟩|i|i) (⟨j,u⟩|j|j) h
  all_goals try (simp [portTag] at h; done)
  · have e := congrArg Prod.snd h
    cases hv : a v <;> cases hu : a u <;> simp [selection,hv,hu,next] at e
    all_goals obtain ⟨hl,hr⟩ := e
    all_goals subst u
    all_goals first | contradiction | simp_all
  · cases hv : a v <;> cases b <;> simp [selection,hv] at h
  · by_cases hi : b=side cut i <;> by_cases hj : b=side cut j <;>
      simp [selection,hi,hj] at h
    all_goals simp_all
  · cases hu : a u <;> cases b <;> simp [selection,hu] at h
  · cases b <;> simpa [selection,portTag] using h

theorem selected_capacity [Fintype V] (cut : ℕ) (lit : Port k → Lit V) (a : Word V) (b : Bool) :
    atMostTwo (selection cut lit a b) := by
  intro v
  let S := univ.filter (fun r : Label k V => (selection cut lit a b r).1=v)
  have inj : Set.InjOn portTag (S : Set (Label k V)) := by
    intro i hi j hj eq
    apply tagged_inj cut lit a b
    exact Prod.ext eq ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  calc
    S.card = (S.image portTag).card := (card_image_of_injOn inj).symm
    _ ≤ (univ : Finset Bool).card := card_le_card (subset_univ _)
    _ = 2 := by decide

omit [DecidableEq V] in
private theorem selected_onto (cut : ℕ) (lit : Port k → Lit V) (a : Word V) (b : Bool)
    (lo : 0 < cut) (hi : cut ≤ k) : Function.Surjective (fun r => (selection cut lit a b r).1) := by
  rintro (⟨i,v⟩|i)
  · cases hv : a v with
    | false => exact ⟨.inl (i,v),by simp [selection,hv]⟩
    | true =>
      obtain ⟨j,hj⟩ := (finRotate (k+1)).surjective i
      exact ⟨.inl (j,v),by simp [selection,hv,next,hj]⟩
  · cases b with
    | true =>
      cases i using Fin.cases with
      | zero => exact ⟨.inr (.inl 0),by simp [selection,side,lo]⟩
      | succ j => exact ⟨.inr (.inr j),rfl⟩
    | false =>
      cases i using Fin.lastCases with
      | last => exact ⟨.inr (.inl (Fin.last k)),by simp [selection,side,Nat.not_lt.mpr hi]⟩
      | cast j => exact ⟨.inr (.inr j),rfl⟩

theorem selected_deficit [Fintype V] (cut : ℕ) (lit : Port k → Lit V) (a : Word V) (b : Bool)
    (lo : 0 < cut) (hi : cut ≤ k) : deficit (unitFamily (selection cut lit a b)) = k := by
  rw [unit_deficit,image_univ_of_surjective (selected_onto cut lit a b lo hi),card_univ]
  simp [Label,Var,Ext,Port]
  omega

/-- Existence and projection on individual inputs, including the hidden
witness with at most two occurrences, exact deficiency and honest signs. -/
theorem block_certificate [Fintype V] (cut : ℕ) (lit : Port k → Lit V) (a : Word V)
    (lo : 0 < cut) (hi : cut ≤ k) :
    block cut lit a ↔ ∃ (b : Bool) (h : Label k V → Lit (Var k V)), atMostTwo h ∧
      deficit (unitFamily h)=k ∧ ∀ r, h r ∈ encode cut lit r ∧ holds (word a b) (h r) := by
  constructor
  · intro ok
    obtain ⟨b,good⟩ := chooseFlag cut lit a ok
    exact ⟨b,selection cut lit a b,selected_capacity cut lit a b,selected_deficit cut lit a b lo hi,
      selected_valid cut lit a b good⟩
  · rintro ⟨b,h,_,_,cert⟩
    exact project cut lit (word a b) (fun r => ⟨h r,(cert r).1,(cert r).2⟩)

/-- The subformula can be replaced inside any conjunction on the original
variables; its satisfying assignments project and extend in both directions. -/
theorem replace_in_context [Fintype V] (cut : ℕ) (lit : Port k → Lit V)
    (lo : 0 < cut) (hi : cut ≤ k) (R : Word V → Prop) :
    (∃ a, R a ∧ block cut lit a) ↔
      ∃ w, R (fun v => w (.inl (0,v))) ∧ models (encode cut lit) w := by
  constructor
  · rintro ⟨a,hr,ok⟩
    obtain ⟨b,h,_,_,cert⟩ := (block_certificate cut lit a lo hi).mp ok
    exact ⟨word a b,hr,fun i => ⟨h i,(cert i).1,(cert i).2⟩⟩
  · rintro ⟨w,hr,ok⟩
    exact ⟨_,hr,project cut lit w ok⟩

theorem trial_transfer [Fintype V] (cut : ℕ) (lit : Port k → Lit V)
    (lo : 0 < cut) (hi : cut ≤ k) (C : Checker (encode cut lit))
    (T : Tree (Var k V) (Label k V))
    (winsOn : ∀ h : Label k V → Lit (Var k V), atMostTwo h → deficit (unitFamily h)=k →
      (∃ w, ∀ i, holds w (h i)) → wins h T) :
    (∃ a, block cut lit a) ↔ ∃ w, simulate C.call T=some w := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨b,h,cap,cost,cert⟩ := (block_certificate cut lit a lo hi).mp ok
    exact simulate_complete C h (fun i => (cert i).1) T
      (winsOn h cap cost ⟨word a b,fun i => (cert i).2⟩)
  · rintro ⟨w,out⟩
    exact ⟨_,project cut lit w (simulate_sound C T out)⟩

section Networks
variable {Z E P L R : Type} [DecidableEq Z]

def wireAux (pin : P → Z) (sign : P → Bool) (src dst : E → Z) : Family Z (P ⊕ E)
  | .inl p => {(pin p,sign p)}
  | .inr e => {(src e,false),(dst e,true)}

def wireGraph (src dst : E → Z) : SimpleGraph Z :=
  SimpleGraph.fromEdgeSet (Set.range (fun e => s(src e,dst e)))

/-- In a connected network every extra flag beyond the first needs at least
one wire. Even a different wiring topology cannot beat ports minus one. -/
theorem network_lower [Fintype Z] [Fintype E] [Fintype P]
    (pin : P → Z) (sign : P → Bool) (src dst : E → Z) (conn : (wireGraph src dst).Connected) :
    Fintype.card P - 1 ≤ deficit (wireAux pin sign src dst) := by
  classical
  let es := (univ : Finset E).image (fun e => s(src e,dst e))
  have inSet (e : (wireGraph src dst).edgeSet) : e.val ∈ es := by
    have mem := e.property
    simp only [wireGraph,SimpleGraph.edgeSet_fromEdgeSet] at mem
    obtain ⟨i,hi⟩ := mem.1
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  let embed := fun e : (wireGraph src dst).edgeSet => (⟨e.val,inSet e⟩ : ↥es)
  have inject : Function.Injective embed := fun _ _ h => Subtype.ext (congrArg (fun u : ↥es => u.val) h)
  have edge := Nat.card_le_card_of_injective embed inject
  have mask : es.card ≤ Fintype.card E := (card_image_le).trans_eq (card_univ)
  have vertices := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card (α:=Z)] at vertices
  have size : Nat.card ↥es = es.card := by simp
  rw [size] at edge
  have raw := subset_lower (wireAux pin sign src dst) univ
  have used := card_le_card (subset_univ (neighbors (wireAux pin sign src dst) univ))
  rw [card_univ] at used
  rw [card_univ,Fintype.card_sum] at raw
  omega

def path (src dst : E → Z) (u v : Z) :=
  Relation.ReflTransGen (fun a b => ∃ e, src e=a ∧ dst e=b) u v

def feasibleWire (left : L → Z) (right : R → Z) (src dst : E → Z)
    (a : Word L) (b : Word R) : Prop :=
  ∃ z : Word Z, (∀ l, a l=true ∨ z (left l)=true) ∧
    (∀ r, b r=true ∨ z (right r)=false) ∧ ∀ e, z (src e)=true → z (dst e)=true

omit [DecidableEq Z] in
/-- All source flags must reach all sink flags if the wiring is to preserve
the full rectangle on distinct visible inputs. A missing path gives an
explicit unwanted visible assignment by setting just its two endpoints false. -/
theorem all_paths_necessary [DecidableEq L] [DecidableEq R]
    (left : L → Z) (right : R → Z) (src dst : E → Z)
    (correct : ∀ a b, feasibleWire left right src dst a b →
      ∀ l r, a l=true ∨ b r=true) (l : L) (r : R) : path src dst (left l) (right r) := by
  classical
  by_contra absent
  let a := fun x : L => decide (x≠l)
  let b := fun x : R => decide (x≠r)
  let z := fun x : Z => decide (path src dst (left l) x)
  have yes : feasibleWire left right src dst a b := by
    refine ⟨z,?_,?_,?_⟩
    · intro x
      by_cases eq : x=l
      · subst x; exact Or.inr (decide_eq_true (Relation.ReflTransGen.refl : path src dst (left l) (left l)))
      · exact Or.inl (decide_eq_true eq)
    · intro x
      by_cases eq : x=r
      · subst x; exact Or.inr (decide_eq_false absent)
      · exact Or.inl (decide_eq_true eq)
    · intro e he
      have reach : path src dst (left l) (src e) := of_decide_eq_true he
      exact decide_eq_true (reach.tail ⟨e,rfl,rfl⟩)
  simpa [a,b] using correct a b yes l r
end Networks

#print axioms network_lower
#print axioms all_paths_necessary
#print axioms replace_in_context
#print axioms trial_transfer
#print axioms encoded_deficit
#print axioms project
#print axioms selected_capacity
#print axioms selected_deficit
#print axioms block_certificate
end OMA.SATFeedback.Rectangle
