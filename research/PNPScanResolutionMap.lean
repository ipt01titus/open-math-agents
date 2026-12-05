import Mathlib
/-! Line-preserving transport of resolution DAGs through signed literal and
constant substitutions. Tautological images are skipped and each surviving
line is represented by a subclause. -/
namespace ScanResolutionMap
inductive Atom (V : Type) where
  | fixed (b : Bool)
  | lit (v : V) (b : Bool)
deriving DecidableEq
open Atom Finset
def opp {V} : Atom V → Atom V
  | fixed b => fixed (!b)
  | lit v b => lit v (!b)
def eval {V} (s : V → Bool) : Atom V → Bool
  | fixed b => b
  | lit v b => decide (s v = b)
abbrev Clause (V : Type) := Finset (Atom V)
def Clean {V} (c : Clause V) := ∃ s : V → Bool, ∀ a ∈ c, eval s a = false
def isLit {V} : Atom V → Bool
  | fixed _ => false
  | lit _ _ => true
def core {V} (c : Clause V) := c.filter (fun a => isLit a = true)
theorem core_mono {V} {a b : Clause V} (h : a ⊆ b) : core a ⊆ core b :=
  filter_subset_filter _ h
theorem clean_sub {V} {a b : Clause V} (h : a ⊆ b) (hb : Clean b) : Clean a :=
  let ⟨s,hs⟩ := hb; ⟨s,fun v hv => hs v (h hv)⟩

theorem clean_free {V} [DecidableEq V] (v : V) (b : Bool) (C : Clause V)
    (h : Clean C) (hn : lit v (!b) ∉ C) : Clean (insert (lit v b) C) := by
  obtain ⟨s,hs⟩ := h
  refine ⟨Function.update s v (!b),?_⟩
  intro t ht
  rcases mem_insert.mp ht with rfl|ht
  · cases b <;> simp [eval]
  · have old := hs t ht
    cases t with
    | fixed z => exact old
    | lit u z =>
      by_cases e : u=v
      · subst u
        have nz : z ≠ !b := fun eq => hn (eq ▸ ht)
        cases b <;> cases z <;> simp_all [eval]
      · simpa [eval,Function.update_of_ne e] using old

abbrev Supply (V : Type) := Finset (Clause V)
def Holds {V} (S : Supply V) (c : Clause V) := ∃ r ∈ S, r ⊆ core c
def Cover {V} (S : Supply V) (c : Clause V) := Clean c → Holds S c

inductive Move {V} [DecidableEq V] (S : Supply V) : Clause V → Prop where
  | reuse {r} : r ∈ S → Move S r
  | resolve {r t} (v : V) (b : Bool) : r ∈ S → t ∈ S →
      lit v b ∈ r → lit v (!b) ∈ t →
      Move S (r.erase (lit v b) ∪ t.erase (lit v (!b)))

theorem local_step {V} [DecidableEq V] (S : Supply V) (A B : Clause V) (p : Atom V)
    (left : Cover S (insert p A)) (right : Cover S (insert (opp p) B))
    (ok : Clean (A ∪ B)) : ∃ r, Move S r ∧ r ⊆ core (A ∪ B) := by
  have ha := clean_sub (subset_union_left : A ⊆ A ∪ B) ok
  have hb := clean_sub (subset_union_right : B ⊆ A ∪ B) ok
  have stripped (C : Clause V) (z : Atom V) (r : Clause V) (hr : r ⊆ core (insert z C)) :
      r.erase z ⊆ core C := by
    intro x hx
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    obtain ⟨hx,live⟩ := mem_filter.mp (hr mem)
    exact mem_filter.mpr ⟨(mem_insert.mp hx).resolve_left ne,live⟩
  have useFalse (C : Clause V) (hc : Clean C) (hcS : Cover S (insert (fixed false) C))
      (sub : C ⊆ A ∪ B) : ∃ r, Move S r ∧ r ⊆ core (A ∪ B) := by
    obtain ⟨s,hs⟩ := hc
    obtain ⟨r,hr,subr⟩ := hcS ⟨s,by simpa [eval] using hs⟩
    refine ⟨r,.reuse hr,?_⟩
    intro x hx
    obtain ⟨hx,live⟩ := mem_filter.mp (subr hx)
    rcases mem_insert.mp hx with rfl|h
    · simp [isLit] at live
    · exact mem_filter.mpr ⟨sub h,live⟩
  cases p with
  | fixed b => cases b with
             | false => exact useFalse A ha left subset_union_left
             | true => exact useFalse B hb right subset_union_right
  | lit v b =>
    by_cases inL : lit v b ∈ A ∪ B
    · have sub : insert (lit v b) A ⊆ A ∪ B := insert_subset inL subset_union_left
      obtain ⟨r,hr,hs⟩ := left (clean_sub sub ok)
      exact ⟨r,.reuse hr,hs.trans (core_mono sub)⟩
    by_cases inR : lit v (!b) ∈ A ∪ B
    · have sub : insert (lit v (!b)) B ⊆ A ∪ B := insert_subset inR subset_union_right
      obtain ⟨r,hr,hs⟩ := right (clean_sub sub ok)
      exact ⟨r,.reuse hr,hs.trans (core_mono sub)⟩
    obtain ⟨r,hr,sr⟩ := left (clean_free v b A ha (fun h => inR (mem_union_left _ h)))
    have hn : lit v (!(!b)) ∉ B := by simpa using fun h => inL (mem_union_right A h)
    obtain ⟨t,ht,st⟩ := right (clean_free v (!b) B hb hn)
    have rr := (stripped A _ r sr).trans (core_mono (subset_union_left : A ⊆ A ∪ B))
    have tt := (stripped B _ t st).trans (core_mono (subset_union_right : B ⊆ A ∪ B))
    by_cases rp : lit v b ∈ r
    · by_cases tp : lit v (!b) ∈ t
      · exact ⟨_,.resolve v b hr ht rp tp, union_subset rr tt⟩
      · exact ⟨t,.reuse ht,by simpa [opp,erase_eq_of_notMem tp] using tt⟩
    · exact ⟨r,.reuse hr,by simpa [erase_eq_of_notMem rp] using rr⟩

/-- History is a shared DAG supply, so reusing a derived line incurs no expansion. -/
inductive Deriv {V} [DecidableEq V] (F : Supply V) : ℕ → Supply V → Prop where
  | start : Deriv F 0 ∅
  | ax {n S c} : Deriv F n S → c ∈ F → Deriv F (n+1) (insert c S)
  | step {n S c} : Deriv F n S → Move S c → Deriv F (n+1) (insert c S)

theorem transport {U V} [DecidableEq U] [DecidableEq V]
    (f : Atom U → Atom V) (neg : ∀ v b, f (lit v (!b)) = opp (f (lit v b)))
    (F : Supply U) (G : Supply V) (inputs : ∀ c ∈ F, Cover G (c.image f))
    {n S} (D : Deriv F n S) :
    ∃ k T, k ≤ n ∧ Deriv G k T ∧ ∀ c ∈ S, Cover T (c.image f) := by
  induction D with
  | start => exact ⟨0,∅,le_rfl,.start,by simp⟩
  | @ax n S c prev hc ih =>
    obtain ⟨k,T,hk,dt,old⟩ := ih
    by_cases ok : Clean (c.image f)
    · obtain ⟨r,hr,sr⟩ := inputs c hc ok
      refine ⟨k+1,insert r T,by omega,.ax dt hr,?_⟩
      intro q hq clean
      rcases mem_insert.mp hq with rfl|hq
      · exact ⟨r,mem_insert_self ..,sr⟩
      · obtain ⟨a,ha,sa⟩ := old q hq clean
        exact ⟨a,mem_insert_of_mem ha,sa⟩
    · exact ⟨k,T,by omega,dt,by simpa [Cover,ok] using old⟩
  | @step n S c prev hm ih =>
    obtain ⟨k,T,hk,dt,old⟩ := ih
    by_cases ok : Clean (c.image f)
    · have fresh : ∃ r, Move T r ∧ r ⊆ core (c.image f) := by
        cases hm with
        | reuse h =>
          obtain ⟨r,hr,hs⟩ := old c h ok
          exact ⟨r,.reuse hr,hs⟩
        | @resolve r t v b hr ht rp tp =>
          have l := old r hr
          have j := old t ht
          have lr : insert (f (lit v b)) ((r.erase (lit v b)).image f) = r.image f := by
            rw [← image_insert,insert_erase rp]
          have tr : insert (opp (f (lit v b))) ((t.erase (lit v (!b))).image f) = t.image f := by
            rw [← neg,← image_insert,insert_erase tp]
          rw [image_union] at ok ⊢
          exact local_step T _ _ _ (lr ▸ l) (tr ▸ j) ok
      obtain ⟨r,hr,sr⟩ := fresh
      refine ⟨k+1,insert r T,by omega,.step dt hr,?_⟩
      intro q hq clean
      rcases mem_insert.mp hq with rfl|hq
      · exact ⟨r,mem_insert_self ..,sr⟩
      · obtain ⟨a,ha,sa⟩ := old q hq clean
        exact ⟨a,mem_insert_of_mem ha,sa⟩
    · exact ⟨k,T,by omega,dt,by simpa [Cover,ok] using old⟩

theorem refutation {U V} [DecidableEq U] [DecidableEq V]
    (f : Atom U → Atom V) (neg : ∀ v b, f (lit v (!b)) = opp (f (lit v b)))
    (F : Supply U) (G : Supply V) (inputs : ∀ c ∈ F, Cover G (c.image f))
    {n S} (D : Deriv F n S) (done : ∅ ∈ S) :
    ∃ k T, k ≤ n ∧ Deriv G k T ∧ ∅ ∈ T := by
  obtain ⟨k,T,hk,dt,h⟩ := transport f neg F G inputs D
  have ok : Clean ((∅ : Clause U).image f) := ⟨fun _ => false,by simp⟩
  obtain ⟨r,hr,sr⟩ := h _ done ok
  have he : r=∅ := by simpa [core] using sr
  exact ⟨k,T,hk,dt,he ▸ hr⟩

#print axioms refutation
end ScanResolutionMap
