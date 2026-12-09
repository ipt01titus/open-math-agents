import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-! A certificate for 21 rows on seven colors. Every node supplies a finite
set of rows whose union of supports is too small. An avoiding graph must
accept an edge among those rows. Overlapping supports, rejected earlier
branches, and two sides of an existing triangle rule out candidate edges. -/
namespace RamseyRowCertificate
open Finset SimpleGraph
abbrev V := Fin 21
abbrev C := Fin 7
abbrev Edge := V × V
abbrev Support := V → Finset C
def selected (m : Nat) := (List.finRange 21).filter (fun i => m.testBit i.val)
def decode (data : List Nat) : Support := fun i =>
  Finset.univ.filter (fun c => (data[i.val]?.getD 0).testBit c.val)
def edges (s : List V) : List Edge := (s.product s).filter (fun p => decide (p.1 < p.2))
def block (A : Support) (P N : List Edge) (e : Edge) : Bool :=
  !(decide (Disjoint (A e.1) (A e.2))) || N.contains e ||
  P.any (fun q => q.1 == e.1 && P.contains (e.2,q.2))
def push (e : Edge) (P : List Edge) := e :: (e.2,e.1) :: P

def branches (visit : List Nat → List Edge → List Edge → Option (List Nat))
    (A : Support) (P N : List Edge) (ts : List Nat) : List Edge → Option (List Nat)
  | [] => some ts
  | e :: es =>
    if block A P N e then branches visit A P N ts es
    else do
      let tail ← visit ts (push e P) N
      branches visit A P (e::N) tail es

def walk (A : Support) : Nat → List Nat → List Edge → List Edge → Option (List Nat)
  | 0, _, _, _ => none
  | _+1, [], _, _ => none
  | fuel+1, mask::ts, P, N =>
    let s := selected mask
    if (s.toFinset.biUnion A).card < s.toFinset.card then
      branches (walk A fuel) A P N ts (edges s)
    else none

def Pos (G : SimpleGraph V) (p : List Edge) := ∀ e ∈ p, G.Adj e.1 e.2
def Neg (G : SimpleGraph V) (p : List Edge) := ∀ e ∈ p, ¬ G.Adj e.1 e.2
def Tri (G : SimpleGraph V) := ∀ x y z, G.Adj x z → G.Adj y z → ¬G.Adj x y
def Compatible (G : SimpleGraph V) (A : Support) :=
  ∀ x y, G.Adj x y → Disjoint (A x) (A y)
def Hall (G : SimpleGraph V) (A : Support) :=
  ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card

lemma blocked {G : SimpleGraph V} {A : Support} (tri : Tri G) (dis : Compatible G A)
    {P N : List Edge} (hp : Pos G P) (hn : Neg G N) (e : Edge)
    (h : block A P N e = true) : ¬ G.Adj e.1 e.2 := by
  intro adj
  simp only [block,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    List.contains_iff_mem,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (h|h)|⟨q,hq,eq,mem⟩
  · exact h (dis _ _ adj)
  · exact hn e h adj
  · have eq' : q.1 = e.1 := eq
    exact tri _ _ q.2 (eq' ▸ hp q hq) (hp (e.2,q.2) mem) adj

lemma sweep {G : SimpleGraph V} {A : Support} (tri : Tri G) (dis : Compatible G A)
    (visit : List Nat → List Edge → List Edge → Option (List Nat))
    (sound : ∀ ts p n out, Pos G p → Neg G n → visit ts p n = some out → False)
    (es : List Edge) (P N : List Edge) (ts out : List Nat) (hp : Pos G P) (hn : Neg G N)
    (ok : branches visit A P N ts es = some out) : Neg G es := by
  induction es generalizing N ts out with
  | nil => simp [Neg]
  | cons e es ih =>
    simp only [branches] at ok
    by_cases b : block A P N e
    · rw [if_pos b] at ok
      intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact blocked tri dis hp hn q b
      · exact ih N ts out hn ok q h
    · rw [if_neg b] at ok
      cases h : visit ts (push e P) N with
      | none => simp [h] at ok
      | some rest =>
        simp [h] at ok
        have no : ¬G.Adj e.1 e.2 := by
          intro adj
          apply sound ts (push e P) N rest _ hn h
          intro q hq
          simp only [push,List.mem_cons] at hq
          rcases hq with rfl|rfl|m
          · exact adj
          · exact adj.symm
          · exact hp q m
        have hn' : Neg G (e::N) := by
          intro q hq; rcases List.mem_cons.mp hq with rfl|m; exact no; exact hn q m
        intro q hq
        rcases List.mem_cons.mp hq with rfl|m
        · exact no
        · exact ih (e::N) rest out hn' ok q m

lemma denied {G : SimpleGraph V} {A : Support} (tri : Tri G) (dis : Compatible G A)
    (hall : Hall G A) (fuel : Nat) (ts : List Nat) (P N : List Edge) (out : List Nat)
    (hp : Pos G P) (hn : Neg G N) (ok : walk A fuel ts P N = some out) : False := by
  induction fuel generalizing P N ts out with
  | zero => simp [walk] at ok
  | succ fuel ih =>
    cases ts with
    | nil => simp [walk] at ok
    | cons m ts =>
      simp only [walk] at ok
      split at ok
      · rename_i small
        have forbidden := sweep tri dis (walk A fuel) (fun ts p n out hp hn ok => ih ts p n out hp hn ok)
          (edges (selected m)) P N ts out hp hn ok
        apply (Nat.not_lt_of_ge (hall (selected m).toFinset ?_)) small
        intro x hx y hy ne
        refine ⟨ne,fun adj => ?_⟩
        have find {i j} (hi : i ∈ (selected m).toFinset) (hj : j ∈ (selected m).toFinset) (lt : i < j) :
            (i,j) ∈ edges (selected m) := by
          simp [edges,List.mem_product,List.mem_toFinset.mp hi,List.mem_toFinset.mp hj,lt]
        rcases lt_or_gt_of_ne ne with lt|gt
        · exact forbidden _ (find hx hy lt) adj
        · exact forbidden _ (find hy hx gt) adj.symm
      · simp at ok

theorem excluded {A : Support} {fuel : Nat} {data : List Nat}
    (checked : walk A fuel data [] [] = some []) (G : SimpleGraph V) (tri : Tri G)
    (dis : Compatible G A) : ¬ Hall G A :=
  fun hall => denied tri dis hall fuel data [] [] [] (by simp [Pos]) (by simp [Neg]) checked
end RamseyRowCertificate

namespace RamseyRowCertificate
def validated (p : List Nat × List Nat) : Bool :=
  (walk (decode p.1) 256 p.2 [] [] == some [])
theorem listed_excluded (cases : List (List Nat × List Nat)) (checked : cases.all validated = true)
    (p : List Nat × List Nat) (mem : p ∈ cases) (G : SimpleGraph V) (tri : Tri G)
    (dis : Compatible G (decode p.1)) : ¬ Hall G (decode p.1) := by
  have h := List.all_eq_true.mp checked p mem
  exact excluded (by simpa [validated] using h) G tri dis
end RamseyRowCertificate
