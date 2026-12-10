import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic

namespace RamseyCensus
open Finset SimpleGraph
open scoped Classical
abbrev Code := Array Nat
def edge (g : Code) (i j : Nat) : Bool := (g[i]?.getD 0).testBit j
def extended (n : Nat) (g : Code) (m i j : Nat) : Bool :=
  if i = n then if j = n then false else m.testBit j
  else if j = n then m.testBit i else edge g i j
def Represents {n : Nat} (G : SimpleGraph (Fin n)) (g : Code) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ i j, G.Adj (e i) (e j) ↔ edge g i j = true
def Complete (t n : Nat) (cat : Array Code) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → Gᶜ.CliqueFree t →
    ∃ k : Fin cat.size, Represents G cat[k]
def Legal (t n : Nat) (g : Code) (m : Nat) : Prop :=
  (∀ i j : Fin n, m.testBit i → m.testBit j → edge g i j = false) ∧
  (∀ s : Finset (Fin n), s.card + 1 = t →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → edge g i j = false) → ∃ i ∈ s, m.testBit i)
def Mapped (n : Nat) (g : Code) (m : Nat) (h : Code) : Prop :=
  ∃ p : Equiv.Perm (Fin (n+1)), ∀ i j : Fin (n+1),
     extended n g m i j = edge h (p i) (p j)
def Step (t n : Nat) (g : Code) (dest : Array Code) : Prop :=
  ∀ m < 2^n, Legal t n g m → ∃ j : Fin dest.size, Mapped n g m dest[j]
theorem start (t : Nat) : Complete t 0 #[#[]] := by
  intro G _ _
  exact ⟨0, Equiv.refl _, fun i => Fin.elim0 i⟩
theorem grow {t n : Nat} {src dest : Array Code} (prev : Complete t n src)
    (steps : ∀ j : Fin src.size, Step t n src[j] dest) : Complete t (n+1) dest := by
  classical
  intro G tri free
  let z := Fin.last n
  let H := G.comap (Fin.castSuccEmb : Fin n ↪ Fin (n+1))
  let inc : H ↪g G := SimpleGraph.Embedding.comap Fin.castSuccEmb G
  let inc' : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv inc
  obtain ⟨idx,e,he⟩ := prev H (tri.comap inc.isContained) (free.comap inc'.isContained)
  let f : Fin n → Fin (n+1) := fun i => (e i).castSucc
  have inj : Function.Injective f := Fin.castSucc_injective _ |>.comp e.injective
  let ft := Fin.snoc (α := fun _ : Fin (n+1) => Fin (n+1)) f z
  have ftinj : Function.Injective ft := Fin.snoc_injective_iff.mpr ⟨inj, by
    rintro ⟨i,hi⟩
    exact Fin.castSucc_ne_last (e i) hi⟩
  let perm := Equiv.ofBijective ft ⟨ftinj, Finite.injective_iff_surjective.mp ftinj⟩
  let bits := List.ofFn (fun i : Fin n => decide (G.Adj z (f i)))
  let bv := BitVec.ofBoolListLE bits
  let m := bv.toNat
  have bound : m < 2^n := by simpa [bits] using bv.isLt
  have test (i : Fin n) : m.testBit i = decide (G.Adj z (f i)) := by
    change bv.getLsbD i = _
    rw [show bv.getLsbD i.val = bits.getD i.val false from BitVec.getLsbD_ofBoolListLE]
    rw [List.getD_eq_getElem _ _ (by simpa [bits] using i.isLt)]
    simp [bits]
  have graph (i j : Fin n) : G.Adj (f i) (f j) ↔ edge src[idx] i j = true := he i j
  have mixed (i j : Fin (n+1)) :
      G.Adj (perm i) (perm j) ↔ extended n src[idx] m i j = true := by
    change G.Adj (Fin.snoc (α := fun _ : Fin (n+1) => Fin (n+1)) f z i) (Fin.snoc (α := fun _ : Fin (n+1) => Fin (n+1)) f z j) ↔ _
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp [extended]
    · rename_i j
      simp [extended, test j, Nat.ne_of_lt j.isLt]
    · rename_i i
      simpa [extended, test i, Nat.ne_of_lt i.isLt] using
        (G.adj_comm (u := f i) (v := z))
    · rename_i i j
      simpa [extended, Nat.ne_of_lt i.isLt, Nat.ne_of_lt j.isLt] using graph i j
  have legal : Legal t n src[idx] m := by
    constructor
    · intro i j hi hj
      rw [test, decide_eq_true_eq] at hi hj
      apply Bool.eq_false_iff.mpr
      intro h
      have a := (graph i j).mpr h
      exact G.isIndepSet_neighborSet_of_triangleFree tri z hi hj a.ne a
    · intro s card independent
      by_contra! misses
      let F : Fin n ↪ Fin (n+1) := ⟨f,inj⟩
      have cs : Gᶜ.IsNClique s.card (s.map F) := by
        refine ⟨?_, card_map _⟩
        intro x hx y hy xy
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
        refine ⟨xy, fun a => ?_⟩
        have h := independent i hi j hj (fun h => xy (congrArg F h))
        exact Bool.noConfusion (h.symm.trans ((graph i j).mp a))
      have inert (w) (hw : w ∈ s.map F) : Gᶜ.Adj z w := by
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
        refine ⟨(Fin.castSucc_ne_last (e i)).symm, ?_⟩
        have h := misses i hi
        intro a
        have hit : m.testBit i = true := (test i).trans (decide_eq_true a)
        simp [hit] at h
      exact free _ (card ▸ cs.insert inert)
  obtain ⟨k,p,hp⟩ := steps idx m bound legal
  refine ⟨k,p.symm.trans perm, ?_⟩
  intro i j
  change G.Adj (perm (p.symm i)) (perm (p.symm j)) ↔ edge dest[k] i j = true
  rw [mixed, hp, p.apply_symm_apply, p.apply_symm_apply]
end RamseyCensus
