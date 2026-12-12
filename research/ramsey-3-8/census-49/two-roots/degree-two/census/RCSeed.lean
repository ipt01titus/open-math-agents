import RCEmbed
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
namespace RamseyCensus
open Finset SimpleGraph
open scoped Classical
variable {V : Type*}

theorem nonneighbors {G : SimpleGraph V} {z : V} {q t : Nat} (b : Fin q ↪ V)
    (anti : ∀ i, Gᶜ.Adj z (b i)) (free : Gᶜ.CliqueFree (t+1)) :
    (G.comap b)ᶜ.CliqueFree t := by
  classical
  intro s h
  have lift : Gᶜ.IsNClique t (s.map b) := by
    refine ⟨?_,(card_map _).trans h.2⟩
    intro x hx y hy xy
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    exact ⟨xy,(h.1 hi hj (fun e => xy (congrArg b e))).2⟩
  apply free _ (lift.insert (a := z) ?_)
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  exact anti i

def IsSeed (q : Nat) (g h : Code) : Prop :=
  (∀ i : Fin (q+1), edge h 0 i = false ∧ edge h i 0 = false) ∧
  ∀ i j : Fin q, edge h i.succ j.succ = edge g i j

theorem seedFits {G : SimpleGraph V} {z : V} {q t : Nat} {src dest : Array Code}
    (b : Fin q ↪ V) (anti : ∀ i, Gᶜ.Adj z (b i))
    (tri : G.CliqueFree 3) (free : Gᶜ.CliqueFree (t+1)) (complete : Complete t q src)
    (seeds : ∀ j : Fin src.size, ∃ k : Fin dest.size, IsSeed q src[j] dest[k]) :
    ∃ k : Fin dest.size, Fits G z {x | ¬G.Adj z x} (q+1) dest[k] := by
  classical
  let inc := SimpleGraph.Embedding.comap b G
  obtain ⟨j,e,he⟩ := complete _ (tri.comap inc.isContained) (nonneighbors b anti free)
  obtain ⟨k,zero,shift⟩ := seeds j
  let f := Fin.cons (α := fun _ : Fin (q+1) => V) z (fun i => b (e i))
  have fi : Function.Injective f := Fin.cons_injective_iff.mpr ⟨by
    rintro ⟨i,h⟩
    exact (anti (e i)).1 h.symm, b.injective.comp e.injective⟩
  refine ⟨k,⟨f,fi⟩,Nat.zero_lt_succ _,?_,?_,?_⟩
  · change f 0 = z
    simp [f]
  · intro i
    induction i using Fin.cases with
    | zero => exact G.loopless.irrefl _
    | succ i => exact (anti (e i)).2
  · intro i j
    change G.Adj (f i) (f j) ↔ _
    induction i using Fin.cases <;> induction j using Fin.cases
    · simp [f]; exact (zero 0).1
    · rename_i j
      simp [f,(anti (e j)).2]; exact (zero j.succ).1
    · rename_i i
      have ha : ¬ G.Adj (b (e i)) z := fun a => (anti (e i)).2 a.symm
      simp [f,ha]; exact (zero i.succ).2
    · rename_i i j
      exact (he i j).trans (iff_of_eq (congrArg (fun x => x = true) (shift i j).symm))

theorem stepAtIndex {t n : Nat} {src dest : Array Code}
    (w : Window (fun j => RootStep t n (src[j]?.getD #[]) dest) 0 src.size)
    (j : Fin src.size) : RootStep t n src[j] dest := by
  have h := w j (Nat.zero_le _) (by simpa using j.isLt)
  simpa [j.isLt] using h
end RamseyCensus
