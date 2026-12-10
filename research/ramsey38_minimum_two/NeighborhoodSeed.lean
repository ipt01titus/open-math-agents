import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

namespace RamseyNeighborhood

open Finset SimpleGraph
open scoped Classical

theorem pair_hits_six {V : Type*} (G : SimpleGraph V)
    (triangle : G.CliqueFree 3) (eight : Gᶜ.CliqueFree 8) {v x y : V}
    (vx : G.Adj v x) (vy : G.Adj v y) (xy : x ≠ y)
    (s : Finset V) (old : ∀ z ∈ s, ¬G.Adj v z) (hs : Gᶜ.IsNClique 6 s) :
    ∃ z ∈ s, G.Adj x z ∨ G.Adj y z := by
  classical
  by_contra! missing
  have nxy : ¬G.Adj x y := G.isIndepSet_neighborSet_of_triangleFree triangle v vx vy xy
  have add_y : ∀ z ∈ s, Gᶜ.Adj y z := by
    intro z hz
    exact ⟨fun e => old z hz (e ▸ vy), (missing z hz).2⟩
  apply eight _ ((hs.insert add_y).insert (a := x) ?_)
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact ⟨xy,nxy⟩
  · exact ⟨fun e => old z hz (e ▸ vx), (missing z hz).1⟩

/-- Any counterexample with a vertex of degree d yields a labelled seed and d compatible traces. -/
theorem necessary_seed (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj]
    (triangle : G.CliqueFree 3) (eight : Gᶜ.CliqueFree 8) (v : Fin 28) (d n : Nat)
    (deg : G.degree v = d) (order : 27 - d = n) :
    ∃ D : SimpleGraph (Fin n), D.CliqueFree 3 ∧ Dᶜ.CliqueFree 7 ∧
      ∃ traces : Fin d → Finset (Fin n),
        (∀ i, Dᶜ.IsClique (traces i)) ∧
        ∀ i j, i ≠ j → ∀ s : Finset (Fin n), Dᶜ.IsNClique 6 s →
          ∃ z ∈ s, z ∈ traces i ∨ z ∈ traces j := by
  classical
  have cardA : Fintype.card (G.neighborSet v) = d := by
    rw [G.card_neighborSet_eq_degree, deg]
  have cardB : Fintype.card (Gᶜ.neighborSet v) = n := by
    rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.degree_compl, Fintype.card_fin, deg]
    exact order
  let ai := (Fintype.equivFinOfCardEq cardA).symm
  let bi := (Fintype.equivFinOfCardEq cardB).symm
  let a : Fin d ↪ Fin 28 := ai.toEmbedding.trans (.subtype _)
  let b : Fin n ↪ Fin 28 := bi.toEmbedding.trans (.subtype _)
  have adjA (i : Fin d) : G.Adj v (a i) := (ai i).property
  have adjB (i : Fin n) : Gᶜ.Adj v (b i) := (bi i).property
  let D := G.comap b
  let traces := fun i => univ.filter (fun z : Fin n => G.Adj (a i) (b z))
  have liftIndependent {k : Nat} {s : Finset (Fin n)} (h : Dᶜ.IsNClique k s) :
      Gᶜ.IsNClique k (s.map b) := by
    refine ⟨?_, (card_map _).trans h.2⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact ⟨hxy, (h.1 hi hj (fun e => hxy (congrArg b e))).2⟩
  refine ⟨D, ?_, ?_, traces, ?_, ?_⟩
  · intro s h
    apply triangle (s.map b)
    exact (SimpleGraph.IsNClique.mono (map_comap_le b G) h.map)
  · intro s h
    apply eight _ ((liftIndependent h).insert (a := v) ?_)
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    exact adjB i
  · intro i x hx y hy xy
    have nx := (mem_filter.mp hx).2
    have ny := (mem_filter.mp hy).2
    exact ⟨xy, G.isIndepSet_neighborSet_of_triangleFree triangle (a i) nx ny (b.injective.ne xy)⟩
  · intro i j ij s hs
    obtain ⟨w, hw, edge⟩ := pair_hits_six G triangle eight (adjA i) (adjA j) (a.injective.ne ij)
      (s.map b) (by
        intro z hz
        obtain ⟨k, _, rfl⟩ := mem_map.mp hz
        exact (adjB k).2) (liftIndependent hs)
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hw
    exact ⟨k, hk, by simpa [traces] using edge⟩

#print axioms RamseyNeighborhood.necessary_seed
end RamseyNeighborhood
