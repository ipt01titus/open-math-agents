import RCTerminal
namespace RamseyCensus
open Finset SimpleGraph
open scoped Classical

theorem degree22_lower (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (free : Gᶜ.CliqueFree 7) (v : Fin 22) : 4 ≤ G.degree v := by
  classical
  by_contra! less
  have cb : 18 ≤ Fintype.card (Gᶜ.neighborSet v) := by
    rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.degree_compl, Fintype.card_fin]; omega
  let e := (Fintype.equivFin (Gᶜ.neighborSet v)).symm
  let b : Fin 18 ↪ Fin 22 := ((Fin.castLEEmb cb).trans e.toEmbedding).trans (.subtype _)
  have anti (i : Fin 18) : Gᶜ.Adj v (b i) := (e ((Fin.castLEEmb cb) i)).property
  let inc := SimpleGraph.Embedding.comap b G
  obtain ⟨empty,_⟩ := complete6_18 _ (tri.comap inc.isContained) (nonneighbors b anti free)
  exact Fin.elim0 empty

/-- The non-neighbours of a degree-four root form one of the seven seeds. Every
seven-set assembled from stable seed vertices and marked neighbours has a cross edge. -/
theorem degree22_four_seed (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (free : Gᶜ.CliqueFree 7) (v : Fin 22) (deg : G.degree v = 4) :
    ∃ (j : Fin seven.size) (a : Fin 4 ≃ G.neighborSet v) (b : Fin 17 ≃ Gᶜ.neighborSet v),
      (∀ i k : Fin 17, G.Adj (b i).val (b k).val ↔ edge seven[j] i k = true) ∧
      (∀ i k : Fin 4, ¬ G.Adj (a i).val (a k).val) ∧
      ∀ (I : Finset (Fin 4)) (S : Finset (Fin 17)), I.card + S.card = 7 →
        (∀ i ∈ S, ∀ k ∈ S, i ≠ k → edge seven[j] i k = false) →
        ∃ i ∈ I, ∃ k ∈ S, G.Adj (a i).val (b k).val := by
  classical
  have cb : Fintype.card (Gᶜ.neighborSet v) = 17 := by
    rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.degree_compl, Fintype.card_fin,deg]
  have ca : Fintype.card (G.neighborSet v) = 4 := by rw [G.card_neighborSet_eq_degree,deg]
  let a := (Fintype.equivFinOfCardEq ca).symm
  let b₀ := (Fintype.equivFinOfCardEq cb).symm
  let emb : Fin 17 ↪ Fin 22 := b₀.toEmbedding.trans (.subtype _)
  have anti (i : Fin 17) : Gᶜ.Adj v (emb i) := (b₀ i).property
  let inc := SimpleGraph.Embedding.comap emb G
  obtain ⟨j,e,h⟩ := complete6_17 _ (tri.comap inc.isContained) (nonneighbors emb anti free)
  let b := e.trans b₀
  have rep (i k : Fin 17) : G.Adj (b i).val (b k).val ↔ edge seven[j] i k = true := h i k
  have apart (i k : Fin 4) : ¬ G.Adj (a i).val (a k).val := by
    intro adj
    exact G.isIndepSet_neighborSet_of_triangleFree tri v (a i).property (a k).property adj.ne adj
  refine ⟨j,a,b,rep,apart,?_⟩
  intro I S card stable
  by_contra! miss
  let ae : Fin 4 ↪ Fin 22 := a.toEmbedding.trans (.subtype _)
  let be : Fin 17 ↪ Fin 22 := b.toEmbedding.trans (.subtype _)
  have dis : Disjoint (I.map ae) (S.map be) := by
    apply Finset.disjoint_left.mpr
    intro z hz hs
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    obtain ⟨k,_,eq⟩ := mem_map.mp hs
    have non : ¬G.Adj v (be k) := (b k).property.2
    exact non (eq ▸ (a i).property)
  apply free (I.map ae ∪ S.map be)
  refine ⟨?_,by rw [card_union_of_disjoint dis,card_map,card_map,card]⟩
  intro x hx y hy xy
  refine ⟨xy,?_⟩
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨k,_,rfl⟩ := mem_map.mp hy
    exact apart i k
  · obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hy
    exact miss i hi k hk
  · obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hx
    exact fun adj => miss i hi k hk adj.symm
  · obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hy
    intro adj
    have eq := stable i hi k hk (fun eq => xy (congrArg be eq))
    exact Bool.noConfusion (eq.symm.trans ((rep i k).mp adj))
#print axioms degree22_lower
#print axioms degree22_four_seed
end RamseyCensus
