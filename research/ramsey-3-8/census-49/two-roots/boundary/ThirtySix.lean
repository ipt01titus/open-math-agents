import Rectangle

/-! In a regular counterexample each degree-three pivot has weight at least 13. -/
namespace Sixteen
open Finset SimpleGraph

theorem regular_weight (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (reg : ∀ a, G.degree a = 7) (v : Fin 28) :
    let B := Gᶜ.neighborFinset v
    let D := G.induce (B : Set (Fin 28))
    ∀ y, D.degree y = 3 → 13 ≤ ∑ z ∈ D.neighborFinset y, D.degree z := by
  intro B D y dy
  let f : B ↪ Fin 28 := Function.Embedding.subtype _
  have pair (a : B) : Gᶜ.Adj v a.val := (Gᶜ.mem_neighborFinset ..).mp a.property
  have image (a : B) : priv G a.val v = (D.neighborFinset a).map f := by
    ext z
    constructor
    · intro hz
      obtain ⟨adj,miss⟩ := mem_sdiff.mp hz
      have az := (G.mem_neighborFinset ..).mp adj
      have bz : z ∈ B := (Gᶜ.mem_neighborFinset ..).mpr
        ⟨fun eq => (pair a).2 (eq.symm ▸ az.symm),fun e => miss ((G.mem_neighborFinset ..).mpr e)⟩
      exact mem_map.mpr ⟨⟨z,bz⟩,(D.mem_neighborFinset ..).mpr az,rfl⟩
    · intro hz
      obtain ⟨i,m,rfl⟩ := mem_map.mp hz
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ((D.mem_neighborFinset ..).mp m),
        fun e => (pair i).2 ((G.mem_neighborFinset ..).mp e)⟩
  have deg (a : B) : (priv G a.val v).card = D.degree a := by
    rw [image,card_map,card_neighborFinset_eq_degree]
  let X := priv G v y.val
  let S (a : B) := G.neighborFinset a.val ∩ G.neighborFinset v
  have sum (a : B) : D.degree a + (S a).card = 7 := by
    rw [← deg]
    exact (card_sdiff_add_card_inter (G.neighborFinset a.val) (G.neighborFinset v)).trans (reg a.val)
  have sx : X.card = 3 := by
    have eq := card_sdiff_add_card_inter (G.neighborFinset v) (G.neighborFinset y.val)
    rw [inter_comm,card_neighborFinset_eq_degree,reg] at eq
    have sy := sum y
    unfold S at sy
    unfold X priv
    omega
  have sub (z : B) (hz : z ∈ D.neighborFinset y) : S z ⊆ X := by
    intro i hi'
    obtain ⟨zi,vi⟩ := mem_inter.mp hi'
    have yz : G.Adj y.val z.val := (D.mem_neighborFinset ..).mp hz
    refine mem_sdiff.mpr ⟨vi,fun yi => ?_⟩
    exact G.isIndepSet_neighborSet_of_triangleFree ht i ((G.mem_neighborFinset ..).mp yi).symm
      ((G.mem_neighborFinset ..).mp zi).symm yz.ne yz
  have low (z : B) (hz : z ∈ D.neighborFinset y) : 4 ≤ D.degree z := by
    have := card_le_card (sub z hz)
    have := sum z
    omega
  by_contra! small
  apply no_rectangle ht hi reg v y.val (pair y) sx ((deg y).trans dy)
  intro a ha b hb
  rw [image y] at hb
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hb
  have eq : S z = X := by
    apply eq_of_subset_of_card_le (sub z hz)
    have sz := sum z
    by_contra! bad
    have t := sum_lt_sum low ⟨z,hz,by omega⟩
    rw [sum_const,card_neighborFinset_eq_degree,dy] at t
    norm_num at t
    exact (not_le_of_gt small) t
  have m : a ∈ S z := by rw [eq]; exact ha
  exact ((G.mem_neighborFinset ..).mp (mem_inter.mp m).1).symm

#print axioms regular_weight
end Sixteen
