import Sparse

/-! The two sets of three private neighbours cannot span a complete bipartite graph. -/
namespace Sixteen
open SimpleGraph Finset
open TwoContacts.Kernel

variable {G : SimpleGraph (Fin 28)} [DecidableRel G.Adj]
abbrev priv (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj] (v w : Fin 28) :=
  G.neighborFinset v \ G.neighborFinset w

theorem wing (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (reg : ∀ a, G.degree a = 7)
    (v w : Fin 28) (pair : Gᶜ.Adj v w)
    (sx : (priv G v w).card = 3) (sy : (priv G w v).card = 3)
    (all : ∀ a ∈ priv G v w, ∀ b ∈ priv G w v, G.Adj a b) :
    ∃ P : Finset (Fin 28), P.card = 9 ∧
      ∀ t ∈ P, (∃ a ∈ priv G v w, G.Adj a t) ∧
        t ∉ insert v (insert w (G.neighborFinset v ∪ G.neighborFinset w)) := by
  let X := priv G v w
  let Y := priv G w v
  let L := insert v Y
  let F (a : Fin 28) := G.neighborFinset a \ L
  have size : L.card = 4 := by
    have no : v ∉ Y := fun h => pair.2 ((G.mem_neighborFinset ..).mp (mem_sdiff.mp h).1).symm
    rw [show L = insert v Y from rfl,card_insert_of_notMem no]
    exact congrArg (· + 1) sy
  have hit (a : Fin 28) (ha : a ∈ X) : G.Adj v a :=
    (G.mem_neighborFinset ..).mp (mem_sdiff.mp ha).1
  have sub (a : Fin 28) (ha : a ∈ X) : L ⊆ G.neighborFinset a := by
    intro b hb
    apply (G.mem_neighborFinset ..).mpr
    rcases mem_insert.mp hb with rfl | h
    · exact (hit a ha).symm
    exact all a ha b h
  have sz (a : Fin 28) (ha : a ∈ X) : (F a).card = 3 := by
    unfold F
    rw [card_sdiff_of_subset (sub a ha),size,card_neighborFinset_eq_degree,reg]
  have dis : Set.PairwiseDisjoint (↑X : Set (Fin 28)) F := by
    intro a ha b hb ne
    have anti : Gᶜ.Adj a b :=
      ⟨ne,G.isIndepSet_neighborSet_of_triangleFree ht v (hit a ha) (hit b hb) ne⟩
    have ub := codegree_bound ht hi a b anti
    rw [reg,reg] at ub
    have eq : L = G.neighborFinset a ∩ G.neighborFinset b :=
      eq_of_subset_of_card_le (subset_inter (sub a ha) (sub b hb)) (by omega)
    apply Finset.disjoint_left.mpr
    intro z za zb
    apply (mem_sdiff.mp za).2
    rw [eq]
    exact mem_inter.mpr ⟨(mem_sdiff.mp za).1,(mem_sdiff.mp zb).1⟩
  refine ⟨X.biUnion F,?_,?_⟩
  · rw [card_biUnion dis,sum_congr rfl sz,sum_const,show X.card = 3 from sx]
    decide
  intro t ht'
  obtain ⟨a,ha,at'⟩ := mem_biUnion.mp ht'
  obtain ⟨adj,out⟩ := mem_sdiff.mp at'
  have e := (G.mem_neighborFinset ..).mp adj
  refine ⟨⟨a,ha,e⟩,?_⟩
  have nv : t ∉ G.neighborFinset v := fun h =>
    G.isIndepSet_neighborSet_of_triangleFree ht v (hit a ha) ((G.mem_neighborFinset ..).mp h) e.ne e
  intro h
  rcases mem_insert.mp h with rfl|h
  · exact out (mem_insert_self ..)
  rcases mem_insert.mp h with rfl|h
  · exact (mem_sdiff.mp ha).2 ((G.mem_neighborFinset ..).mpr e.symm)
  exact out (mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_union.mp h).resolve_left nv,nv⟩))

theorem no_rectangle (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (reg : ∀ a, G.degree a = 7)
    (v w : Fin 28) (pair : Gᶜ.Adj v w)
    (sx : (priv G v w).card = 3) (sy : (priv G w v).card = 3)
    (all : ∀ a ∈ priv G v w, ∀ b ∈ priv G w v, G.Adj a b) : False := by
  obtain ⟨P,p,hp⟩ := wing ht hi reg v w pair sx sy all
  obtain ⟨Q,q,hq⟩ := wing ht hi reg w v pair.symm sy sx (fun b hb a ha => (all a ha b hb).symm)
  have dis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro t ht₁ ht₂
    obtain ⟨a,ha,ea⟩ := (hp t ht₁).1
    obtain ⟨b,hb,eb⟩ := (hq t ht₂).1
    have ab := all a ha b hb
    exact G.isIndepSet_neighborSet_of_triangleFree ht t ea.symm eb.symm ab.ne ab
  let Z := insert v (insert w (G.neighborFinset v ∪ G.neighborFinset w))
  have sub : P ∪ Q ⊆ univ \ Z := by
    intro z hz
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hz with l|r
    · exact (hp z l).2
    · simpa only [Z,union_comm (G.neighborFinset w),insert_comm w v] using (hq z r).2
  have sz := card_le_card sub
  rw [card_union_of_disjoint dis,p,q,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin] at sz
  have nw : w ∉ G.neighborFinset v ∪ G.neighborFinset w := by simp [pair.2]
  have nv : v ∉ insert w (G.neighborFinset v ∪ G.neighborFinset w) := by
    simp [pair.ne,pair.symm.2]
  have e := card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
  have f := card_sdiff_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
  rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,reg,reg] at e
  rw [card_neighborFinset_eq_degree,reg] at f
  unfold priv at sx
  unfold Z at sz
  rw [card_insert_of_notMem nv,card_insert_of_notMem nw] at sz
  omega

#print axioms no_rectangle
end Sixteen
