import Private28

/-! The 18-into-16 obstruction only needs two clean roots.
Adapted from NextRoot.wing and NextRoot.no_rectangle. -/
open Finset SimpleGraph RamseyNumbers NextRoot RootCount
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace CleanRoot
variable {G : SimpleGraph W} [DecidableRel G.Adj]

theorem side9 (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (v w : W) (cv : clean G v) (cw : clean G w) (pair : Gᶜ.Adj v w)
    (sx : (priv G v w).card = 3) (sy : (priv G w v).card = 3)
    (all : ∀ a ∈ priv G v w, ∀ b ∈ priv G w v, G.Adj a b) :
    ∃ P : Finset W, P.card = 9 ∧
      ∀ t ∈ P, (∃ a ∈ priv G v w, G.Adj a t) ∧
        t ∉ insert v (insert w (G.neighborFinset v ∪ G.neighborFinset w)) := by
  let X := priv G v w
  let Y := priv G w v
  let L := insert v Y
  let F (a : W) := G.neighborFinset a \ L
  have size : L.card = 4 := by
    have no : v ∉ Y := fun h => pair.2 ((G.mem_neighborFinset ..).mp (mem_sdiff.mp h).1).symm
    rw [show L = insert v Y from rfl,card_insert_of_notMem no]
    exact congrArg (· + 1) sy
  have hit (a : W) (ha : a ∈ X) : G.Adj v a :=
    (G.mem_neighborFinset ..).mp (mem_sdiff.mp ha).1
  have sub (a : W) (ha : a ∈ X) : L ⊆ G.neighborFinset a := by
    intro b hb
    apply (G.mem_neighborFinset ..).mpr
    rcases mem_insert.mp hb with rfl | h
    · exact (hit a ha).symm
    exact all a ha b h
  have sz (a : W) (ha : a ∈ X) : (F a).card = 3 := by
    unfold F
    rw [card_sdiff_of_subset (sub a ha),size,card_neighborFinset_eq_degree,cv.2 a (mem_sdiff.mp ha).1]
  have dis : Set.PairwiseDisjoint (↑X : Set W) F := by
    intro a ha b hb ne
    have ub := bound ht hi a b ne
    unfold c N at ub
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

theorem noFull (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (v w : W) (cv : clean G v) (cw : clean G w) (pair : Gᶜ.Adj v w)
    (sx : (priv G v w).card = 3) (sy : (priv G w v).card = 3)
    (all : ∀ a ∈ priv G v w, ∀ b ∈ priv G w v, G.Adj a b) : False := by
  obtain ⟨P,p,hp⟩ := side9 ht hi v w cv cw pair sx sy all
  obtain ⟨Q,q,hq⟩ := side9 ht hi w v cw cv pair.symm sy sx (fun b hb a ha => (all a ha b hb).symm)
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
  have order : Fintype.card W = 28 := Fintype.card_fin 28
  have sz := card_le_card sub
  rw [card_union_of_disjoint dis,p,q,card_sdiff_of_subset (subset_univ _),
      card_univ,order] at sz
  have nw : w ∉ G.neighborFinset v ∪ G.neighborFinset w := by simp [pair.2]
  have nv : v ∉ insert w (G.neighborFinset v ∪ G.neighborFinset w) := by
    simp [pair.ne,pair.symm.2]
  have e := card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
  have f := card_sdiff_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
  rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,cv.1,cw.1] at e
  rw [card_neighborFinset_eq_degree,cv.1] at f
  unfold priv at sx
  unfold Z at sz
  rw [card_insert_of_notMem nv,card_insert_of_notMem nw] at sz
  omega


#print axioms noFull
end CleanRoot
