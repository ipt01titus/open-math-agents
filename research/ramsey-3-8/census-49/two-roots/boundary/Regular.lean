import Six
import Min

/-! Transfer the pair bound in a regular counterexample to the subgraph of
degree-four vertices. This argument can choose a new first root. -/
namespace Sixteen
open SimpleGraph Finset RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

def Low {W : Type} [Fintype W] (D : SimpleGraph W) [DecidableRel D.Adj] :=
  univ.filter (fun a => D.degree a = 4)

theorem six_regular (three : Middle) (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (reg : ∀ v, G.degree v = 7) (v : Fin 28) :
    let B := Gᶜ.neighborFinset v
    let D := G.induce (B : Set (Fin 28))
    (Low D).Nonempty → (∀ a ∈ Low D, 2 ≤ (D.neighborFinset a ∩ Low D).card) →
    6 ≤ (Low D).card := by
  intro B D pos many
  let N := G.neighborFinset v
  let C (a : B) := (univ : Finset N).filter fun i => G.Adj a.val i.val
  let n : N ↪ Fin 28 := Function.Embedding.subtype _
  let f : B ↪ Fin 28 := Function.Embedding.subtype _
  have num : Fintype.card N = 7 := (Fintype.card_coe N).trans (reg v)
  have apart (a : B) : ¬ G.Adj v a.val := ((Gᶜ.mem_neighborFinset ..).mp a.property).2
  have side (a : B) : a.val ∉ N := fun h => apart a ((G.mem_neighborFinset ..).mp h)
  have tri : D.CliqueFree 3 := (neighborhood_data G v ht hi).1
  have col (a : B) (ha : a ∈ Low D) : (C a).card = 3 := by
    have eq : G.neighborFinset a.val = (C a).map n ∪ (D.neighborFinset a).map f := by
      ext x
      constructor
      · intro h
        have ax := (G.mem_neighborFinset ..).mp h
        by_cases vx : x ∈ N
        · exact mem_union_left _ (mem_map.mpr ⟨⟨x,vx⟩,mem_filter.mpr ⟨mem_univ _,ax⟩,rfl⟩)
        · have vx' : x ∈ B := (Gᶜ.mem_neighborFinset ..).mpr
            ⟨fun eq => apart a (eq.symm ▸ ax.symm),fun b => vx ((G.mem_neighborFinset ..).mpr b)⟩
          exact mem_union_right _ (mem_map.mpr
            ⟨⟨x,vx'⟩,(D.mem_neighborFinset ..).mpr ax,rfl⟩)
      · intro h
        rcases mem_union.mp h with l|r
        · obtain ⟨i,p,rfl⟩ := mem_map.mp l
          exact (G.mem_neighborFinset ..).mpr (mem_filter.mp p).2
        · obtain ⟨i,p,rfl⟩ := mem_map.mp r
          exact (G.mem_neighborFinset ..).mpr ((D.mem_neighborFinset ..).mp p)
    have sep : Disjoint ((C a).map n) ((D.neighborFinset a).map f) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨i,_,rfl⟩ := mem_map.mp hz
      obtain ⟨b,_,e⟩ := mem_map.mp hz'
      exact side b (show f b ∈ N from e.symm ▸ i.property)
    have h := congrArg Finset.card eq
    have deg : D.degree a = 4 := (mem_filter.mp ha).2
    rw [card_neighborFinset_eq_degree,reg,card_union_of_disjoint sep,card_map,card_map,
      card_neighborFinset_eq_degree,deg] at h
    omega
  have dis (a b : B) (ab : D.Adj a b) : Disjoint (C a) (C b) := by
    apply Finset.disjoint_left.mpr
    intro i ha hb
    have eq : G.Adj a.val b.val := ab
    exact G.isIndepSet_neighborSet_of_triangleFree ht i.val
      (mem_filter.mp ha).2.symm (mem_filter.mp hb).2.symm eq.ne eq
  have short : Short D (Low D) := by
    intro a ha b hb ne c hc ac bc d ad bd
    by_contra diff
    have top := card_le_univ ((C a ∪ C b) ∪ C c)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis a c ac,dis b c bc⟩),
        num,col c hc] at top
    have eq := card_union_add_card_inter (C a) (C b)
    rw [col a ha,col b hb] at eq
    let U := (C a ∩ C b).map n
    have extra (z : B) : z.val ∉ U := by
      intro m
      obtain ⟨i,_,e⟩ := mem_map.mp m
      exact side z (e ▸ (show n i ∈ N from i.property))
    have nd : c.val ≠ d.val := fun h => diff (Subtype.ext h)
    have sub : insert c.val (insert d.val U) ⊆ G.neighborFinset a.val ∩ G.neighborFinset b.val := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ac,(G.mem_neighborFinset ..).mpr bc⟩
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ad,(G.mem_neighborFinset ..).mpr bd⟩
      obtain ⟨i,h,rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr (mem_filter.mp (mem_inter.mp h).1).2,
        (G.mem_neighborFinset ..).mpr (mem_filter.mp (mem_inter.mp h).2).2⟩
    have bound := (card_le_card sub).trans
      (common_three three G ht hi reg a.val b.val (fun h => ne (Subtype.ext h)))
    have nc : c.val ∉ insert d.val U := by simp [nd,extra]
    rw [card_insert_of_notMem nc,card_insert_of_notMem (extra d),show U = (C a ∩ C b).map n from rfl,
      card_map] at bound
    omega
  exact girth D (Low D) tri C num col dis short many pos

#print axioms six_regular
end Sixteen
