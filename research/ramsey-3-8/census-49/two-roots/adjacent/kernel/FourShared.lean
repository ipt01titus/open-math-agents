import Adjacent

/-! A regular graph cannot realize a complete bipartite graph between
the two private triples. Adapted from the earlier 49-edge argument and
the two private neighbourhood lemmas by @ipt01titus. -/
open Finset SimpleGraph RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace NextRoot

def Forty : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
    Fintype.card W = 17 → K.CliqueFree 3 → Kᶜ.CliqueFree 6 → 40 ≤ K.edgeFinset.card

theorem no_two_at_49 (forty : Forty) {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V)
    (n : Fintype.card V = 20) (num : Fintype.card I = 7) (tri : D.CliqueFree 3)
    (dy : D.degree y = 2)
    (seed : let B := Dᶜ.neighborFinset y
            let K := D.induce (B : Set V)
            B.card = 17 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6)
    (ind : ∀ i, Dᶜ.IsClique (M i))
    (sizes : D.edgeFinset.card = 49 → ∀ i, (M i).card = 6)
    (cap : ∀ x, (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) :
    D.edgeFinset.card ≠ 49 := by
  intro hi
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set V)
  have lower := forty _ K ((Fintype.card_coe B).trans seed.1) seed.2.1 seed.2.2
  have tight := tight_columns D M n num hi (sizes hi) ind cap
  have h (z : V) (hz : z ∈ D.neighborFinset y) : 5 ≤ D.degree z := by
    have := tight y z ((D.mem_neighborFinset ..).mp hz)
    omega
  have big := sum_le_sum h
  rw [sum_const,D.card_neighborFinset_eq_degree,dy] at big
  have cost : K.edgeFinset.card + ∑ z ∈ D.neighborFinset y, D.degree z = D.edgeFinset.card :=
    removed_eq D tri y
  norm_num at big
  omega

lemma degree_at_least_three (forty : Forty) {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V)
    (n : Fintype.card V = 20) (num : Fintype.card I = 7) (tri : D.CliqueFree 3)
    (free : Dᶜ.CliqueFree 7) (edges : D.edgeFinset.card = 49)
    (ind : ∀ i, Dᶜ.IsClique (M i)) (sizes : ∀ i, (M i).card = 6)
    (cap : ∀ x, (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) :
    3 ≤ D.degree y := by
  by_contra! h
  have sm := nonneighbors_lt eighteen_works D tri free y
  rw [degree_compl,n] at sm
  have dy : D.degree y = 2 := by omega
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set V)
  have card : B.card = 17 := by
    change Dᶜ.degree y = _
    rw [degree_compl,n,dy]
  let f : B ↪ V := Function.Embedding.subtype _
  let incl : K ↪g D := SimpleGraph.Embedding.comap f D
  have kt : K.CliqueFree 3 := tri.comap incl.isContained
  have kf : Kᶜ.CliqueFree 6 := by
    intro S h
    have lifted : Dᶜ.IsNClique 6 (S.map f) := by
      refine ⟨?_,(card_map _).trans h.2⟩
      intro a ha b hb ne
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact ⟨ne,(h.1 hi hj (fun e => ne (congrArg f e))).2⟩
    apply free _ (lifted.insert (a:=y) ?_)
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact (Dᶜ.mem_neighborFinset ..).mp i.property
  exact no_two_at_49 forty D y M n num tri dy ⟨card,kt,kf⟩ ind (fun _ => sizes) cap edges

theorem row_any {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] (ht : G.CliqueFree 3) (v : W) :
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    let A (i : N) := (univ : Finset B).filter (fun x => G.Adj i.val x.val)
    ∀ i : N, (A i).card+1=G.degree i.val := by
  intro N B A i
  let f : B ↪ W := ⟨Subtype.val,Subtype.val_injective⟩
  have root := (G.mem_neighborFinset ..).mp i.property
  have eq : (A i).map f=(G.neighborFinset i.val).erase v := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      exact mem_erase.mpr ⟨((Gᶜ.mem_neighborFinset ..).mp x.property).ne.symm,
        (G.mem_neighborFinset ..).mpr (mem_filter.mp hx).2⟩
    · intro h
      obtain ⟨ne,ha⟩ := mem_erase.mp h
      have adj := (G.mem_neighborFinset ..).mp ha
      have notAdj : ¬G.Adj v y := fun hit =>
        G.isIndepSet_neighborSet_of_triangleFree ht v root hit adj.ne adj
      exact mem_map.mpr ⟨⟨y,(Gᶜ.mem_neighborFinset ..).mpr ⟨ne.symm,notAdj⟩⟩,
        mem_filter.mpr ⟨mem_univ _,adj⟩,rfl⟩
  rw [←card_map (f:=f) (s:=A i),eq,card_erase_add_one ((G.mem_neighborFinset ..).mpr root.symm)]
  rfl

theorem common_at_most_four (forty : Forty) {W : Type} [Fintype W] [DecidableEq W]
    (order : Fintype.card W = 28) (G : SimpleGraph W) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (reg : ∀ z, G.degree z = 7)
    (v w : W) (different : v ≠ w) :
    (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 4 := by
  by_cases adj : G.Adj v w
  · have dis : Disjoint (G.neighborFinset v) (G.neighborFinset w) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      have h := (G.mem_neighborFinset ..).mp hx'
      exact G.isIndepSet_neighborSet_of_triangleFree ht v adj
        ((G.mem_neighborFinset ..).mp hx) h.ne h
    rw [Finset.disjoint_iff_inter_eq_empty.mp dis,card_empty]
    decide
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set W)
  let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
  let y : B := ⟨w,(Gᶜ.mem_neighborFinset ..).mpr ⟨different,adj⟩⟩
  have nN : Fintype.card N = 7 := (Fintype.card_coe N).trans (reg v)
  have nB : Fintype.card B = 20 := by
    rw [Fintype.card_coe]
    change Gᶜ.degree v = 20
    rw [G.degree_compl, order,reg]
  have edges : D.edgeFinset.card = 49 := by
    have total := G.sum_degrees_eq_twice_card_edges
    have bal : D.edgeFinset.card + ∑ x ∈ G.neighborFinset v, G.degree x =
        G.edgeFinset.card := removed_eq G ht v
    simp [reg,order] at total bal
    omega
  obtain ⟨tri,free,rows,lim⟩ := neighborhood_data G v ht hi
  have column (x : B) : (univ.filter fun i => x ∈ A i).card + D.degree x ≤ 7 := by
    let J := (univ : Finset N).filter fun i => x ∈ A i
    have nc : Dᶜ.IsClique (D.neighborFinset x) := by
      intro a ha b hb ne
      exact ⟨ne,D.isIndepSet_neighborSet_of_triangleFree tri x
        ((D.mem_neighborFinset ..).mp ha) ((D.mem_neighborFinset ..).mp hb) ne⟩
    have h := lim J (D.neighborFinset x) nc (by
      intro i h
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      have b := (D.mem_neighborFinset ..).mp hz'
      exact (rows i (mem_filter.mp h).2 hz b.ne).2 b)
    exact h
  have sixA (i : N) : (A i).card = 6 := by
    have t : (A i).card + 1 = G.degree i.val := row_any G ht v i
    rw [reg] at t
    omega
  have low := degree_at_least_three forty D y A nB nN tri free edges rows sixA column
  let inc : N ↪ W := Function.Embedding.subtype _
  let C := (univ : Finset N).filter fun i => y ∈ A i
  have sub : G.neighborFinset v ∩ G.neighborFinset w ⊆ C.map inc := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    refine mem_map.mpr ⟨⟨x,a⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    exact mem_filter.mpr ⟨mem_univ _,((G.mem_neighborFinset ..).mp b).symm⟩
  have bound := card_le_card sub
  rw [card_map] at bound
  have cap : C.card + D.degree y ≤ 7 := column y
  omega

variable {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
abbrev priv (G : SimpleGraph W) [DecidableRel G.Adj] (v w : W) :=
  G.neighborFinset v \ G.neighborFinset w

theorem wing (forty : Forty) (order : Fintype.card W = 28) (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (reg : ∀ a, G.degree a = 7)
    (v w : W) (pair : Gᶜ.Adj v w)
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
    rw [card_sdiff_of_subset (sub a ha),size,card_neighborFinset_eq_degree,reg]
  have dis : Set.PairwiseDisjoint (↑X : Set W) F := by
    intro a ha b hb ne
    have ub := common_at_most_four forty order G ht hi reg a b ne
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

theorem no_rectangle (forty : Forty) (order : Fintype.card W = 28) (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (reg : ∀ a, G.degree a = 7)
    (v w : W) (pair : Gᶜ.Adj v w)
    (sx : (priv G v w).card = 3) (sy : (priv G w v).card = 3)
    (all : ∀ a ∈ priv G v w, ∀ b ∈ priv G w v, G.Adj a b) : False := by
  obtain ⟨P,p,hp⟩ := wing forty order ht hi reg v w pair sx sy all
  obtain ⟨Q,q,hq⟩ := wing forty order ht hi reg w v pair.symm sy sx (fun b hb a ha => (all a ha b hb).symm)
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
      card_univ,order] at sz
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
end NextRoot
