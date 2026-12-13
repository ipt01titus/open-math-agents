import Bands

/-! If two degree-six vertices have a common degree-six neighbour,
three disjoint pairs would supply three more common neighbours. -/
namespace Sixteen
open Finset SimpleGraph
variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {D : SimpleGraph W} [DecidableRel D.Adj] {C : W → Finset I}

lemma separate (h : Bands D)
    (two : ∀ x ∈ Low D, (friends D (Low D) x).card = 2)
    {v u : W} (hv : v ∈ Low D) (hu : u ∈ High D) : ¬ D.Adj v u := by
  intro e
  have p : u ∈ Wide D v := mem_sdiff.mpr ⟨(D.mem_neighborFinset ..).mpr e,fun l =>
    absurd ((mem_filter.mp l).2.symm.trans (mem_filter.mp hu).2) (by decide : (4:ℕ) ≠ 6)⟩
  have m := (wide h v hv (two v hv)).2 p
  exact absurd ((mem_filter.mp m).2.symm.trans (mem_filter.mp hu).2) (by decide : (5:ℕ) ≠ 6)

lemma reach (h : Bands D)
    (two : ∀ x ∈ Low D, (friends D (Low D) x).card = 2)
    {v u : W} (hv : v ∈ Low D) (hu : u ∈ High D) :
    ∃ z ∈ Wide D v, D.Adj u z := by
  have du : D.degree u = 6 := (mem_filter.mp hu).2
  have cl : Dᶜ.IsClique (D.neighborFinset u) := by
    rw [coe_neighborFinset,isClique_compl]
    exact D.isIndepSet_neighborSet_of_triangleFree h.tri u
  by_contra! miss
  have nx : v ∉ D.neighborFinset u := fun b =>
    separate h two hv hu ((D.mem_neighborFinset ..).mp b).symm
  apply h.free (insert v (D.neighborFinset u))
  refine ⟨?_,by rw [card_insert_of_notMem nx,card_neighborFinset_eq_degree,du]⟩
  rw [coe_insert]
  apply cl.insert
  intro z hz ne
  have uz := (D.mem_neighborFinset ..).mp hz
  refine ⟨ne,fun vz => ?_⟩
  exact miss z (mem_sdiff.mpr ⟨(D.mem_neighborFinset ..).mpr vz,
    fun l => separate h two l hu uz.symm⟩) uz

lemma matching (h : Bands D) (s : System D (Low D) C) (pos : (Low D).Nonempty)
    (u : W) (hu : u ∈ High D) : (friends D (High D) u).card ≤ 1 := by
  have two := (ring h s pos).2
  by_contra! many
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp many
  obtain ⟨ua,aa⟩ := step ha
  obtain ⟨ub,bb⟩ := step hb
  let K := D.neighborFinset a ∩ D.neighborFinset b
  have hit (x : W) (hx : x ∈ Low D) : ∃ v ∈ Wide D x, v ∈ K := by
    obtain ⟨i,hi,ui⟩ := reach h two hx hu
    obtain ⟨j,hj,aj⟩ := reach h two hx aa
    obtain ⟨k,hk,bk⟩ := reach h two hx bb
    have ij : i ≠ j := by
      intro e
      have uj : D.Adj u j := e ▸ ui
      exact D.isIndepSet_neighborSet_of_triangleFree h.tri u ua uj aj.ne aj
    have ik : i ≠ k := by
      intro e
      have uk : D.Adj u k := e ▸ ui
      exact D.isIndepSet_neighborSet_of_triangleFree h.tri u ub uk bk.ne bk
    have jk : j = k := by
      have eq := card_erase_of_mem hi
      rw [(wide h x hx (two x hx)).1] at eq
      exact card_le_one.mp (by omega : ((Wide D x).erase i).card ≤ 1)
        j (mem_erase.mpr ⟨ij.symm,hj⟩) k (mem_erase.mpr ⟨ik.symm,hk⟩)
    exact ⟨j,hj,mem_inter.mpr ⟨(D.mem_neighborFinset ..).mpr aj,
      (D.mem_neighborFinset ..).mpr (jk.symm ▸ bk)⟩⟩
  obtain ⟨x,hx⟩ := pos
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp
    (show 1 < (friends D (Low D) x).card by rw [two x hx]; decide)
  obtain ⟨xy,yl⟩ := step hy
  obtain ⟨xz,zl⟩ := step hz
  obtain ⟨i,hi,im⟩ := hit x hx
  obtain ⟨j,hj,jm⟩ := hit y yl
  obtain ⟨k,hk,km⟩ := hit z zl
  have link {w t : W} (e : t ∈ Wide D w) : D.Adj w t :=
    (D.mem_neighborFinset ..).mp (mem_sdiff.mp e).1
  have diff {w t : W} (hw : w ∈ Low D) (e : t ∈ Wide D w) : t ≠ u := by
    intro eq
    exact separate h two hw hu (eq ▸ link e)
  have ij : i ≠ j := by
    intro e
    have xj : D.Adj x j := e ▸ link hi
    exact D.isIndepSet_neighborSet_of_triangleFree h.tri x xy xj (link hj).ne (link hj)
  have ik : i ≠ k := by
    intro e
    have xk : D.Adj x k := e ▸ link hi
    exact D.isIndepSet_neighborSet_of_triangleFree h.tri x xz xk (link hk).ne (link hk)
  have jk : j ≠ k := by
    intro e
    have yk : D.Adj y k := e ▸ link hj
    have eq := s.short y yl z zl yz x hx xy.symm xz.symm k yk (link hk)
    exact (mem_sdiff.mp hk).2 (eq ▸ hx)
  have um : u ∈ K := mem_inter.mpr ⟨(D.mem_neighborFinset ..).mpr ua.symm,
    (D.mem_neighborFinset ..).mpr ub.symm⟩
  have sub : ({i,j,k,u} : Finset W) ⊆ K := by simp [insert_subset_iff,im,jm,km,um]
  have low := (card_le_card sub).trans (h.common a b ne)
  simp [ij,ik,jk,diff hx hi,diff yl hj,diff zl hk] at low

#print axioms matching
end Sixteen
