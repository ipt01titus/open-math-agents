import Private28

/-! Local version of NextRoot.blocked. Only the displayed three pairs need
the bound of one missing edge, and the graph can be nonregular. -/
open Finset SimpleGraph RamseyNumbers NextRoot RootCount
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace CleanRoot
variable {G : SimpleGraph W} [DecidableRel G.Adj]

def Near (G : SimpleGraph W) [DecidableRel G.Adj] (p q : W) : Prop :=
  (priv G p q).card = 3 →
    ∃ a ∈ priv G p q, ∃ b ∈ priv G q p,
      ∀ i ∈ priv G p q, ∀ j ∈ priv G q p, ¬G.Adj i j → i = a ∧ j = b

variable {L : Finset W} {p q r t : W}
lemma pairInfo (reg : G.degree p = 7)
    (cap : ∀ x y, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 4)
    (ne : p ≠ q) (sz : L.card = 3)
    (lp : L ⊆ G.neighborFinset p) (lq : L ⊆ G.neighborFinset q)
    {t : W} (hp : t ∈ G.neighborFinset p \ L) (hq : t ∈ G.neighborFinset q \ L) :
    (priv G p q).card = 3 ∧ G.neighborFinset p ∩ G.neighborFinset q = insert t L := by
  have s : (insert t L).card = 4 := by rw [card_insert_of_notMem (mem_sdiff.mp hp).2,sz]
  have e : insert t L = G.neighborFinset p ∩ G.neighborFinset q :=
    eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨(mem_sdiff.mp hp).1,
      (mem_sdiff.mp hq).1⟩) (subset_inter lp lq)) ((cap p q ne).trans s.ge)
  have f := card_sdiff_add_card_inter (G.neighborFinset p) (G.neighborFinset q)
  rw [← e,s,card_neighborFinset_eq_degree,reg] at f
  exact ⟨by unfold priv; omega,e.symm⟩

variable (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (dp : G.degree p = 7) (dq : G.degree q = 7) (dr : G.degree r = 7)
    (cap : ∀ x y, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 4)
    (npq : Near G p q) (nrp : Near G r p)
    (sz : L.card = 3)
    (lp : L ⊆ G.neighborFinset p) (lq : L ⊆ G.neighborFinset q)
    (lr : L ⊆ G.neighborFinset r)
    (hp : t ∈ G.neighborFinset p \ L) (hq : t ∈ G.neighborFinset q \ L)
    (hr : t ∉ G.neighborFinset r)
include ht hi dp dq dr cap npq nrp sz lp lq lr hp hq hr

lemma splitApart (pq : p ≠ q) (pr : p ≠ r) :
    Disjoint (priv G p q) (G.neighborFinset r \ L) := by
  apply Finset.disjoint_left.mpr
  intro i ia ir
  have sa := (pairInfo dp cap pq sz lp lq hp hq).1
  have sb := (pairInfo dq cap pq.symm sz lq lp hq hp).1
  have sc := (pairInfo dr cap pr.symm sz lr lp ir (side lq ia)).1
  obtain ⟨a,ha,_,_,full⟩ := npq sa
  obtain ⟨b,hb,_,_,many⟩ := nrp sc
  have fs : 2 ≤ ((priv G p q).erase a).card := by rw [card_erase_of_mem ha,sa]
  obtain ⟨j,hj,ne⟩ := Finset.exists_mem_ne (show 1 < ((priv G p q).erase a).card from fs) i
  have jp := (mem_sdiff.mp (mem_erase.mp hj).2).1
  have jr : j ∉ G.neighborFinset r := by
    intro h
    have eq := (pairInfo dp cap pr sz lp lr (side lq ia) ir).2
    have m : j ∈ G.neighborFinset p ∩ G.neighborFinset r := mem_inter.mpr ⟨jp,h⟩
    rw [eq] at m
    exact (mem_sdiff.mp (side lq (mem_erase.mp hj).2)).2 ((mem_insert.mp m).resolve_left ne)
  let T := (priv G r p).erase b
  have all (z : W) (hz : z ∈ T) (u : W) (hu : u ∈ priv G p r) : G.Adj z u :=
    Classical.byContradiction fun e => (mem_erase.mp hz).1 (many z (mem_erase.mp hz).2 u hu e).1
  have dis : Disjoint T (priv G q p) := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    exact stable ht q (mem_sdiff.mp h).1 (mem_sdiff.mp hq).1
      (all z hz t (mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,hr⟩))
  have avoid (z : W) (hz : z ∈ T) (u : W) (hu : u ∈ priv G q p) : ¬G.Adj z u := by
    have jz := (all z hz j (mem_sdiff.mpr ⟨jp,jr⟩)).symm
    have ju : G.Adj j u := by
      by_contra h
      exact (mem_erase.mp hj).1 (full j (mem_erase.mp hj).2 u hu h).1
    exact stable ht j ((G.mem_neighborFinset ..).mpr jz) ((G.mem_neighborFinset ..).mpr ju)
  have ub := limit ht hi sz lr lq (Subset.trans (erase_subset b _) (side lp)) (side lp) dis avoid
  rw [card_erase_of_mem hb,sc,sb] at ub
  omega

theorem blockedHere (nqp : Near G q p) (nrq : Near G r q) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : False := by
  classical
  have da := splitApart ht hi dp dq dr cap npq nrp sz lp lq lr hp hq hr pq pr
  have db := splitApart ht hi dq dp dr cap nqp nrq sz lq lp lr hq hp hr pq.symm qr
  have sa := (pairInfo dp cap pq sz lp lq hp hq).1
  have sb := (pairInfo dq cap pq.symm sz lq lp hq hp).1
  obtain ⟨a,ha,_,_,full⟩ := npq sa
  let A := (priv G p q).erase a
  let U := G.neighborFinset r \ L
  let T := U.filter (fun i => ∃ j ∈ A, G.Adj i j)
  have du : U.card = 4 := by
    unfold U
    rw [card_sdiff_of_subset lr,card_neighborFinset_eq_degree,dr,sz]
  have dt : Disjoint A (U \ T) := da.mono (erase_subset ..) sdiff_subset
  have bound := limit ht hi sz lp lr (Subset.trans (erase_subset a _) (side lq))
    sdiff_subset dt (by
      intro j hj i h e
      exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,j,hj,e.symm⟩))
  have sub : T ⊆ U := filter_subset ..
  have tiny := limit ht hi sz lq lr (side lp) sub (db.mono_right sub) (by
    intro z hz i h
    obtain ⟨j,hj,ij⟩ := (mem_filter.mp h).2
    have jz : G.Adj j z := by
      by_contra e
      exact (mem_erase.mp hj).1 (full j (mem_erase.mp hj).2 z hz e).1
    exact stable ht j ((G.mem_neighborFinset ..).mpr jz) ((G.mem_neighborFinset ..).mpr ij.symm))
  have ds : A.card = 2 := by unfold A; rw [card_erase_of_mem ha,sa]
  rw [card_sdiff_of_subset sub,du] at bound
  change A.card + _ ≤ 4 at bound
  omega

#print axioms blockedHere
end CleanRoot
