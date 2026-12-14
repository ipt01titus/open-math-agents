import Overlap

/-! Rerooting forces at least two missing edges at some private pair. -/
namespace NextRoot
open SimpleGraph Finset
variable {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]

theorem switch_root (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (reg : ∀ a, G.degree a = 7)
    (cap : ∀ x y, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 4)
    (cl : Close G) (v w : W) (pair : Gᶜ.Adj v w) (sx : (priv G v w).card = 3) :
    False := by
  obtain ⟨r,hr,t,ht',miss,only⟩ := cl v w pair.ne sx
  have sy : (priv G w v).card = 3 := by
    have a := card_sdiff_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
    have b := card_sdiff_add_card_inter (G.neighborFinset w) (G.neighborFinset v)
    rw [card_neighborFinset_eq_degree,reg] at a
    rw [card_neighborFinset_eq_degree,reg,inter_comm] at b
    unfold priv at sx ⊢
    omega
  let L := insert v ((priv G w v).erase t)
  have vn : v ∉ priv G w v := fun h => pair.symm.2
    ((G.mem_neighborFinset ..).mp (mem_sdiff.mp h).1)
  have sz : L.card = 3 := by
    unfold L
    rw [card_insert_of_notMem (fun h => vn (mem_erase.mp h).2),card_erase_of_mem ht',sy]
  have lt' : t ∉ L := by
    intro h
    rcases mem_insert.mp h with h|h
    · exact vn (h ▸ ht')
    exact (mem_erase.mp h).1 rfl
  have all (x : W) (hx : x ∈ priv G v w) : L ⊆ G.neighborFinset x := by
    intro i h
    apply (G.mem_neighborFinset ..).mpr
    rcases mem_insert.mp h with rfl|m
    · exact ((G.mem_neighborFinset ..).mp (mem_sdiff.mp hx).1).symm
    by_contra e
    exact (mem_erase.mp m).1 (only x hx i (mem_erase.mp m).2 e).2
  have full (x : W) (hx : x ∈ (priv G v w).erase r) : t ∈ G.neighborFinset x \ L := by
    refine mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ?_,lt'⟩
    by_contra e
    exact (mem_erase.mp hx).1 (only x (mem_erase.mp hx).2 t ht' e).1
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp (show 1 < ((priv G v w).erase r).card by
    rw [card_erase_of_mem hr,sx]; decide)
  exact blocked ht hi reg cap cl sz (all p (mem_erase.mp hp).2) (all q (mem_erase.mp hq).2)
    (all r hr) (full p hp) (full q hq) (fun h => miss ((G.mem_neighborFinset ..).mp h))
    pq (mem_erase.mp hp).1 (mem_erase.mp hq).1

#print axioms switch_root
end NextRoot
