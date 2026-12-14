import Separated

/-! The only possible 36-edge boundary cores have 47 or 48 edges.
The degree-three vertices have pairwise disjoint open neighbourhoods.
When m = 47 each belongs to a pair and has two other neighbours of degree four. -/
open Finset SimpleGraph RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace NextRoot

theorem boundary {W : Type} [Fintype W] [DecidableEq W]
    (D : SimpleGraph W) [DecidableRel D.Adj]
    (n : Fintype.card W = 20) (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (m : D.edgeFinset.card ≤ 48)
    (mn : ∀ x, 3 ≤ D.degree x)
    (cost : ∀ x, D.degree x = 3 →
      (∑ z ∈ D.neighborFinset x, D.degree z) + 36 ≤ D.edgeFinset.card)
    (y : W) (dy : D.degree y = 3) :
    (D.edgeFinset.card = 47 ∨ D.edgeFinset.card = 48) ∧
    (univ.filter (fun u => D.degree u = 3)).card ≤ 6 ∧
    (∀ a b, D.degree a = 3 → D.degree b = 3 → a ≠ b →
      Disjoint (D.neighborFinset a) (D.neighborFinset b)) ∧
    (D.edgeFinset.card = 47 → ∀ a, D.degree a = 3 →
      ∃ b, D.Adj a b ∧ D.degree b = 3 ∧
        (∀ c, D.Adj a c → c ≠ b → D.degree c = 4)) := by
  let L := univ.filter (fun u => D.degree u = 3)
  have dis (a b : W) (da : D.degree a = 3) (db : D.degree b = 3) (ne : a ≠ b) :
      Disjoint (D.neighborFinset a) (D.neighborFinset b) :=
    Finset.disjoint_left.mpr fun {z} h k => no_sharing D n tri free m mn cost a b da db ne z
      ((D.mem_neighborFinset ..).mp h) ((D.mem_neighborFinset ..).mp k)
  have pair : Set.PairwiseDisjoint (↑L : Set W) (fun z => D.neighborFinset z) := by
    intro a ha b hb ne
    exact dis a b (mem_filter.mp ha).2 (mem_filter.mp hb).2 ne
  have count := card_le_univ (L.biUnion (fun z => D.neighborFinset z))
  rw [card_biUnion pair,sum_congr rfl (fun i h =>
    (D.card_neighborFinset_eq_degree i).trans (show D.degree i = 3 from (mem_filter.mp h).2)),
    sum_const,n] at count
  norm_num at count
  have cheap (small : D.edgeFinset.card ≤ 47) (a : W) (da : D.degree a = 3) :
      47 ≤ D.edgeFinset.card ∧ ∃ b, D.Adj a b ∧ D.degree b = 3 ∧
        (∀ c, D.Adj a c → c ≠ b → D.degree c = 4) := by
    have upper := cost a da
    have ex : ∃ b ∈ D.neighborFinset a, D.degree b = 3 := by
      by_contra! none
      have h := sum_le_sum (s:=D.neighborFinset a) (fun i hi =>
        show 4 ≤ D.degree i by have := none i hi; have := mn i; omega)
      rw [sum_const,card_neighborFinset_eq_degree,da] at h
      norm_num at h
      omega
    obtain ⟨b,hb,db⟩ := ex
    let T := (D.neighborFinset a).erase b
    have sz : T.card = 2 := by unfold T; rw [card_erase_of_mem hb,card_neighborFinset_eq_degree,da]
    have at4 (c : W) (hc : c ∈ T) : 4 ≤ D.degree c := by
      have neq : D.degree c ≠ 3 := by
        intro dc
        have ca : a ∈ D.neighborFinset c := by
          exact (D.mem_neighborFinset ..).mpr ((D.mem_neighborFinset ..).mp (mem_erase.mp hc).2).symm
        apply Finset.disjoint_left.mp (dis c b dc db (mem_erase.mp hc).1) ca
        · exact (D.mem_neighborFinset ..).mpr ((D.mem_neighborFinset ..).mp hb).symm
      have := mn c
      omega
    have le := sum_le_sum at4
    rw [sum_const,sz] at le
    norm_num at le
    have bal : (∑ i ∈ T, D.degree i) + D.degree b = ∑ i ∈ D.neighborFinset a, D.degree i :=
      sum_erase_add _ (fun z => D.degree z) hb
    refine ⟨by omega,b,(D.mem_neighborFinset ..).mp hb,db,?_⟩
    intro c ac ne
    have hc : c ∈ T := mem_erase.mpr ⟨ne,(D.mem_neighborFinset ..).mpr ac⟩
    have := at4 c hc
    by_contra bad
    have lt := sum_lt_sum at4 ⟨c,hc,by omega⟩
    rw [sum_const,sz] at lt
    norm_num at lt
    omega
  refine ⟨?_,?_,dis,fun h a ha => (cheap h.le a ha).2⟩
  · by_cases h : D.edgeFinset.card ≤ 47
    · exact .inl (le_antisymm h (cheap h y dy).1)
    exact .inr (by omega)
  · omega

#print axioms boundary
end NextRoot
