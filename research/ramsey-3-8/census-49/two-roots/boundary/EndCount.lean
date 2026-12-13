import Matching

/-! Double counting edges incident to degree-five vertices. -/
namespace Sixteen
open Finset SimpleGraph
variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {D : SimpleGraph W} [DecidableRel D.Adj] {C : W → Finset I}

lemma links (D : SimpleGraph W) [DecidableRel D.Adj] (S T : Finset W) :
    (∑ a ∈ S, (friends D T a).card) = ∑ b ∈ T, (friends D S b).card := by
  have line (a : W) (U : Finset W) :
      (friends D U a).card = ∑ b ∈ U, if D.Adj a b then (1 : ℕ) else 0 := by
    rw [Finset.sum_boole,Nat.cast_id]
    congr 1
    ext b
    simp [friends,and_comm]
  simp_rw [line]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  by_cases ab : D.Adj a b
  · simp [ab,ab.symm]
  · simp [ab,mt Adj.symm ab]

theorem no_boundary (h : Bands D) (s : System D (Low D) C) (pos : (Low D).Nonempty) : False := by
  obtain ⟨seven,two⟩ := ring h s pos
  have lo (x : W) (hx : x ∈ Low D) : 2 ≤ (friends D (Mid D) x).card := by
    obtain ⟨cnt,sub⟩ := wide h x hx (two x hx)
    rw [← cnt]
    exact card_le_card (fun _ hm => mem_inter.mpr ⟨(mem_sdiff.mp hm).1,sub hm⟩)
  have hi (u : W) (hu : u ∈ High D) : 5 ≤ (friends D (Mid D) u).card := by
    have sub : D.neighborFinset u ⊆ friends D (Mid D) u ∪ friends D (High D) u := by
      intro z hz
      have nz : D.degree z ≠ 4 := fun e => separate h two (v:=z)
        (mem_filter.mpr ⟨mem_univ _,e⟩) hu ((D.mem_neighborFinset ..).mp hz).symm
      have := h.low z
      have := high_cap h z
      by_cases eq : D.degree z = 5
      · exact mem_union_left _ (mem_inter.mpr ⟨hz,mem_filter.mpr ⟨mem_univ _,eq⟩⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨hz,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
    have cnt := (card_le_card sub).trans (card_union_le _ _)
    have deg : (D.neighborFinset u).card = 6 := (mem_filter.mp hu).2
    have := matching h s pos u hu
    omega
  let U (b : W) := friends D (Low D) b ∪ friends D (High D) b
  have sub (b : W) : U b ⊆ D.neighborFinset b :=
    union_subset (inter_subset_left) (inter_subset_left)
  have cnt (b : W) : (U b).card =
      (friends D (Low D) b).card + (friends D (High D) b).card := by
    apply card_union_of_disjoint
    apply Finset.disjoint_left.mpr
    intro z zl zh
    exact absurd ((mem_filter.mp (step zl).2).2.symm.trans (mem_filter.mp (step zh).2).2)
      (by decide : (4:ℕ) ≠ 6)
  have cap (b : W) (hb : b ∈ Mid D) : (U b).card ≤ 5 :=
    (card_le_card (sub b)).trans (le_of_eq (mem_filter.mp hb).2)
  have total : (∑ b ∈ Mid D, (U b).card) =
      (∑ x ∈ Low D, (friends D (Mid D) x).card) + ∑ u ∈ High D, (friends D (Mid D) u).card := by
    simp_rw [cnt]
    rw [sum_add_distrib,links D (Mid D) (Low D),links D (Mid D) (High D)]
  have left := sum_le_sum lo
  have right := sum_le_sum hi
  have top := sum_le_sum cap
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at left right top
  obtain ⟨bal,mid⟩ := balance h
  have size : (Mid D).card = 8 := by omega

  apply h.free.mono (show 7 ≤ (Mid D).card by omega) (Mid D)
  refine ⟨?_,rfl⟩
  intro x hx y hy ne
  refine ⟨ne,fun xy => ?_⟩
  have strict (b c : W) (hb : b ∈ Mid D) (hc : c ∈ Mid D) (bc : D.Adj b c) :
      (U b).card < 5 := by
    have deg : (D.neighborFinset b).card = 5 := (mem_filter.mp hb).2
    by_contra! bad
    have eq := eq_of_subset_of_card_le (sub b) (by omega)
    have m : c ∈ U b := by rw [eq]; exact (D.mem_neighborFinset ..).mpr bc
    have dc : D.degree c = 5 := (mem_filter.mp hc).2
    rcases mem_union.mp m with l|r
    · have d : D.degree c = 4 := (mem_filter.mp (step l).2).2
      omega
    · have d : D.degree c = 6 := (mem_filter.mp (step r).2).2
      omega
  have less (b : W) (hb : b ∈ Mid D) :
      (U b).card + (if b = x then 1 else 0 : ℕ) ≤ 5 := by
    by_cases e : b = x
    · subst b
      simpa using strict x y hx hy xy
    simpa [e] using cap b hb
  have t := sum_lt_sum less ⟨y,hy,by simpa [Ne.symm ne] using strict y x hy hx xy.symm⟩
  rw [sum_add_distrib,Finset.sum_boole,sum_const,nsmul_eq_mul,Nat.cast_id] at t
  have eq : (Mid D).filter (fun b => b = x) = {x} := by ext b; simp; grind
  rw [eq,card_singleton,size] at t
  norm_num at t
  omega

#print axioms no_boundary
end Sixteen
