import PivotExists
import Budget

/-! Reroot the regular case before applying the four-pivot reduction. -/
open Finset SimpleGraph RamseyNumbers NextRoot RootCount
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace CleanRoot
variable {G : SimpleGraph W} [DecidableRel G.Adj]

theorem no98 (small : Below36) (four : Four)
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (reg : ∀ a, G.degree a = 7) :
    False := by
  have full : G.edgeFinset.card = 98 := by
    have e := G.sum_degrees_eq_twice_card_edges
    simp [reg,W] at e
    omega
  have li := lights small ht hi (k:=13) full (Or.inr rfl)
  have good (x : W) : clean G x := ⟨reg x,fun z _ => reg z⟩
  have cl : Close G := by
    intro x y ne sx
    have sy := (swap_size ((reg x).trans (reg y).symm)).symm.trans sx
    have l := load_zero (good y).2
    obtain ⟨a,ma,b,mb,only⟩ :=
      directed ht hi ne (good x) (reg y) li (by omega) sx
    refine ⟨a,ma,b,mb,?_,only⟩
    intro e
    apply noFull ht hi x y (good x) (good y) (anti ht ne (reg x) sx) sx sy
    intro i p j q
    by_contra miss
    obtain ⟨rfl,rfl⟩ := only i p j q miss
    exact miss e
  have stop (x y : W) (ne : x ≠ y) (s : (priv G x y).card = 3) : False :=
    switch_root ht hi reg (bound ht hi) cl x y (anti ht ne (reg x) s) s
  have cap (x y : W) (ne : x ≠ y) : c G x y ≤ 3 := by
    have := bound ht hi x y ne
    have e := cut (G:=G) x y
    rw [reg] at e
    by_contra! h
    exact stop x y ne (by omega)
  obtain ⟨y,e,sy⟩ := pivots four ht hi (.inr full) (fun _ => ⟨reg,cap⟩) 0 (good 0)
  exact stop y 0 e.symm.ne sy

#print axioms no98
end CleanRoot
