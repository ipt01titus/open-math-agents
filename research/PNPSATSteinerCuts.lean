import Mathlib.Tactic
import Mathlib.Data.Finset.Prod

namespace OMA.SteinerCuts
open Finset
variable {V R : Type} [DecidableEq V] [Fintype V] [Fintype R]
variable (row : R → Finset V)
def linear : Prop := ∀ i j x y, x≠y → x ∈ row i → y ∈ row i → x ∈ row j → y ∈ row j → i=j

/-- After switching variables, each row may independently demand one true or one false bit. -/
def score (negative : R → Bool) (T : Finset V) : ℕ :=
  ∑ i, if (T ∩ row i).card = (if negative i then 2 else 1) then 1 else 0

theorem crossing (three : ∀ i, (row i).card=3) (linearRows : linear row)
    (negative : R → Bool) (T : Finset V) :
    2 * score row negative T ≤ T.card * Tᶜ.card := by
  classical
  let edges (i : R) := (T ∩ row i) ×ˢ (Tᶜ ∩ row i)
  have dis : (↑(Finset.univ : Finset R) : Set R).PairwiseDisjoint edges := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have a := Finset.mem_product.mp hp
    have b := Finset.mem_product.mp hq
    have hx := Finset.mem_inter.mp a.1
    have hy := Finset.mem_inter.mp a.2
    have n : p.1 ≠ p.2 := by
      intro e
      exact Finset.mem_compl.mp hy.1 (e ▸ hx.1)
    exact hij (linearRows i j p.1 p.2 n hx.2 hy.2 (Finset.mem_inter.mp b.1).2 (Finset.mem_inter.mp b.2).2)
  have sub : Finset.univ.biUnion edges ⊆ T ×ˢ Tᶜ := by
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    have a := Finset.mem_product.mp hi
    exact Finset.mem_product.mpr ⟨(Finset.mem_inter.mp a.1).1, (Finset.mem_inter.mp a.2).1⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_biUnion dis, Finset.card_product] at cap
  apply le_trans _ cap
  unfold score
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have splitT : (Tᶜ ∩ row i).card + (T ∩ row i).card = 3 := by
    have he : Tᶜ ∩ row i = row i \ T := by ext x; simp [and_comm]
    rw [he, Finset.inter_comm T, Finset.card_sdiff_add_card_inter, three]
  simp only [edges, Finset.card_product]
  have localCount (a b : ℕ) (g : Bool) (hs : b+a=3) :
      2 * (if a=(if g then 2 else 1) then 1 else 0) ≤ a*b := by
    have ha : a≤3 := by omega
    have hb : b≤3 := by omega
    interval_cases a <;> interval_cases b <;> cases g <;> simp_all
  exact localCount _ _ _ splitT

theorem partial_ceiling (three : ∀ i, (row i).card=3) (linearRows : linear row)
    (negative : R → Bool) (T : Finset V) :
    8 * score row negative T ≤ Fintype.card V ^ 2 := by
  have h := crossing row three linearRows negative T
  have htotal : Tᶜ.card + T.card = Fintype.card V := by
    rw [Finset.card_compl]; exact Nat.sub_add_cancel (Finset.card_le_univ T)
  zify at h htotal ⊢
  nlinarith [sq_nonneg ((T.card : ℤ) - Tᶜ.card), congrArg (fun x : ℤ => x^2) htotal]

end OMA.SteinerCuts
#print axioms OMA.SteinerCuts.crossing
#print axioms OMA.SteinerCuts.partial_ceiling
