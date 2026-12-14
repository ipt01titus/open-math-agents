import LinkPair
import Scan

/-! Only m = 48 can require 36 edges in the degree-three extension step. -/
open Finset SimpleGraph RamseyNumbers Sixteen
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace NextRoot

def Frontier : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → 42 ≤ D.edgeFinset.card → D.edgeFinset.card ≤ 49 →
    D.degree y = 3 → (∀ u, D.degree y ≤ D.degree u) →
    (∀ u, D.degree u = D.degree y →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 16 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card ≤ 36 ∧
       (K.edgeFinset.card = 36 → D.edgeFinset.card = 48 ∧
         (univ.filter (fun u => D.degree u = 3)).card ≤ 6 ∧
         (∀ a b, D.degree a = 3 → D.degree b = 3 → a ≠ b →
            Disjoint (D.neighborFinset a) (D.neighborFinset b)))) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (D.edgeFinset.card = 49 → ∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card


theorem no47 {V : Type} [Fintype V] [DecidableEq V] (D : SimpleGraph V) [DecidableRel D.Adj]
    (n : Fintype.card V = 20) (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (m : D.edgeFinset.card = 47) (y : V) (dy : D.degree y = 3)
    (mn : ∀ u, D.degree y ≤ D.degree u)
    (mx : ∀ u, D.degree u = D.degree y →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) :
    let B := Dᶜ.neighborFinset y
    let K := D.induce (B : Set V)
    B.card = 16 → K.CliqueFree 3 → Kᶜ.CliqueFree 6 → K.edgeFinset.card = 36 → False := by
  intro B K sz kt kf edge
  have cut : K.edgeFinset.card + (∑ z ∈ D.neighborFinset y, D.degree z) =
      D.edgeFinset.card := removed_eq D tri y
  have cost (a : V) (da : D.degree a = 3) :
      (∑ z ∈ D.neighborFinset a, D.degree z) + 36 ≤ D.edgeFinset.card := by
    have := mx a (da.trans dy.symm)
    omega
  have regular := (NextRoot.boundary D n tri free (by omega) (fun a => dy.ge.trans (mn a))
    cost y dy).2.2.2 m
  obtain ⟨x,yx,dx,y4⟩ := regular y dy
  obtain ⟨z,_,dz,x4⟩ := regular x dx
  have eq : y = z := by
    by_contra ne
    have := x4 y yx.symm ne
    omega
  subst z
  exact LastPair.impossiblePair LastPair.checked D tri free y x dy dx yx x4 y4 sz kt kf edge

theorem frontier_split (f : Frontier) : SplitThree := by
  intro V I fv dv fi di D dec y M n num tri free lb ub dy mn mx seed maximal sizes column
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set V)
  have border (eq : K.edgeFinset.card = 36) :
      D.edgeFinset.card = 48 ∧ (univ.filter (fun u => D.degree u = 3)).card ≤ 6 ∧
      (∀ a b, D.degree a = 3 → D.degree b = 3 → a ≠ b →
        Disjoint (D.neighborFinset a) (D.neighborFinset b)) := by
    have m : D.edgeFinset.card ≤ 48 := by
      by_contra! bad
      have h : K.edgeFinset.card ≤ 35 := seed.2.2.2.2 (le_antisymm ub bad)
      omega
    have cut : K.edgeFinset.card + (∑ z ∈ D.neighborFinset y, D.degree z) =
        D.edgeFinset.card := removed_eq D tri y
    have cost (x : V) (dx : D.degree x = 3) :
        (∑ z ∈ D.neighborFinset x, D.degree z) + 36 ≤ D.edgeFinset.card := by
      have := mx x (dx.trans dy.symm)
      omega
    obtain ⟨cases,number,dis,_⟩ := NextRoot.boundary D n tri free m (fun a => dy.ge.trans (mn a)) cost y dy
    refine ⟨cases.resolve_left ?_,number,dis⟩
    intro edge
    exact no47 D n tri free edge y dy mn mx seed.1 seed.2.1 seed.2.2.1 eq
  exact f V I D y M n num tri free lb ub dy mn mx
    ⟨seed.1,seed.2.1,seed.2.2.1,seed.2.2.2.1,border⟩ maximal sizes column

theorem frontier_iff : Frontier ↔ H2 := by
  refine ⟨fun f => equivalence.mp (frontier_split f),?_⟩
  intro h V I fv dv fi di D dec y M n num tri free lb ub dy mn mx seed maximal sizes column
  exact exact_extension.mpr h V I D y M n num tri free lb ub dy mn mx
    ⟨seed.1,seed.2.1,seed.2.2.1,seed.2.2.2.1⟩ maximal sizes column

theorem remaining_frontier (d3 : Frontier) (d4 : SmallCase) :
    classicalRamsey 3 8 = 28 := remaining_split (frontier_split d3) d4

#print axioms no47
#print axioms frontier_iff
#print axioms remaining_frontier
end NextRoot
