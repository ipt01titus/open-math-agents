import Frontier
import HighRoot

/-! The two remaining extension conditions. For both, m ≥ 48 requires full rows.
Adapted from Sixteen.at_least_four and Sixteen.upper_tight. -/
open Finset SimpleGraph RamseyNumbers Sixteen NextRoot
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace RootCount

def Three : Prop :=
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
    (48 ≤ D.edgeFinset.card → ∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card


def Four : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → 42 ≤ D.edgeFinset.card → D.edgeFinset.card ≤ 49 →
    D.degree y = 4 → (∀ u, D.degree y ≤ D.degree u) →
    (∀ u, D.degree u = D.degree y →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 15 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card ≤ 30) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (48 ≤ D.edgeFinset.card → ∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card


theorem sparse_stop (three : Three) (four : Four)
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (M : I → Finset V)
    (n : Fintype.card V = 20) (num : Fintype.card I = 7)
    (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (lb : 42 ≤ D.edgeFinset.card) (ub : D.edgeFinset.card ≤ 47)
    (maximal : ∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i))
    (column : ∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7)
    (lim : TwoContacts.Limit D M) : False := by
  have small := eighteen_works
  have two := TwoContacts.Kernel.degree_two_closed
  classical
  have pos : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ,n]; decide)
  obtain ⟨x,_,least⟩ := Finset.exists_min_image univ (fun v => D.degree v) pos
  let L := univ.filter (fun v => D.degree v = D.degree x)
  let weight (v : V) := ∑ z ∈ D.neighborFinset v, D.degree z
  have hx : x ∈ L := mem_filter.mpr ⟨mem_univ _,rfl⟩
  obtain ⟨y,hy,best⟩ := Finset.exists_max_image L weight ⟨x,hx⟩
  have equal := (mem_filter.mp hy).2
  have low (v : V) : D.degree y ≤ D.degree v := equal.le.trans (least v (mem_univ _))
  have top (v : V) (hv : D.degree v = D.degree y) : weight v ≤ weight y :=
    best v (mem_filter.mpr ⟨mem_univ _,hv.trans equal⟩)
  have lower : 2 ≤ D.degree y := by
    have := nonneighbors_lt small D tri free y
    rw [degree_compl,n] at this
    omega
  have upper : D.degree y ≤ 4 := by
    by_contra! h
    have total := sum_le_sum (s := univ) (fun v _ => (show 5 ≤ D.degree v from Nat.le_trans h (low v)))
    rw [sum_const,card_univ,n,D.sum_degrees_eq_twice_card_edges] at total
    norm_num at total
    omega
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set V)
  have card : B.card = 20 - 1 - D.degree y := by
    change Dᶜ.degree y = _
    rw [degree_compl,n]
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
  have cost : K.edgeFinset.card + weight y = D.edgeFinset.card := removed_eq D tri y

  rcases (show D.degree y = 2 ∨ D.degree y = 3 ∨ D.degree y = 4 by omega) with d | d | dy
  · have sz : B.card = 17 := by omega
    have bound := seventeen_upper K ((Fintype.card_coe B).trans sz) kt kf
    obtain ⟨J,S,hs,miss,big⟩ := two V I D y M n num tri free lb (by omega) d low top ⟨sz,kt,kf,bound⟩ maximal (fun h => False.elim (by omega)) column
    have := lim J S hs miss
    omega
  · have sz : B.card = 16 := by omega
    have small : K.edgeFinset.card ≤ 35 := by
      by_contra! big
      have light (a : V) (da : D.degree a = 3) : weight a + 36 ≤ D.edgeFinset.card := by
        have := top a (da.trans d.symm)
        omega
      obtain ⟨cases,_,_,match3⟩ := NextRoot.boundary D n tri free (by omega)
        (fun a => d.ge.trans (low a)) light y d
      have m : D.edgeFinset.card = 47 := by omega
      by_cases e : K.edgeFinset.card = 36
      · exact no47 D n tri free m y d low top sz kt kf e
      obtain ⟨z,yz,dz,_⟩ := match3 m y d
      have h := light z dz
      exact adjacent D tri free y z d dz yz (show weight z ≤ 11 by omega) sz kt kf (show 37 ≤ K.edgeFinset.card by omega)
    obtain ⟨J,S,hs,miss,big⟩ := three V I D y M n num tri free lb (by omega) d low top
      ⟨sz,kt,kf,show K.edgeFinset.card ≤ 36 by omega,fun e =>
        False.elim (by change K.edgeFinset.card = 36 at e; omega)⟩ maximal (fun h => False.elim (by omega)) column
    have := lim J S hs miss
    omega

  · have lower4 (v : V) : 4 ≤ D.degree v := dy.ge.trans (low v)
    have sz : B.card = 15 := by omega
    obtain ⟨a,da,r⟩ := pivot_below_49 D n tri free (by omega) lower4 ⟨y,dy⟩
    have wt := top a (da.trans dy.symm)
    change D.edgeFinset.card ≤ 30 + weight a at r
    have bound : K.edgeFinset.card ≤ 30 := by omega
    obtain ⟨J,S,h,miss,big⟩ := four V I D y M n num tri free lb (by omega) dy low top
      ⟨sz,kt,kf,bound⟩ maximal (fun h => False.elim (by omega)) column
    have := lim J S h miss
    omega

#print axioms sparse_stop
end RootCount
