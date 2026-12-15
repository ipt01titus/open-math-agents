import Separate
import CapPivot
import FourPivot

/-! A clean root must have a degree-three pivot unless it yields the
exceptional 49-edge configuration. In that case use the regular cap. -/
open Finset SimpleGraph RamseyNumbers NextRoot RootCount
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace CleanRoot
variable {G : SimpleGraph W} [DecidableRel G.Adj]

theorem pivots (solve : Four)
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (size : G.edgeFinset.card = 97 ∨ G.edgeFinset.card = 98)
    (last : G.edgeFinset.card = 98 →
      (∀ a, G.degree a = 7) ∧ (∀ a b, a ≠ b → c G a b ≤ 3)) :
    Pivots G := by
  intro v cv
  by_contra no
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set W)
  have m : D.edgeFinset.card + 49 = G.edgeFinset.card := by
    have t := balance G ht hi v
    rw [cv.1,load_zero cv.2,add_zero] at t
    exact t
  let N := G.neighborFinset v
  let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
  have nN : Fintype.card N = 7 := (Fintype.card_coe N).trans cv.1
  have nB : Fintype.card B = 20 := by
    rw [Fintype.card_coe]
    change Gᶜ.degree v = 20
    rw [G.degree_compl, show Fintype.card W = 28 from rfl, cv.1]
  obtain ⟨tri,free,rows,lim⟩ := neighborhood_data G v ht hi
  have sixA (i : N) : (A i).card = 6 := by
    have t : (A i).card + 1 = G.degree i.val := row_any G ht v i
    rw [cv.2 i i.property] at t
    omega
  obtain ⟨M,maximal,sizes,cols,bound⟩ := maximal_contacts D A nN tri free rows lim
  have six (i : N) : (M i).card = 6 := by
    have h := sixA i
    have q := sizes i
    omega
  have lower (x : B) : 3 ≤ D.degree x :=
    TwoContacts.Kernel.row_degree D x A nB nN tri free rows lim
  have lo (x : B) : 4 ≤ D.degree x := by
    by_contra! h
    have dx : D.degree x = 3 := by have := lower x; omega
    let f : B ↪ W := Function.Embedding.subtype _
    have pair (a : B) : Gᶜ.Adj v a.val := (Gᶜ.mem_neighborFinset ..).mp a.property
    have image (a : B) : priv G a.val v = (D.neighborFinset a).map f := by
      ext z
      constructor
      · intro hz
        obtain ⟨adj,miss⟩ := mem_sdiff.mp hz
        have az := (G.mem_neighborFinset ..).mp adj
        have bz : z ∈ B := (Gᶜ.mem_neighborFinset ..).mpr
          ⟨fun eq => (pair a).2 (eq.symm ▸ az.symm),fun e => miss ((G.mem_neighborFinset ..).mpr e)⟩
        exact mem_map.mpr ⟨⟨z,bz⟩,(D.mem_neighborFinset ..).mpr az,rfl⟩
      · intro hz
        obtain ⟨i,m,rfl⟩ := mem_map.mp hz
        exact mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ((D.mem_neighborFinset ..).mp m),
          fun e => (pair i).2 ((G.mem_neighborFinset ..).mp e)⟩
    have deg (a : B) : (priv G a.val v).card = D.degree a := by
      rw [image,card_map,card_neighborFinset_eq_degree]
    exact no ⟨x.val,pair x,(deg x).trans dx⟩
  apply Sixteen.four_clean solve D M nB nN tri free (by omega) (by omega) maximal
    (fun _ => six) cols bound lo
  intro full
  obtain ⟨reg,cap⟩ := last (by omega)
  exact Sixteen.reject31 G ht hi reg cap v nB free full lo

#print axioms pivots
end CleanRoot
