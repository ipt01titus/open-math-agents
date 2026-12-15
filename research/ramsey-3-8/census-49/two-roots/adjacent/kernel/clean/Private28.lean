import PairRoute

/-! Private neighbourhoods and the total degree deficit at order 28. -/
open Finset SimpleGraph RamseyNumbers NextRoot RootCount
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace CleanRoot
variable {G : SimpleGraph W} [DecidableRel G.Adj]

abbrev N (G : SimpleGraph W) [DecidableRel G.Adj] := G.neighborFinset
def c (G : SimpleGraph W) [DecidableRel G.Adj] (x y : W) := (N G x ∩ N G y).card
def clean (G : SimpleGraph W) [DecidableRel G.Adj] (x : W) : Prop :=
  G.degree x = 7 ∧ ∀ z ∈ N G x, G.degree z = 7
def Light (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ v, clean G v → ∀ y, Gᶜ.Adj v y → (priv G y v).card = 3 →
    (∑ z ∈ priv G y v, (priv G z v).card) ≤ k

theorem symmC (a b : W) : c G a b = c G b a := by unfold c; rw [inter_comm]

theorem cut (a b : W) : (priv G a b).card + c G a b = G.degree a :=
  (card_sdiff_add_card_inter _ _).trans (G.card_neighborFinset_eq_degree _)

theorem adj0 (ht : G.CliqueFree 3) {a b : W} (e : G.Adj a b) : c G a b = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.disjoint_iff_inter_eq_empty.mp
  apply Finset.disjoint_left.mpr
  intro t ha hb
  exact stable ht t ((G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp ha).symm)
    ((G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hb).symm) e

theorem deg7 (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (v : W) :
    G.degree v ≤ 7 := Nat.le_of_lt_succ (degree_lt G ht hi v)

theorem bound (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (v w : W) (ne : v ≠ w) :
    c G v w ≤ 4 := by
  by_cases e : G.Adj v w
  · rw [adj0 ht e]; decide
  have t := TwoContacts.Kernel.codegree_bound ht hi v w ⟨ne,e⟩
  have d := deg7 ht hi v
  unfold c N
  omega

theorem total (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) :
    (∑ v, debt G v) + 2 * G.edgeFinset.card = 196 := by
  rw [← G.sum_degrees_eq_twice_card_edges,← sum_add_distrib]
  have t (v : W) : debt G v + G.degree v = 7 := Nat.sub_add_cancel (deg7 ht hi v)
  simp [t,W]

theorem subcol (ht : G.CliqueFree 3) {v y z : W} (h : z ∈ priv G y v) :
    N G z ∩ N G v ⊆ priv G v y := by
  intro i hi
  obtain ⟨zi,vi⟩ := mem_inter.mp hi
  refine mem_sdiff.mpr ⟨vi,fun yi => ?_⟩
  exact stable ht i ((G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp yi).symm)
    ((G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp zi).symm)
    ((G.mem_neighborFinset ..).mp (mem_sdiff.mp h).1)

#print axioms bound
#print axioms total
end CleanRoot
