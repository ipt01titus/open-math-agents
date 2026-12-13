import Layers

/-! The three degree classes in a regular 49-edge neighbourhood. -/
namespace Sixteen
open Finset SimpleGraph
variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {D : SimpleGraph W} [DecidableRel D.Adj] {C : W → Finset I}

def High {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] :=
  univ.filter (fun a => G.degree a = 6)
def Mid {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] :=
  univ.filter (fun a => G.degree a = 5)
abbrev Wide (D : SimpleGraph W) [DecidableRel D.Adj] (a : W) :=
  D.neighborFinset a \ Low D

structure Bands (D : SimpleGraph W) [DecidableRel D.Adj] : Prop where
  order : Fintype.card W = 20
  tri : D.CliqueFree 3
  free : Dᶜ.CliqueFree 7
  full : D.edgeFinset.card = 49
  low : ∀ a, 4 ≤ D.degree a
  price : ∀ a ∈ Low D, (∑ z ∈ D.neighborFinset a, D.degree z) ≤ 18
  common : ∀ a b, a ≠ b → (D.neighborFinset a ∩ D.neighborFinset b).card ≤ 3

lemma high_cap (h : Bands D) (x : W) : D.degree x ≤ 6 := by
  by_contra! bad
  exact h.free.mono bad (D.neighborFinset x) ⟨by
    rw [coe_neighborFinset,isClique_compl]
    exact D.isIndepSet_neighborSet_of_triangleFree h.tri x,rfl⟩

lemma balance (h : Bands D) :
    (High D).card + 2 = (Low D).card ∧ (Mid D).card + 2*(Low D).card = 22 := by
  have localEq (x : W) :
      D.degree x + (if D.degree x = 4 then 1 else 0 : ℕ) =
        5 + (if D.degree x = 6 then 1 else 0 : ℕ) := by
    have := h.low x
    have := high_cap h x
    split_ifs <;> omega
  have localEq' (x : W) :
      (if D.degree x = 4 then 1 else 0 : ℕ) + (if D.degree x = 5 then 1 else 0 : ℕ) +
      (if D.degree x = 6 then 1 else 0 : ℕ) = 1 := by
    have := h.low x
    have := high_cap h x
    split_ifs <;> omega
  have a := sum_congr (s₁ := (univ : Finset W)) (s₂ := univ) rfl (fun x _ => localEq x)
  have b := sum_congr (s₁ := (univ : Finset W)) (s₂ := univ) rfl (fun x _ => localEq' x)
  simp only [sum_add_distrib,D.sum_degrees_eq_twice_card_edges,h.full,sum_const,card_univ,
    h.order,nsmul_eq_mul,Nat.cast_id,Finset.sum_boole] at a b
  unfold Low Mid High
  omega

lemma costs (h : Bands D) (x : W) (hx : x ∈ Low D) :
    2 + (friends D (High D) x).card ≤ (friends D (Low D) x).card := by
  have pt (z : W) : 5 + (if D.degree z = 6 then 1 else 0 : ℕ) ≤
      D.degree z + (if D.degree z = 4 then 1 else 0 : ℕ) := by
    have := h.low z
    split_ifs <;> omega
  have sum := sum_le_sum (s := D.neighborFinset x) (fun z _ => pt z)
  have size : (D.neighborFinset x).card = 4 := (mem_filter.mp hx).2
  have f (k : ℕ) : (D.neighborFinset x).filter (fun z => D.degree z = k) =
      D.neighborFinset x ∩ univ.filter (fun z => D.degree z = k) := by ext z; simp
  rw [sum_add_distrib,sum_add_distrib,sum_const,size,Finset.sum_boole,Finset.sum_boole,f,f] at sum
  have price := h.price x hx
  norm_num at sum
  unfold friends High Low
  omega

lemma wide (h : Bands D) (x : W) (hx : x ∈ Low D) (cnt : (friends D (Low D) x).card = 2) :
    (Wide D x).card = 2 ∧ Wide D x ⊆ Mid D := by
  have total := card_sdiff_add_card_inter (D.neighborFinset x) (Low D)
  have sz : (D.neighborFinset x).card = 4 := (mem_filter.mp hx).2
  have zero : (friends D (High D) x).card = 0 := by have := costs h x hx; omega
  refine ⟨by unfold friends at cnt; unfold Wide; omega,?_⟩
  intro z hz
  have deg4 : D.degree z ≠ 4 := fun e => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have deg6 : D.degree z ≠ 6 := by
    intro e
    have pos := card_pos.mpr (show (friends D (High D) x).Nonempty from
      ⟨z,mem_inter.mpr ⟨(mem_sdiff.mp hz).1,mem_filter.mpr ⟨mem_univ _,e⟩⟩⟩)
    omega
  have := h.low z
  have := high_cap h z
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem ring (h : Bands D) (s : System D (Low D) C)
    (pos : (Low D).Nonempty) :
    7 ≤ (Low D).card ∧ ∀ x ∈ Low D, (friends D (Low D) x).card = 2 := by
  let A := Low D
  have bound (x : W) (hx : x ∈ A) :
      1 + 3*(friends D A x).card ≤ A.card := by
    have b := layers s x hx
    have le := sum_le_sum (s := friends D A x) (fun p hp =>
      (show 1 ≤ (friends D A p).card - 1 by
        have aux : 2 ≤ (friends D A p).card := s.many p (step hp).2
        omega))
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at le
    change 1 + (friends D A x).card +
      2 * (∑ p ∈ friends D A x, ((friends D A p).card - 1)) ≤ A.card at b
    omega
  constructor
  · obtain ⟨x,hx⟩ := pos
    have b := bound x hx
    have := s.many x hx
    unfold A at b
    omega
  intro x hx
  have many := s.many x hx
  by_contra ne
  have three : 3 ≤ (friends D A x).card := by unfold A; omega
  have b := bound x hx
  have bal : (Mid D).card + 2*A.card = 22 := (balance h).2
  have few : (Mid D).card ≤ 2 := by omega
  have all (p : W) (hp : p ∈ friends D A x) : Wide D p = Mid D ∧ (Wide D p).card = 2 := by
    have eq : (friends D A p).card = 2 := by
      have cnt : 2 ≤ (friends D A p).card := s.many _ (step hp).2
      by_contra neq
      have le := sum_lt_sum (s := friends D A x) (f := fun _ => 1)
        (g := fun z => (friends D A z).card - 1)
        (fun z hz => by
          have ln : 2 ≤ (friends D A z).card := s.many _ (step hz).2
          omega) ⟨p,hp,by omega⟩
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at le
      have t : 1 + (friends D A x).card +
          2 * (∑ z ∈ friends D A x, ((friends D A z).card - 1)) ≤ A.card := layers s x hx
      omega
    obtain ⟨ct,sub⟩ := wide h p (step hp).2 eq
    exact ⟨eq_of_subset_of_card_le sub (by omega),ct⟩
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (friends D A x).card by omega)
  have ct := (all a ha).2
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Wide D a).card by omega)
  have hz' : z ∈ Wide D b := by rwa [(all b hb).1,← (all a ha).1]
  have eq := s.short a (step ha).2 b (step hb).2 ab x hx (step ha).1.symm (step hb).1.symm z
    ((D.mem_neighborFinset ..).mp (mem_sdiff.mp hz).1) ((D.mem_neighborFinset ..).mp (mem_sdiff.mp hz').1)
  exact (mem_sdiff.mp hz).2 (eq ▸ hx)

#print axioms ring
end Sixteen
