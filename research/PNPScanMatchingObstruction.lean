import Mathlib
/-! An arbitrary finite matching gadget with optional hidden terminals cannot
enforce the relation in which three visible terminals are either all covered
or all exposed. A fixed point of a matching involution is an exposed vertex. -/
namespace ScanMatchingObstruction
open Finset SimpleGraph

theorem few_ends {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (connected : H.Connected) (S : Finset W)
    (degree : ∀ w, H.degree w ≤ 2) (enddeg : ∀ w ∈ S, H.degree w ≤ 1) : S.card ≤ 2 := by
  classical
  have bound : (∑ w, (H.degree w + if w ∈ S then 1 else 0)) ≤ ∑ _w : W, 2 := by
    apply sum_le_sum
    intro w _
    by_cases hw : w ∈ S
    · simp [hw]; have h := enddeg w hw; omega
    · simpa [hw] using degree w
  simp [sum_add_distrib] at bound
  have h := connected.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← H.edgeFinset_card] at h
  have e := H.sum_degrees_eq_twice_card_edges
  omega

def overlay {V} (a b : V → V) (ha : Function.Involutive a) (hb : Function.Involutive b) : SimpleGraph V where
  Adj u v := u≠v ∧ (a u=v ∨ b u=v)
  symm := by
    constructor
    intro u v h
    refine ⟨Ne.symm h.1,?_⟩
    rcases h.2 with he|he
    · exact Or.inl (he ▸ ha u)
    · exact Or.inr (he ▸ hb u)
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem switch_three {V : Type} [Fintype V] (port : Fin 3 ↪ V)
    (allowed : V → V → Prop) (a b : V → V) (ha : Function.Involutive a)
    (hb : Function.Involutive b) (aa : ∀ v, allowed v (a v)) (bb : ∀ v, allowed v (b v))
    (exposed : ∀ j, a (port j)=port j) (covered : ∀ j, b (port j)≠port j) :
    ∃ f : V → V, Function.Involutive f ∧ (∀ v, allowed v (f v)) ∧
      f (port 0)≠port 0 ∧ ∃ j, f (port j)=port j := by
  classical
  let G := overlay a b ha hb
  let C := G.connectedComponentMk (port 0)
  have closedA (x : V) : x ∈ C.supp ↔ a x ∈ C.supp := by
    by_cases eq : a x=x
    · simp [eq]
    · exact C.mem_supp_congr_adj (show G.Adj x (a x) from ⟨Ne.symm eq,Or.inl rfl⟩)
  have closedB (x : V) : x ∈ C.supp ↔ b x ∈ C.supp := by
    by_cases eq : b x=x
    · simp [eq]
    · exact C.mem_supp_congr_adj (show G.Adj x (b x) from ⟨Ne.symm eq,Or.inr rfl⟩)
  let f (v : V) := if v ∈ C.supp then b v else a v
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ C.supp
    · simp only [f,if_pos hx,if_pos ((closedB x).mp hx),hb x]
    · simp only [f,if_neg hx,if_neg (fun h => hx ((closedA x).mpr h)),ha x]
  · intro v; by_cases h : v ∈ C.supp
    · simpa only [f,if_pos h] using bb v
    · simpa only [f,if_neg h] using aa v
  · have h : port 0 ∈ C.supp := rfl
    simpa only [f,if_pos h] using covered 0
  · by_contra! h
    have inC (j : Fin 3) : port j ∈ C.supp := by
      by_contra hn
      exact h j (by simpa only [f,if_neg hn] using exposed j)
    let p : Fin 3 ↪ C := ⟨fun j => ⟨port j,inC j⟩,fun _ _ h => port.injective (congrArg Subtype.val h)⟩
    let A (x : C) : C := ⟨a x,(closedA x).mp x.property⟩
    let B (x : C) : C := ⟨b x,(closedB x).mp x.property⟩
    let H := C.toSimpleGraph
    let S := univ.map p
    have neighbors (x : C) : H.neighborFinset x ⊆ {A x,B x} := by
      intro y hy
      have adj : G.Adj x y := (H.mem_neighborFinset _ _).mp hy
      rcases adj.2 with e|e
      · exact mem_insert.mpr (Or.inl (Subtype.ext e.symm))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Subtype.ext e.symm)))
    have ends (x : C) (hx : x ∈ S) : H.degree x ≤ 1 := by
      obtain ⟨j,_,rfl⟩ := mem_map.mp hx
      have sub : H.neighborFinset (p j) ⊆ {B (p j)} := by
        intro y hy
        have adj : G.Adj (p j) y := (H.mem_neighborFinset _ _).mp hy
        rcases adj.2 with e|e
        · exact False.elim (adj.1 ((exposed j).symm.trans e))
        · exact mem_singleton.mpr (Subtype.ext e.symm)
      simpa using card_le_card sub
    have bound (x : C) : H.degree x ≤ 2 := by
      have h := card_le_card (neighbors x)
      have h2 := card_insert_le (A x) {B x}
      simp only [card_singleton] at h2
      exact h.trans h2
    have impossible := few_ends H C.connected_toSimpleGraph S bound ends
    simp [S] at impossible

#print axioms few_ends
#print axioms switch_three
end ScanMatchingObstruction
