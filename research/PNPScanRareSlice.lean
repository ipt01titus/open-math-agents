import Mathlib
/-! Rare changes to two disjoint majority-closed reference languages can preserve
an arbitrary original intersection. Each transformed language has density one quarter. -/
namespace ScanRareSlice
variable {X : Type*} [Fintype X] [DecidableEq X]

def label (d : Fin 4) (active accepted : Bool) : Fin 4 :=
  if active && accepted then 0 else d

theorem joint (active a b : Bool) :
    (∃ t : Fin 4, t = label 1 active a ∧ t = label 2 active b) ↔
    active = true ∧ a = true ∧ b = true := by
  cases active <;> cases a <;> cases b <;> decide

def graph (f : X → Fin 4) : Finset (X × Fin 4) := Finset.univ.image (fun x => (x,f x))

theorem graph_mem (f : X → Fin 4) (x : X) (t : Fin 4) : (x,t) ∈ graph f ↔ t=f x := by
  simp [graph,eq_comm]

theorem graph_size (f : X → Fin 4) : (graph f).card = Fintype.card X := by
  rw [graph,Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h),Finset.card_univ]

theorem changes (f g : X → Fin 4) (s : Finset X) (agree : ∀ x ∉ s, f x = g x) :
    ((graph f \ graph g) ∪ (graph g \ graph f)).card ≤ 2*s.card := by
  let smaller (h : X → Fin 4) := s.image (fun x => (x,h x))
  have sub (a b : X → Fin 4) (eqn : ∀ x ∉ s, a x = b x) : graph a \ graph b ⊆ smaller a := by
    rintro ⟨x,t⟩ h
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp h
    have e := (graph_mem a x t).mp ha
    have hx : x ∈ s := by
      by_contra hn
      exact hb ((graph_mem b x t).mpr (e.trans (eqn x hn)))
    exact Finset.mem_image.mpr ⟨x,hx,by simp [e]⟩
  have b1 := (Finset.card_le_card (sub f g agree)).trans
    (Finset.card_image_le : (smaller f).card ≤ s.card)
  have b2 := (Finset.card_le_card (sub g f (fun x h => (agree x h).symm))).trans
    (Finset.card_image_le : (smaller g).card ≤ s.card)
  have h := Finset.card_union_le (graph f \ graph g) (graph g \ graph f)
  omega

#print axioms joint
#print axioms graph_size
#print axioms changes
end ScanRareSlice
