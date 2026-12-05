import Mathlib

/-! Regular clause slots and the equality scan in owner order. Every copy is
allocated independently of which port the clause actually uses. -/
namespace ScanLocalPorts

variable {B C L P H : Type*}
abbrev Copy (B C L P H : Type*) := B × C × L × P × H
abbrev OwnerSlot (B C L P H : Type*) := B × H × P × C × L

def byOwner (neighbor : P → Equiv.Perm B) :
    Copy B C L P H ≃ OwnerSlot B C L P H where
  toFun := fun ⟨b,c,l,p,h⟩ => (neighbor p b,h,p,c,l)
  invFun := fun ⟨b,h,p,c,l⟩ => ((neighbor p).symm b,c,l,p,h)
  left_inv := by rintro ⟨b,c,l,p,h⟩; simp
  right_inv := by rintro ⟨b,h,p,c,l⟩; simp

structure Lit (P H : Type*) where
  port : P
  field : H
  sign : Bool

def goodClauses (lit : B → C → L → Lit P H) (w : Copy B C L P H → Bool) :=
  ∀ b c, ∃ l, w (b,c,l,(lit b c l).port,(lit b c l).field) = (lit b c l).sign

def goodGroups (neighbor : P → Equiv.Perm B) (w : Copy B C L P H → Bool) :=
  ∀ b h p c l p' c' l',
    w ((byOwner neighbor).symm (b,h,p,c,l)) = w ((byOwner neighbor).symm (b,h,p',c',l'))

theorem projection [Nonempty P] [Nonempty C] [Nonempty L]
    (neighbor : P → Equiv.Perm B) (lit : B → C → L → Lit P H) :
    (∃ w, goodClauses lit w ∧ goodGroups neighbor w) ↔
      ∃ x : B → H → Bool, ∀ b c, ∃ l,
        x (neighbor (lit b c l).port b) (lit b c l).field = (lit b c l).sign := by
  classical
  constructor
  · rintro ⟨w,hc,hg⟩
    let x (b : B) (h : H) := w ((byOwner neighbor).symm
      (b,h,Classical.ofNonempty,Classical.ofNonempty,Classical.ofNonempty))
    refine ⟨x,?_⟩
    intro b c
    obtain ⟨l,hl⟩ := hc b c
    refine ⟨l,?_,⟩
    change w _ = _
    rw [hg _ _ _ _ _ (lit b c l).port c l]
    simpa [byOwner] using hl
  · rintro ⟨x,h⟩
    let w : Copy B C L P H → Bool := fun ⟨b,_,_,p,f⟩ => x (neighbor p b) f
    refine ⟨w, h, ?_⟩
    intro b f p c l p' c' l'
    simp [w,byOwner]

#print axioms byOwner
#print axioms projection
end ScanLocalPorts
