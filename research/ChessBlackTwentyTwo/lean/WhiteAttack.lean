import MateChecker

/-! A certificate beginning with White's selected move. This is used
for independent refutations of a fixed Black reply. -/
namespace ChessStaticThreshold
open ChessB7Rules ChessB7Decisions

def whiteAttackCheck (n : Nat) (p : Position) (d q w : Nat)
    (m : Move) (t : MateCert) : Bool :=
  decide (0 < d) && decide (Legal p m) &&
  decide (landingCapture p m ≤ q) && decide (lowerCharge m ≤ w) &&
  mateCheck n (play p m) (d-landing m)
    (q-landingCapture p m) (w-lowerCharge m) t

theorem whiteAttack_sound (n : Nat) (p : Position) (d q w : Nat)
    (m : Move) (t : MateCert) (h : whiteAttackCheck n p d q w m t = true) :
    ¬ FiniteRounds p d q w := by
  intro safe
  simp only [whiteAttackCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨pos,hm⟩,cap⟩,low⟩,child⟩ := h
  exact mateCheck_sound _ _ _ _ _ _ child
    (following_white _ _ _ _ _ pos hm cap low safe)

theorem whiteAttack_false (n : Nat) (p : Position) (d q w : Nat)
    (m : Move) (t : MateCert) (h : whiteAttackCheck n p d q w m t = true) :
    finiteB p d q w = false := by
  cases e : finiteB p d q w with
  | false => rfl
  | true => exact (whiteAttack_sound n p d q w m t h ((finiteB_iff _ _ _ _).mp e)).elim

#print axioms whiteAttack_sound
#print axioms whiteAttack_false
end ChessStaticThreshold
