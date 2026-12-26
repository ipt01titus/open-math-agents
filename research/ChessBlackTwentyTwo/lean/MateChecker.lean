import FiniteChecker

/-! Compact, independently checkable White mate certificates. Each
branch stores one legal Black defence and the selected White attack.
The checker enumerates all legal Black moves from the formal rules,
not from the supplied certificate or the C++ engine. -/
namespace ChessStaticThreshold
open ChessB7Rules ChessB7Decisions

inductive MateCert where
  | node (branches : List (Move × Move × MateCert))

def mateCheck : Nat → Position → Nat → Nat → Nat → MateCert → Bool
  | 0, p, _, _, _, _ => blackMateB p
  | n+1, p, d, q, w, .node bs =>
    blackMateB p ||
    (decide (p.turn = .black ∧ 0 < d) && !(legalMoves p).isEmpty &&
      everyMove p fun r =>
        bs.any fun (s,m,t) =>
          decide (s = r) && decide (Legal (play p r) m) &&
          decide (landingCapture (play p r) m ≤ q) &&
          decide (lowerCharge m ≤ w) &&
          mateCheck n (play (play p r) m) (d-landing m)
            (q-landingCapture (play p r) m) (w-lowerCharge m) t)

theorem mate_leaf (p : Position) (d q w : Nat)
    (h : blackMateB p = true) : ¬ BlackRoot p d q w := by
  intro safe
  obtain ⟨hm,hb⟩ := (blackMateB_iff p).mp h
  exact safe.1 hm hb

theorem following_white (p : Position) (m : Move) (d q w : Nat)
    (has : 0 < d) (hm : Legal p m) (cap : landingCapture p m ≤ q)
    (low : lowerCharge m ≤ w) (safe : FiniteRounds p d q w) :
    BlackRoot (play p m) (d-landing m)
      (q-landingCapture p m) (w-lowerCharge m) :=
  (finite_step p d q w).mp safe has m hm cap low

theorem mateCheck_sound (n : Nat) (p : Position) (d q w : Nat) (t : MateCert)
    (h : mateCheck n p d q w t = true) : ¬ BlackRoot p d q w := by
  induction n generalizing p d q w t with
  | zero => exact mate_leaf p d q w h
  | succ n ih =>
    cases t with
    | node bs =>
      rw [mateCheck,Bool.or_eq_true] at h
      rcases h with leaf | step
      · exact mate_leaf p d q w leaf
      · intro safe
        simp only [Bool.and_eq_true,decide_eq_true_eq,everyMove_iff,List.any_eq_true] at step
        obtain ⟨⟨⟨_,pos⟩,hne⟩,all⟩ := step
        have has : ∃ r, Legal p r := by
          classical
          by_cases h : ∃ r, Legal p r
          · exact h
          · have e := (legal_empty p).mpr h
            simp [e] at hne
        obtain ⟨r,hr,cont⟩ := safe.2 pos has
        obtain ⟨⟨s,m,t⟩,_,⟨⟨⟨⟨eq,hm⟩,cap⟩,low⟩,child⟩⟩ := all r hr
        exact ih _ _ _ _ _ child (following_white _ _ _ _ _ pos hm cap low cont)

-- A mate tree disproves the executable finite solver's SAFE value.
-- Thus a rejection of a fixed reply is expressed in the same formal
-- rules as a positive finite landing-budget certificate.
theorem mateCheck_false (n : Nat) (p : Position) (d q w : Nat) (t : MateCert)
    (h : mateCheck n p d q w t = true) : blackRootB p d q w = false := by
  cases e : blackRootB p d q w with
  | false => rfl
  | true => exact (mateCheck_sound n p d q w t h ((blackRootB_iff _ _ _ _).mp e)).elim

-- Lean's exact board representation from compact square indices.
def squareN (n : Nat) : Square :=
  (⟨n % 8,Nat.mod_lt _ (by decide)⟩,⟨(n/8)%8,Nat.mod_lt _ (by decide)⟩)

def moveN (a b : Nat) (pr : Option Kind := none) : Move :=
  ⟨squareN a,squareN b,pr⟩

def boardN (xs : Array (Option Piece)) : Board :=
  fun s => xs[s.2.val*8+s.1.val]?.getD none

def positionN (xs : Array (Option Piece)) (col : Color) (csw clw csb clb : Bool)
    (ep : Option Square := none) : Position :=
  ⟨boardN xs,col,(fun c => if c = .white then csw else csb),
    (fun c => if c = .white then clw else clb),ep⟩

#print axioms mateCheck_sound
#print axioms mateCheck_false
end ChessStaticThreshold
