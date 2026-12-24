import Threats

/-! Black's recapture on the third move. Each fourth move onto a local
square is impossible, harmless, answered by a legal capture, or excluded
by the two-attacker lemma. Indices start at a8 and go towards h6. -/
namespace BlackFour
open OMA.S_wp_first_move_advantage_in_chess FirstCapture TwoCapture
open ChessMoveDecisions

abbrev startBoard : Board := shell .black 0 false

def slot (s : Square) : Nat := s.1.val + 8*(7-s.2.val)
def sq (j : Nat) : Square := (Fin.ofNat 8 j, Fin.ofNat 8 (7-j/8))
def kind (b : Board) (s : Square) := ((b s).map Piece.kind).getD .king

def firstFrom (s : Square) : Square :=
  sq (match slot s with
    | 2 => 3 | 5 => 7 | 8 => 18 | 9 => 2 | 10 | 11 => 3
    | 12 => 18 | 13 => 23 | 14 => 5 | 15 => 7 | 18 => 9 | _ => 14)

def secondFrom (s u : Square) : Square :=
  let t := slot s
  sq (match slot u with
    | 1 | 2 | 3 => 0
    | 5 | 6 => 7
    | 7 => 14
    | 10 => if t = 2 then 2 else if t = 11 then 11 else 3
    | 11 => if t = 9 then 3 else 2
    | 12 => if t = 2 || t = 10 || t = 11 then 5 else 3
    | 13 => if t = 5 then 5 else 23
    | 14 => 5
    | 19 => 10
    | _ => 14)

def after (s : Square) : Board :=
  put startBoard (firstFrom s) s ⟨.black,kind startBoard (firstFrom s)⟩

def parry (s u : Square) :=
  u = ksq .black ∨ shut .black (after s) u ∨ harmless .black (after s) u false ∨
    (firstRisk s ∧ secondRisk u) ∨
      canTake .black (after s) u (secondFrom s u) (kind (after s) (secondFrom s u))

instance (s u : Square) : Decidable (parry s u) := by unfold parry; infer_instance

def verified (s : Square) :=
  inside .black s → ¬ shut .black startBoard s → startBoard s ≠ none →
    canTake .black startBoard s (firstFrom s) (kind startBoard (firstFrom s)) ∧
    ok .black (after s) ∧ after s (ksq .black) = some ⟨.black,.king⟩ ∧
    ∀ u, inside .black u → parry s u

instance (s : Square) : Decidable (verified s) := by unfold verified; infer_instance

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem board_cert : ∀ s, verified s := by decide +kernel

#print axioms board_cert
end BlackFour
