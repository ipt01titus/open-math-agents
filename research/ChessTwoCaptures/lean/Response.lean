import Inbound
import Crown
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess FirstCapture

def defending (d : Color) (v : Mode) (i : Bool) (s : Square) : Square × Kind :=
  let q := if v == 14 then row d 3 else home d 3
  if s.2 = homeRank d then
    match s.1.val with
    | 0 => (home d 1,.rook)
    | 1 => if i then (third d 2,.knight) else (home d 0,.rook)
    | 2 => (q,.queen)
    | 3 => (third d 2,.knight)
    | _ => (home d 7,.rook)
  else if s.2 = pawnRank d then
    match s.1.val with
    | 0 => (third d 2,.knight)
    | 1 => (home d 2,.bishop)
    | 2 => (q,.queen)
    | 3 => if v == 14 then (home d 2,.bishop) else (q,.queen)
    | 4 => if v == 6 then (third d 2,.knight) else (q,.queen)
    | 5 => (third d 7,.knight)
    | 6 => (home d 5,.bishop)
    | _ => (home d 7,.rook)
  else
    match s.1.val with
    | 1 => (row d 0,.pawn)
    | 2 => (row d 1,.pawn)
    | 3 => if v == 9 then (home d 5,.bishop) else (row d 2,.pawn)
    | 4 => (row d 3,.pawn)
    | 5 => if v == 10 then (q,.queen) else (row d 6,.pawn)
    | 6 => (row d 7,.pawn)
    | _ => (row d 6,.pawn)

def follow (d : Color) (v : Mode) (i : Bool) (s : Square) : Mode × Bool :=
  if s.2 = homeRank d then (v+1,!i)
  else if s.2 = pawnRank d then (12,i)
  else
    match s.1.val with
    | 1 => (v+2,i)
    | 3 => (v+3,i)
    | 4 => (13,i)
    | 5 => (v+4,i)
    | _ => (v+5,i)

def goesOn (d : Color) (v : Mode) (i : Bool) (s a : Square) (k : Kind)
    (w : Mode) (j : Bool) : Prop :=
  firstPhase w = false ∧
  (exposed w = true → v = 0 ∧ double d s) ∧
  (w = 13 → v = 0 ∧ s = third d 4 ∧ a = row d 3) ∧
  localEq d (shell d w j) (put (shell d v i) a s ⟨d,k⟩)

instance (d : Color) (v : Mode) (i : Bool) (s a : Square) (k : Kind) (w : Mode) (j : Bool) :
    Decidable (goesOn d v i s a k w j) := by unfold goesOn; infer_instance

def stopped (d : Color) (v : Mode) (i : Bool) (s : Square) :=
  firstPhase v = false ∧ shell d v i s ≠ none ∧
  harmless d (shell d v i) s (exposed v && decide (double d s))
instance (d : Color) (v : Mode) (i : Bool) (s : Square) :
    Decidable (stopped d v i s) := by unfold stopped; infer_instance

def trigger (d : Color) (v : Mode) (i : Bool) (s : Square) :=
  inside d s ∧ s ≠ ksq d ∧ ¬ shut d (shell d v i) s ∧
  (v = 13 → s ≠ home d 3) ∧ ¬ stopped d v i s
instance (d : Color) (v : Mode) (i : Bool) (s : Square) :
    Decidable (trigger d v i s) := by unfold trigger; infer_instance
end TwoCapture
