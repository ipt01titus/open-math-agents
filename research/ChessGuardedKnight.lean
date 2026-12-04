import ChessGuardedFortress

/-! A knight waits between h3 and f4 in a three-file pawn enclosure. Its king on
g3 guards both destinations. The white bishop on b5 defends the a4/c4 pawns. -/
namespace ChessGuardedKnight
open OMA.S_wp_first_move_advantage_in_chess ChessGuardedFortress

abbrev Index := Square × Bool × Bool

def fixed (s : Square) : Option Piece :=
  match s.1.val, s.2.val with
  | 0,3 | 2,3 | 6,4 | 7,3 => some ⟨.white,.pawn⟩
  | 0,4 | 2,4 | 7,4 => some ⟨.black,.pawn⟩
  | 6,2 => some ⟨.white,.king⟩
  | 1,4 => some ⟨.white,.bishop⟩
  | _,_ => none

def knight (phase : Bool) : Square := if phase then (5,3) else (7,2)

def state (i : Index) : Position where
  board := fun s => if s = i.1 then some ⟨.black,.king⟩ else
    if s = knight i.2.1 then some ⟨.white,.knight⟩ else fixed s
  turn := if i.2.2 then .white else .black
  castleShort := fun _ => false
  castleLong := fun _ => false
  enPassant := none

def allowed (i : Index) : Bool :=
  decide (fixed i.1 = none ∧ ¬ (fileDist i.1 (6,2) ≤ 1 ∧ rankDist i.1 (6,2) ≤ 1))

def policy : Policy Index where
  defender := .white
  state := state
  allowed := allowed
  choice := fun i => ⟨knight i.2.1,knight (!i.2.1),none⟩
  successor := fun i m => if i.2.2 then (i.1,!i.2.1,false) else (m.dst,i.2.1,true)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem certified (i : Index) : check policy i = true := by
  obtain ⟨⟨file,rank⟩,phase,turn⟩ := i
  have valid : ∀ f r : Fin 8, ∀ b t : Bool, check policy ((f,r),b,t) = true := by decide
  exact valid file rank phase turn

theorem nonloss (g : Game) {i : Index} (ok : allowed i = true) (pos : g.pos = state i) :
    Guarantees .white (ChessBoundedSearch.nonloss .white) g :=
  ChessGuardedFortress.nonloss policy certified g ⟨i,ok,pos⟩

#print axioms certified
#print axioms nonloss
end ChessGuardedKnight
