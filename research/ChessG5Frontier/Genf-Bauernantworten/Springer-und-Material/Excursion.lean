import Rochaderecht
namespace ChessKnightExcursion
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions ChessExecutable

set_option maxHeartbeats 260000000
set_option maxRecDepth 48000
def tour : List Move := [
  ⟨(6,0),(5,2),none⟩,⟨(6,7),(5,5),none⟩,⟨(5,2),(3,3),none⟩,⟨(5,5),(3,4),none⟩,
  ⟨(1,0),(0,2),none⟩,⟨(1,7),(0,5),none⟩,⟨(3,3),(5,2),none⟩,⟨(3,4),(5,5),none⟩,
  ⟨(5,2),(6,0),none⟩,⟨(5,5),(6,7),none⟩,⟨(6,0),(7,2),none⟩,⟨(6,7),(7,5),none⟩,
  ⟨(7,2),(5,3),none⟩,⟨(7,5),(5,4),none⟩,⟨(5,3),(3,2),none⟩,⟨(5,4),(3,5),none⟩,
  ⟨(3,2),(1,3),none⟩,⟨(3,5),(1,4),none⟩,⟨(0,2),(2,3),none⟩,⟨(0,5),(2,4),none⟩,
  ⟨(2,3),(4,2),none⟩,⟨(2,4),(4,5),none⟩,⟨(1,3),(3,2),none⟩,⟨(1,4),(3,5),none⟩,
  ⟨(4,2),(2,3),none⟩,⟨(4,5),(2,4),none⟩,⟨(3,2),(5,3),none⟩,⟨(3,5),(5,4),none⟩,
  ⟨(5,3),(7,2),none⟩,⟨(5,4),(7,5),none⟩,⟨(7,2),(6,0),none⟩,⟨(7,5),(6,7),none⟩,
  ⟨(6,0),(5,2),none⟩,⟨(6,7),(5,5),none⟩,⟨(5,2),(3,3),none⟩,⟨(5,5),(3,4),none⟩,
  ⟨(3,3),(1,2),none⟩,⟨(3,4),(1,5),none⟩,⟨(2,3),(0,2),none⟩,⟨(2,4),(0,5),none⟩,
  ⟨(0,2),(1,0),none⟩,⟨(0,5),(1,7),none⟩,⟨(1,0),(2,2),none⟩,⟨(1,7),(2,5),none⟩,
  ⟨(2,2),(4,3),none⟩,⟨(2,5),(4,4),none⟩,⟨(4,3),(6,2),none⟩,⟨(4,4),(6,5),none⟩,
  ⟨(1,2),(3,3),none⟩,⟨(1,5),(3,4),none⟩,⟨(3,3),(5,2),none⟩,⟨(3,4),(5,5),none⟩,
  ⟨(5,2),(6,0),none⟩,⟨(5,5),(6,7),none⟩,⟨(6,0),(7,2),none⟩,⟨(6,7),(7,5),none⟩,
  ⟨(7,2),(5,3),none⟩,⟨(7,5),(5,4),none⟩,⟨(5,3),(3,2),none⟩,⟨(5,4),(3,5),none⟩,
  ⟨(3,2),(1,3),none⟩,⟨(3,5),(1,4),none⟩,⟨(6,2),(4,3),none⟩,⟨(6,5),(4,4),none⟩,
  ⟨(1,3),(3,2),none⟩,⟨(1,4),(3,5),none⟩,⟨(3,2),(5,3),none⟩,⟨(3,5),(5,4),none⟩,
  ⟨(5,3),(7,2),none⟩,⟨(5,4),(7,5),none⟩,⟨(7,2),(6,0),none⟩,⟨(7,5),(6,7),none⟩,
  ⟨(6,0),(5,2),none⟩,⟨(6,7),(5,5),none⟩,⟨(5,2),(3,3),none⟩,⟨(5,5),(3,4),none⟩,
  ⟨(4,3),(2,2),none⟩,⟨(4,4),(2,5),none⟩,⟨(3,3),(5,2),none⟩,⟨(3,4),(5,5),none⟩,
  ⟨(5,2),(6,0),none⟩,⟨(5,5),(6,7),none⟩,⟨(6,0),(7,2),none⟩,⟨(6,7),(7,5),none⟩,
  ⟨(7,2),(5,3),none⟩,⟨(7,5),(5,4),none⟩,⟨(5,3),(3,2),none⟩,⟨(5,4),(3,5),none⟩,
  ⟨(3,2),(1,3),none⟩,⟨(3,5),(1,4),none⟩,⟨(2,2),(1,0),none⟩,⟨(2,5),(1,7),none⟩,
  ⟨(1,3),(3,2),none⟩,⟨(1,4),(3,5),none⟩,⟨(3,2),(5,3),none⟩,⟨(3,5),(5,4),none⟩,
  ⟨(5,3),(7,2),none⟩,⟨(5,4),(7,5),none⟩,⟨(7,2),(6,0),none⟩,⟨(7,5),(6,7),none⟩]

def reached := tour.foldl Game.next initial
theorem hundred : tour.length = 100 ∧ reached.clock = 100 := by decide +kernel
theorem law : lawful initial tour = true := by decide +kernel
theorem standard : reached.pos = initial.pos := by
  have ok : squares.all (fun s => decide (reached.pos.board s = initial.pos.board s)) = true := by decide +kernel
  have board := funext (fun s => of_decide_eq_true (List.all_eq_true.mp ok s ((by decide : ∀ t : Square, t ∈ squares) s)))
  have ht : reached.pos.turn = initial.pos.turn := by decide +kernel
  have hs : reached.pos.castleShort = initial.pos.castleShort := by
    funext c; cases c <;> decide +kernel
  have hl : reached.pos.castleLong = initial.pos.castleLong := by
    funext c; cases c <;> decide +kernel
  have ep : reached.pos.enPassant = initial.pos.enPassant := by decide +kernel
  exact (show ∀ p q : Position, p.board = q.board → p.turn = q.turn →
    p.castleShort = q.castleShort → p.castleLong = q.castleLong → p.enPassant = q.enPassant → p = q from by
    intro p q; cases p; cases q; simp; exact fun a b c d e => ⟨a,b,c,d,e⟩) _ _ board ht hs hl ep
theorem unique : distinctEarlier reached := by decide +kernel
#print axioms hundred
#print axioms law
#print axioms standard
#print axioms unique
end ChessKnightExcursion
