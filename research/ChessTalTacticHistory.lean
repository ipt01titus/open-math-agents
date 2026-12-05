import ChessTalKristiansenGame
import ChessTacticalClaims
namespace ChessTalTacticHistory
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalClaims ChessTalKristiansen ChessExecutable ChessMoveDecisions
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
def squares : List Square := [(7,0),(6,2),(3,3),(3,4),(0,7),(6,7)]
def old : List Nat := [17140624,363408,17140631,363415,17140624,363408,17140631,363415,17132439,355223,17132439,355223,17132439,355223,17132439,355223,17132439,355223,17129623,352407,17129623,352407,17132439,355223,17132439,355223,17132439,355223,17132439,355223,17129623,352407,17129623,352407,17129623,24727,16801943,24727,16801943,24727,16801936,3170448,19947664,3170448,19947675,3170459,19947675,3170459,19947675,3170459,19947675,3170459,19947675,3170459,19947675,3145883,19923099,3145883]
theorem prior : g58.earlier.map (tag squares) = old := by decide +kernel
def state (x b m : Move) := ((g58.next x).next b).next m
def earlierTags (x b : Move) := [tag squares ((g58.next x).next b).pos,tag squares (g58.next x).pos,tag squares g58.pos] ++ old
theorem tags (x b m : Move) : (state x b m).earlier.map (tag squares) = earlierTags x b := by
  change _ :: _ :: _ :: g58.earlier.map (tag squares) = _; rw [prior]; rfl
private theorem inc (g : Game) (m : Move) : (g.next m).clock ≤ g.clock+1 := by
  change (if _ then 0 else g.clock+1) ≤ g.clock+1; split <;> simp
theorem clock (x b m : Move) : (state x b m).clock ≤ 11 := by
  have a := inc g58 x; have b1 := inc (g58.next x) b; have h := inc ((g58.next x).next b) m
  have t : g58.clock = 8 := rfl; unfold state; omega
end ChessTalTacticHistory
