import ChessTacticalDraw

namespace ChessQueenTrade
open OMA.S_wp_first_move_advantage_in_chess ChessBishopRetro
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def board : Board := fun s =>
  if s = (2,1) then some ⟨.white,.king⟩ else if s = (0,7) then some ⟨.black,.king⟩
  else if s = (0,0) ∨ s = (7,2) then some ⟨.white,.rook⟩
  else if s = (1,7) ∨ s = (7,7) then some ⟨.black,.rook⟩
  else if s = (5,0) then some ⟨.white,.bishop⟩ else if s = (5,7) then some ⟨.black,.bishop⟩
  else if s = (2,5) then some ⟨.white,.queen⟩ else if s = (1,6) then some ⟨.black,.queen⟩
  else ChessPawnWall.terrain s

def position : Position := ⟨board,.white,fun _ => false,fun _ => false,none⟩
def takesQueen : Move := ⟨(2,5),(1,6),none⟩
def kingTakes : Move := ⟨(0,7),(1,6),none⟩
def rookTakes : Move := ⟨(1,7),(1,6),none⟩
def afterTrade := play position takesQueen

theorem twenty_six : ChessCaptureHistory.material board = 26 := by decide
theorem capture_legal : Legal position takesQueen := by decide
theorem gives_check : InCheck afterTrade.board .black := by decide
theorem king_legal : Legal afterTrade kingTakes := by decide
theorem rook_legal : Legal afterTrade rookTakes := by decide

private theorem replies : ChessCompactSearch.moves afterTrade = [kingTakes,rookTakes] := by rfl
theorem forced_replies (m : Move) : Legal afterTrade m ↔ m = kingTakes ∨ m = rookTakes := by
  rw [← ChessCompactSearch.mem_moves,replies,List.mem_cons,List.mem_singleton]

theorem king_draw {g : Game} (pos : g.pos = play afterTrade kingTakes) : ForcesDraw .white g :=
  ChessControlledWall.draw (ChessControlledWallCheck.certify_sound (by rw [pos]; decide))
theorem rook_draw {g : Game} (pos : g.pos = play afterTrade rookTakes) : ForcesDraw .white g :=
  ChessControlledWall.draw (ChessControlledWallCheck.certify_sound (by rw [pos]; decide))

theorem after_draw {g : Game} (pos : g.pos = afterTrade) : ForcesDraw .white g := by
  apply opponent_predecessor (by rw [pos]; decide)
    (fun mate => mate.2 ⟨kingTakes,by rw [pos]; exact king_legal⟩)
  intro m hm
  rw [pos] at hm
  rcases (forced_replies m).mp hm with rfl | rfl
  · exact king_draw (by change play g.pos kingTakes = _; rw [pos])
  · exact rook_draw (by change play g.pos rookTakes = _; rw [pos])

/-- White trades both queens in two plies and then uses the verified
unbounded drawing strategy, for every clock and earlier-position history. -/
theorem white_draw {g : Game} (pos : g.pos = position) : ForcesDraw .white g :=
  own_predecessor (by rw [pos]; rfl) (by rw [pos]; exact capture_legal)
    (after_draw (by change play g.pos takesQueen = _; rw [pos]; rfl))

def fresh : Game := ⟨position,0,[]⟩
theorem unbounded_draw : Guarantees .white (fun o => o = .draw) fresh := white_draw rfl

/-- The earlier bishop-only policy is not legal after the queen opens the chain. -/
def bishopOut : Move := ⟨(5,0),(4,1),none⟩
def bishopBack : Move := ⟨(4,1),(5,0),none⟩
def blackTakesQueen : Move := ⟨(1,6),(2,5),none⟩
def blackTakesPawn : Move := ⟨(2,5),(3,4),none⟩
def blackOpens : Move := ⟨(3,4),(4,3),none⟩
def fail1 := play position bishopOut
def fail2 := play fail1 blackTakesQueen
def fail3 := play fail2 bishopBack
def fail4 := play fail3 blackTakesPawn
def fail5 := play fail4 bishopOut
def fail6 := play fail5 blackOpens

theorem old_policy_prefix :
    Legal position bishopOut ∧ Legal fail1 blackTakesQueen ∧ Legal fail2 bishopBack ∧
    Legal fail3 blackTakesPawn ∧ Legal fail4 bishopOut ∧ Legal fail5 blackOpens := by
  decide
theorem queen_checks : InCheck fail6.board .white := by decide
theorem old_policy_fails : ¬ Legal fail6 bishopBack := by decide

#print axioms forced_replies
#print axioms white_draw
#print axioms old_policy_fails
end ChessQueenTrade
