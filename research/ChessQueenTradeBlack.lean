import ChessTacticalDraw

namespace ChessQueenTradeBlack
open OMA.S_wp_first_move_advantage_in_chess ChessBishopRetro
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def board : Board := fun s =>
  if s = (0,0) then some ⟨.white,.king⟩ else if s = (2,6) then some ⟨.black,.king⟩
  else if s = (1,0) ∨ s = (7,0) then some ⟨.white,.rook⟩
  else if s = (0,7) ∨ s = (7,6) then some ⟨.black,.rook⟩
  else if s = (5,0) then some ⟨.white,.bishop⟩ else if s = (5,7) then some ⟨.black,.bishop⟩
  else if s = (1,1) then some ⟨.white,.queen⟩ else if s = (2,2) then some ⟨.black,.queen⟩
  else ChessPawnWall.terrain s

def position : Position := ⟨board,.black,fun _ => false,fun _ => false,none⟩
def takesQueen : Move := ⟨(2,2),(1,1),none⟩
def kingTakes : Move := ⟨(0,0),(1,1),none⟩
def rookTakes : Move := ⟨(1,0),(1,1),none⟩
def afterTrade := play position takesQueen

theorem twenty_six : ChessCaptureHistory.material board = 26 := by decide
theorem capture_legal : Legal position takesQueen := by decide
theorem gives_check : InCheck afterTrade.board .white := by decide
theorem king_legal : Legal afterTrade kingTakes := by decide
theorem rook_legal : Legal afterTrade rookTakes := by decide

private theorem replies : ChessCompactSearch.moves afterTrade = [kingTakes,rookTakes] := by rfl
theorem forced_replies (m : Move) : Legal afterTrade m ↔ m = kingTakes ∨ m = rookTakes := by
  rw [← ChessCompactSearch.mem_moves,replies,List.mem_cons,List.mem_singleton]

theorem king_draw {g : Game} (pos : g.pos = play afterTrade kingTakes) : ForcesDraw .black g :=
  ChessControlledWall.draw (ChessControlledWallCheck.certify_sound (by rw [pos]; decide))
theorem rook_draw {g : Game} (pos : g.pos = play afterTrade rookTakes) : ForcesDraw .black g :=
  ChessControlledWall.draw (ChessControlledWallCheck.certify_sound (by rw [pos]; decide))

theorem after_draw {g : Game} (pos : g.pos = afterTrade) : ForcesDraw .black g := by
  apply opponent_predecessor (by rw [pos]; decide)
    (fun mate => mate.2 ⟨kingTakes,by rw [pos]; exact king_legal⟩)
  intro m hm
  rw [pos] at hm
  rcases (forced_replies m).mp hm with rfl | rfl
  · exact king_draw (by change play g.pos kingTakes = _; rw [pos])
  · exact rook_draw (by change play g.pos rookTakes = _; rw [pos])

/-- Black trades both queens in two plies and then uses the verified
unbounded drawing strategy, for every clock and earlier-position history. -/
theorem black_draw {g : Game} (pos : g.pos = position) : ForcesDraw .black g :=
  own_predecessor (by rw [pos]; rfl) (by rw [pos]; exact capture_legal)
    (after_draw (by change play g.pos takesQueen = _; rw [pos]; rfl))

def fresh : Game := ⟨position,0,[]⟩
theorem unbounded_draw : Guarantees .black (fun o => o = .draw) fresh := black_draw rfl


#print axioms forced_replies
#print axioms black_draw
end ChessQueenTradeBlack
