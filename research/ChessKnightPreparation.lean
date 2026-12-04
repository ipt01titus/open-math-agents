import ChessQueenExchangeCheck
namespace ChessKnightPreparation
open OMA.S_wp_first_move_advantage_in_chess ChessBishopRetro
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def board : Board := fun s =>
  if s = (2,2) then some ⟨.white,.king⟩ else if s = (0,7) then some ⟨.black,.king⟩
  else if s = (0,0) ∨ s = (7,2) then some ⟨.white,.rook⟩
  else if s = (1,7) ∨ s = (2,7) then some ⟨.black,.rook⟩
  else if s = (5,0) then some ⟨.white,.bishop⟩ else if s = (0,6) then some ⟨.black,.bishop⟩
  else if s = (2,5) then some ⟨.white,.queen⟩ else if s = (1,6) then some ⟨.black,.queen⟩
  else if s = (0,5) then some ⟨.white,.knight⟩ else if s = (2,6) then some ⟨.black,.knight⟩
  else ChessPawnWall.terrain s

def position : Position := ⟨board,.white,fun _ => false,fun _ => false,none⟩
def takesKnight : Move := ⟨(0,5),(2,6),none⟩
def forcedRook : Move := ⟨(2,7),(2,6),none⟩
def afterKnight := play position takesKnight
def afterRecapture := play afterKnight forcedRook
def takesQueen : Move := ⟨(2,5),(1,6),none⟩
def afterQueen := play afterRecapture takesQueen

theorem twenty_eight : ChessCaptureHistory.material board = 28 := by decide
theorem knight_legal : Legal position takesKnight := by decide
theorem knight_check : InCheck afterKnight.board .black := by decide
theorem rook_legal : Legal afterKnight forcedRook := by decide
private theorem only_reply : ChessCompactSearch.moves afterKnight = [forcedRook] := by rfl
theorem forced_reply (m : Move) : Legal afterKnight m ↔ m = forcedRook := by
  rw [← ChessCompactSearch.mem_moves,only_reply,List.mem_singleton]

theorem queen_legal : Legal afterRecapture takesQueen := by decide
theorem queen_check : InCheck afterQueen.board .black := by decide
private theorem has_reply : Legal afterQueen ⟨(0,7),(1,6),none⟩ := by decide
private theorem all_certified : (ChessCompactSearch.moves afterQueen).all
    (fun m => ChessControlledWallCheck.certify .white (play afterQueen m)) = true := by decide

theorem after_queen_draw {g : Game} (pos : g.pos = afterQueen) : ForcesDraw .white g := by
  apply opponent_predecessor (by rw [pos]; decide)
    (fun mate => mate.2 ⟨⟨(0,7),(1,6),none⟩,by rw [pos]; exact has_reply⟩)
  intro m hm
  have yes := List.all_eq_true.mp all_certified m ((ChessCompactSearch.mem_moves _ _).mpr (pos ▸ hm))
  exact ChessControlledWall.draw (ChessControlledWallCheck.certify_sound (by
    change ChessControlledWallCheck.certify .white (play g.pos m) = true
    rw [pos]; exact yes))

theorem after_recapture_draw {g : Game} (pos : g.pos = afterRecapture) : ForcesDraw .white g :=
  own_predecessor (by rw [pos]; rfl) (by rw [pos]; exact queen_legal)
    (after_queen_draw (by change play g.pos takesQueen = _; rw [pos]; rfl))

theorem after_knight_draw {g : Game} (pos : g.pos = afterKnight) : ForcesDraw .white g := by
  apply opponent_predecessor (by rw [pos]; decide) (fun mate => mate.2 ⟨forcedRook,by rw [pos]; exact rook_legal⟩)
  intro m hm
  have only := (forced_reply m).mp (pos ▸ hm)
  subst m
  exact after_recapture_draw (by change play g.pos forcedRook = _; rw [pos]; rfl)

theorem white_draw {g : Game} (pos : g.pos = position) : ForcesDraw .white g :=
  own_predecessor (by rw [pos]; rfl) (by rw [pos]; exact knight_legal)
    (after_knight_draw (by change play g.pos takesKnight = _; rw [pos]; rfl))

/-- The diagonal pin rules out the queen recapture after the knight check. -/
theorem queen_cannot_take_knight : ¬ Legal afterKnight ⟨(1,6),(2,6),none⟩ := by decide

def bishopOut : Move := ⟨(5,0),(4,1),none⟩
def bishopBack : Move := ⟨(4,1),(5,0),none⟩
def knightBreaks : Move := ⟨(2,6),(1,4),none⟩
def fail1 := play position bishopOut
def fail2 := play fail1 knightBreaks

theorem old_policy_prefix : Legal position bishopOut ∧ Legal fail1 knightBreaks := by decide
theorem knight_checks : InCheck fail2.board .white := by decide
theorem old_policy_fails : ¬ Legal fail2 bishopBack := by decide

#print axioms forced_reply
#print axioms white_draw
#print axioms queen_cannot_take_knight
#print axioms old_policy_fails
end ChessKnightPreparation
