import ChessBishopRetro

namespace ChessBishopExamples
open OMA.S_wp_first_move_advantage_in_chess ChessBishopRetro
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def fresh (b : Board) : Game where
  pos := ⟨b,.white,fun _ => false,fun _ => false,none⟩
  clock := 0
  earlier := []

/-- White Kg1 Be4; Black Kh3 Qf2 Bb5. White to move. -/
def queenGame : Game := fresh fun s =>
  if s = (6,0) then some ⟨.white,.king⟩ else if s = (4,3) then some ⟨.white,.bishop⟩
  else if s = (7,2) then some ⟨.black,.king⟩ else if s = (5,1) then some ⟨.black,.queen⟩
  else if s = (1,4) then some ⟨.black,.bishop⟩ else none

def takesQueen : Move := ⟨(6,0),(5,1),none⟩
def toCorner : Move := ⟨(6,0),(7,0),none⟩
def queenMate : Move := ⟨(5,1),(7,1),none⟩

theorem queen_capture : Legal queenGame.pos takesQueen := by decide
theorem after_queen_capture : Dead (play queenGame.pos takesQueen) :=
  certified_dead (by decide : certified (play queenGame.pos takesQueen) = true)
theorem queen_draw : ForcesDraw .white queenGame :=
  own_predecessor rfl queen_capture (dead_draw _ after_queen_capture)

theorem corner_legal : Legal queenGame.pos toCorner := by decide
theorem reply_legal : Legal (play queenGame.pos toCorner) queenMate := by decide
theorem corner_mate : Checkmate (play (play queenGame.pos toCorner) queenMate) := by
  let := ChessExecutable.mateDec (play (play queenGame.pos toCorner) queenMate)
  decide

theorem queen_game_not_dead : ¬ Dead queenGame.pos := fun dead =>
  dead ⟨_,(Relation.ReflTransGen.single (show Next queenGame.pos _ from ⟨toCorner,corner_legal,rfl⟩)).tail
    ⟨queenMate,reply_legal,rfl⟩,corner_mate⟩

theorem queen_game_live : ∀ o, ¬ Ended queenGame o := by
  intro o h
  rcases h with ⟨mate,_⟩ | ⟨_,_,st|d|rep|clock⟩
  · exact mate.2 ⟨_,queen_capture⟩
  · exact st.2 ⟨_,queen_capture⟩
  · exact queen_game_not_dead d
  · obtain ⟨l,sub,ln,_⟩ := rep
    have := sub.length_le
    simp [queenGame,fresh,ln] at this
  · exact (by decide : ¬ 150 ≤ queenGame.clock) clock

/-- White Ka5 Bc3; Black Kc4 Ra6. White is in check; only Kxa6 is legal. -/
def rookGame : Game := fresh fun s =>
  if s = (0,4) then some ⟨.white,.king⟩ else if s = (2,2) then some ⟨.white,.bishop⟩
  else if s = (2,3) then some ⟨.black,.king⟩ else if s = (0,5) then some ⟨.black,.rook⟩ else none

def takesRook : Move := ⟨(0,4),(0,5),none⟩
private theorem lone_move : ChessCompactSearch.moves rookGame.pos = [takesRook] := by rfl
theorem in_check : InCheck rookGame.pos.board .white := by decide
theorem rook_capture : Legal rookGame.pos takesRook := by decide

/-- Even before the forced capture, no legal continuation can reach mate. -/
theorem rook_game_dead : Dead rookGame.pos := by
  apply (dead_iff _).mpr
  refine ⟨fun h => h.2 ⟨_,rook_capture⟩,?_⟩
  intro m hm
  have mem := (ChessCompactSearch.mem_moves _ _).mpr hm
  rw [lone_move,List.mem_singleton] at mem
  subst m
  exact certified_dead (by decide : certified (play rookGame.pos takesRook) = true)

#print axioms queen_draw
#print axioms queen_game_live
#print axioms corner_mate
#print axioms rook_game_dead
end ChessBishopExamples
