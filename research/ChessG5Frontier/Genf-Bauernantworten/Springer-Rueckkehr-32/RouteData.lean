import ClockRootTest

/-! A legal 32-ply knight route back to the initial position. -/
namespace ChessRepetitionRoute
open OMA.S_wp_first_move_advantage_in_chess

def moves32 : List Move := [
  ⟨(1,0),(0,2),none⟩,⟨(1,7),(0,5),none⟩,⟨(0,2),(1,0),none⟩,⟨(6,7),(5,5),none⟩,
  ⟨(1,0),(0,2),none⟩,⟨(5,5),(6,7),none⟩,⟨(0,2),(1,0),none⟩,⟨(0,5),(1,3),none⟩,
  ⟨(1,0),(2,2),none⟩,⟨(1,3),(2,5),none⟩,⟨(2,2),(1,0),none⟩,⟨(2,5),(0,4),none⟩,
  ⟨(1,0),(2,2),none⟩,⟨(0,4),(2,5),none⟩,⟨(2,2),(1,0),none⟩,⟨(6,7),(5,5),none⟩,
  ⟨(6,0),(5,2),none⟩,⟨(2,5),(1,7),none⟩,⟨(5,2),(6,0),none⟩,⟨(5,5),(3,4),none⟩,
  ⟨(6,0),(5,2),none⟩,⟨(3,4),(5,5),none⟩,⟨(5,2),(6,0),none⟩,⟨(5,5),(6,3),none⟩,
  ⟨(6,0),(7,2),none⟩,⟨(6,3),(7,5),none⟩,⟨(7,2),(6,0),none⟩,⟨(1,7),(0,5),none⟩,
  ⟨(6,0),(7,2),none⟩,⟨(0,5),(1,7),none⟩,⟨(7,2),(6,0),none⟩,⟨(7,5),(6,7),none⟩]

def target := moves32.foldl Game.next initial

end ChessRepetitionRoute
