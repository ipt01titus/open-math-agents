import ChessPawnRoomCheck
import ChessReservedEndgameSearch
namespace ChessPawnRoomExamples
open OMA.S_wp_first_move_advantage_in_chess ChessSparseWalls
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def board (pat : Pattern) (l : Level) (c : Color) (s : Square) : Option Piece :=
  match grid pat l s with
  | some pc => some pc
  | none =>
    if s.2 = homeRank c then initial.pos.board s
    else if s = (4,homeRank c.other) then some ⟨c.other,.king⟩ else none

def position (pat : Pattern) (l : Level) (c : Color) : Position :=
  ⟨board pat l c,c,(fun _ => false),(fun _ => false),none⟩

theorem all_certified (c : Color) : ∀ pat l,
    ChessPawnRoomCheck.certify (shape pat l) c (position pat l c) = true := by cases c <;> decide

theorem full_nonloss (pat : Pattern) (l : Level) (c : Color) {g : Game} (pos : g.pos = position pat l c) :
    Guarantees c (ChessBoundedSearch.nonloss c) g :=
  ChessPawnRooms.nonloss (ChessPawnRoomCheck.certify_sound (ChessPawnRoomCheck.sparse_inside pat l c)
    (by rw [pos]; exact all_certified c pat l))

theorem material (c : Color) : ∀ pat l,
    ChessCaptureHistory.material (board pat l c) = (if pat.val < 4 then 15 else 17) := by cases c <;> decide

theorem home_pieces (c : Color) : ∀ pat l, ∀ s : Square, s.2 = homeRank c → board pat l c s = initial.pos.board s := by
  cases c <;> decide

def whiteGame : Game := ⟨position 8 1 .white,0,[]⟩
def blackGame : Game := ⟨position 8 1 .black,0,[]⟩
theorem old_white_uncertified : ChessReservedEndgameSearch.certificate .white whiteGame = false := by decide
theorem old_black_uncertified : ChessReservedEndgameSearch.certificate .black blackGame = false := by decide

#print axioms full_nonloss
#print axioms material
#print axioms home_pieces
#print axioms old_white_uncertified
#print axioms old_black_uncertified
end ChessPawnRoomExamples
