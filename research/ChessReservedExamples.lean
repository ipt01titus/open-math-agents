import ChessReservedWallCheck
import ChessControlledWallCheck
namespace ChessReservedExamples
open OMA.S_wp_first_move_advantage_in_chess ChessPawnWall
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def board (c : Color) (s : Square) : Option Piece :=
  match terrain s with
  | some pc => some pc
  | none =>
    if s.2 = homeRank c then initial.pos.board s
    else if s.2 = homeRank c.other ∧ (s.1 = 0 ∨ s.1 = 4 ∨ s.1 = 5 ∨ s.1 = 7) then initial.pos.board s
    else none

def position (c : Color) : Position :=
  ⟨board c,c,(fun _ => false),(fun _ => false),none⟩

theorem white_certified : ChessReservedWallCheck.certify .white (position .white) = true := by decide
theorem black_certified : ChessReservedWallCheck.certify .black (position .black) = true := by decide

theorem white_draw {g : Game} (pos : g.pos = position .white) :
    Guarantees .white (fun o => o = .draw) g :=
  ChessReservedWall.draw (ChessReservedWallCheck.certify_sound (by rw [pos]; exact white_certified))
theorem black_draw {g : Game} (pos : g.pos = position .black) :
    Guarantees .black (fun o => o = .draw) g :=
  ChessReservedWall.draw (ChessReservedWallCheck.certify_sound (by rw [pos]; exact black_certified))

theorem twenty_eight (c : Color) : ChessCaptureHistory.material (board c) = 28 := by cases c <;> decide

def friendlyCount (c : Color) (b : Board) : Nat :=
  (ChessExecutable.squares.filter fun s => match b s with | none => false | some pc => decide (pc.color = c)).length

theorem all_friendly_retained (c : Color) : friendlyCount c (board c) = 16 := by cases c <;> decide
theorem original_home_pieces (c : Color) : ∀ s : Square, s.2 = homeRank c → board c s = initial.pos.board s := by
  cases c <;> decide

theorem old_white_rejects : ChessControlledWallCheck.certify .white (position .white) = false := by decide
theorem old_black_rejects : ChessControlledWallCheck.certify .black (position .black) = false := by decide

/-- A new enemy knight is outside the invariant even if parked on its home square. -/
def withEnemyKnight (c : Color) : Position :=
  { position c with board := Function.update (board c) (1,homeRank c.other) (some ⟨c.other,.knight⟩) }
theorem enemy_knight_rejected (c : Color) : ChessReservedWallCheck.certify c (withEnemyKnight c) = false := by
  cases c <;> decide

#print axioms white_draw
#print axioms black_draw
#print axioms all_friendly_retained
#print axioms original_home_pieces
#print axioms enemy_knight_rejected
end ChessReservedExamples
