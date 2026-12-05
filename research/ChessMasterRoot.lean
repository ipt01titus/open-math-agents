import ChessRestartSearch
import ChessMasterCornerCache
namespace ChessMasterRoot
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessRestartSearch ChessIrreversible ChessMoveDecisions ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def book : List (List Move × Move) := [
  ([⟨(6,0),(7,2),none⟩],⟨(3,6),(3,4),none⟩),
  ([⟨(6,0),(5,2),none⟩],⟨(6,7),(5,5),none⟩),
  ([⟨(1,0),(2,2),none⟩],⟨(3,6),(3,4),none⟩),
  ([⟨(1,0),(0,2),none⟩],⟨(4,6),(4,4),none⟩),
  ([⟨(7,1),(7,2),none⟩],⟨(4,6),(4,4),none⟩),
  ([⟨(6,1),(6,2),none⟩],⟨(3,6),(3,4),none⟩),
  ([⟨(5,1),(5,2),none⟩],⟨(4,6),(4,4),none⟩),
  ([⟨(4,1),(4,2),none⟩],⟨(6,7),(5,5),none⟩),
  ([⟨(3,1),(3,2),none⟩],⟨(3,6),(3,4),none⟩),
  ([⟨(2,1),(2,2),none⟩],⟨(6,7),(5,5),none⟩),
  ([⟨(1,1),(1,2),none⟩],⟨(4,6),(4,4),none⟩),
  ([⟨(0,1),(0,2),none⟩],⟨(3,6),(3,4),none⟩),
  ([⟨(7,1),(7,3),none⟩],⟨(3,6),(3,4),none⟩),
  ([⟨(6,1),(6,3),none⟩],⟨(3,6),(3,4),none⟩),
  ([⟨(5,1),(5,3),none⟩],⟨(3,6),(3,4),none⟩),
  ([⟨(4,1),(4,3),none⟩],⟨(3,6),(3,4),none⟩),
  ([⟨(3,1),(3,3),none⟩],⟨(6,7),(5,5),none⟩),
  ([⟨(2,1),(2,3),none⟩],⟨(6,7),(5,5),none⟩),
  ([⟨(1,1),(1,3),none⟩],⟨(4,6),(4,4),none⟩),
  ([⟨(0,1),(0,3),none⟩],⟨(6,7),(5,5),none⟩),
  ([⟨(6,7),(7,5),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(6,7),(5,5),none⟩,⟨(4,1),(4,3),none⟩],⟨(4,3),(4,4),none⟩),
  ([⟨(1,7),(2,5),none⟩,⟨(4,1),(4,3),none⟩],⟨(6,0),(5,2),none⟩),
  ([⟨(1,7),(0,5),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(7,6),(7,5),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(6,6),(6,5),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(5,6),(5,5),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(4,6),(4,5),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(3,6),(3,5),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(2,6),(2,5),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(1,6),(1,5),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(0,6),(0,5),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(7,6),(7,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(6,6),(6,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(5,6),(5,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(4,3),(5,4),none⟩),
  ([⟨(4,6),(4,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(6,0),(5,2),none⟩),
  ([⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(4,3),(3,4),none⟩),
  ([⟨(2,6),(2,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(6,0),(5,2),none⟩),
  ([⟨(0,6),(0,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([],⟨(4,1),(4,3),none⟩),
  ([⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,7),(3,4),none⟩),
  ([⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(1,0),(2,2),none⟩),
  ([⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,4),(0,4),none⟩),
  ([⟨(0,6),(0,4),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(0,6),(0,5),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(1,6),(1,4),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(1,6),(1,5),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(1,7),(0,5),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(1,7),(2,5),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(1,7),(3,6),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(2,6),(2,4),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(2,6),(2,5),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(2,7),(3,6),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(2,7),(4,5),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(2,7),(5,4),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(2,7),(6,3),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(2,7),(7,2),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(3,4),(0,1),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(0,1),none⟩),
  ([⟨(3,4),(0,4),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(3,4),(1,2),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,1),(1,2),none⟩),
  ([⟨(3,4),(1,4),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(1,4),none⟩),
  ([⟨(3,4),(2,3),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(5,0),(2,3),none⟩),
  ([⟨(3,4),(2,4),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(3,4),(2,5),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(3,4),(3,1),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(4,0),(3,1),none⟩),
  ([⟨(3,4),(3,2),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(5,0),(3,2),none⟩),
  ([⟨(3,4),(3,3),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(6,0),(5,2),none⟩),
  ([⟨(3,4),(3,5),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(3,4),(3,6),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(3,4),(3,7),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(3,4),(4,3),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(4,3),none⟩),
  ([⟨(3,4),(4,4),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(5,0),(4,1),none⟩),
  ([⟨(3,4),(4,5),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(5,0),(4,1),none⟩),
  ([⟨(3,4),(5,2),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(6,0),(5,2),none⟩),
  ([⟨(3,4),(5,4),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,1),(3,3),none⟩),
  ([⟨(3,4),(6,1),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(5,0),(6,1),none⟩),
  ([⟨(3,4),(6,4),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(5,0),(2,3),none⟩),
  ([⟨(3,4),(7,4),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(3,0),(7,4),none⟩),
  ([⟨(4,6),(4,4),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(4,6),(4,5),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(4,7),(3,6),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(4,7),(3,7),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(5,6),(5,4),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(5,6),(5,5),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(6,6),(6,4),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(6,6),(6,5),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(6,7),(5,5),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(6,7),(7,5),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(7,6),(7,4),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩),
  ([⟨(7,6),(7,5),none⟩,⟨(1,0),(2,2),none⟩,⟨(3,7),(3,4),none⟩,⟨(4,3),(3,4),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,1),(4,3),none⟩],⟨(2,2),(3,4),none⟩)]

private def samePath : List Move → List Move → Bool
  | [],[] => true
  | a::xs,b::ys => decide (a.src = b.src ∧ a.dst = b.dst ∧ a.promotion = b.promotion) && samePath xs ys
  | _,_ => false

def selected (path : List Move) : Option Move := (book.find? (fun row => samePath row.1 path)).map Prod.snd

def tailWith (cache : ChessCachedSearch.Cache) (c : Color) (g : Game) :=
  ChessCachedSearch.evaluate cache c (ChessFiniteHorizon.horizon g + 1) g

theorem tail_iff (cache : ChessCachedSearch.Cache) {c : Color} {g : Game} (past : Past g) : tailWith cache c g = true ↔ Safe c g := by
  rw [tailWith,ChessCachedSearch.evaluate_eq _ _ _ _ past]
  exact full_iff past

def solveWith (cache : ChessCachedSearch.Cache) (c : Color) : Nat → List Move → Game → Bool
  | 0,_,g => tailWith cache c g
  | n+1,path,g =>
    if g.pos.turn = c then
      match selected path with
      | none => tailWith cache c g
      | some m => decide (Legal g.pos m) && solveWith cache c n (m::path) (g.next m)
    else if existsLegal g.pos (fun _ => true) then
      everyLegal g.pos (fun m => solveWith cache c n (m::path) (g.next m))
    else tailWith cache c g

theorem fold {c g} (h : Step c (Safe c) g) : Safe c g := by
  cases h with
  | ended e ok => exact .ended e ok
  | claim l t a => exact .claim l t a (draw_ok c)
  | move m l t hm p => exact .move m l t hm p
  | reply l t all => exact .reply l t (fun _ => draw_ok c) all

theorem soundWith (cache : ChessCachedSearch.Cache) (c : Color) (n : Nat) (path : List Move) (g : Game) (past : Past g)
    (passed : solveWith cache c n path g = true) : Safe c g := by
  induction n generalizing path g with
  | zero => exact (tail_iff cache past).mp passed
  | succ n ih =>
    rw [solveWith] at passed
    split at passed
    · rename_i turn
      split at passed
      · exact (tail_iff cache past).mp passed
      · rename_i m _
        obtain ⟨l,sub⟩ := Bool.and_eq_true_iff.mp passed
        have legal := of_decide_eq_true l
        exact fold (Step.pick turn legal (ih _ _ (past_next past legal) sub))
    · rename_i turn
      split at passed
      · rename_i has
        obtain ⟨m,legal,_⟩ := exists_spec.mp has
        exact fold (Step.cover turn legal (fun r hr => ih _ _ (past_next past hr) (every_spec.mp passed r hr)))
      · exact (tail_iff cache past).mp passed

abbrev solve := solveWith ChessMasterCornerCache.cache

theorem sound (c : Color) (n : Nat) (path : List Move) (g : Game) (past : Past g)
    (passed : solve c n path g = true) : Safe c g :=
  soundWith ChessMasterCornerCache.cache c n path g past passed

theorem both (passed : (solve .white 7 [] initial && solve .black 7 [] initial) = true) :
    type_of% @OMA.S_wp_first_move_advantage_in_chess.main :=
  ⟨sound _ _ _ _ initial_past (Bool.and_eq_true_iff.mp passed).1,
   sound _ _ _ _ initial_past (Bool.and_eq_true_iff.mp passed).2⟩
#print axioms both
end ChessMasterRoot
