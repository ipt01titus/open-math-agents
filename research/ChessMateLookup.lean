import ChessMateDag
import ChessClockRepetition
import ChessPerpetualCache

namespace ChessMateLookup
open OMA.S_wp_first_move_advantage_in_chess ChessMateDag ChessBoundedSearch
open ChessHistoryDominance

/-- History may add draws to a freshly won position, preserving nonloss. -/
theorem any_history {n : Nat} {p : Position} (short : n < 100) (mate : Good n p) (g : Game)
    (board : g.pos = p) : Guarantees .white (nonloss .white) g := by
  obtain rfl := board
  have attack := ChessClockSearch.sound (mate 0 (by omega))
  have win := ChessClockRepetition.fresh_win .black _ attack
  apply (dominates_fresh g).nonloss
  apply ChessDrawSearch.goal_mono win
  rintro o rfl
  simp [nonloss,winOf,Color.other]

structure Entry where
  pos : Position
  safe : Guarantees .white (nonloss .white) (fresh pos)

def entry (p : Position) (n : Nat) (short : n < 100) (win : Good n p) : Entry :=
  ⟨p,any_history short win (fresh p) rfl⟩

/-- Internal decisions accelerate lookup. Only a complete position comparison
at a certified leaf may mark a position safe. -/
inductive Index where
  | leaf (e : Entry)
  | alternatives (left right : Index)
  | split (square : Square) (piece : Option Piece) (yes no : Index)

def hit (p : Position) : Index → Bool
  | .leaf e => ChessSafetyGraph.posEq p e.pos
  | .alternatives a b => hit p a || hit p b
  | .split s pc yes no => if p.board s = pc then hit p yes else hit p no

theorem hit_sound {p : Position} (t : Index) (found : hit p t = true) :
    Guarantees .white (nonloss .white) (fresh p) := by
  induction t with
  | leaf e => exact (ChessSafetyGraph.posEq_sound found) ▸ e.safe
  | alternatives a b ha hb => exact (Bool.or_eq_true_iff.mp found).elim ha hb
  | split s pc y n hy hn =>
    rw [hit] at found
    split at found
    · exact hy found
    · exact hn found

def cumulative (index : Index) : ChessCachedSearch.Cache where
  hit c p := (decide (c = .white) && hit p index) || ChessPerpetualCache.hit c p
  sound c p h := by
    rcases Bool.or_eq_true_iff.mp h with win | draw
    · obtain ⟨w,ok⟩ := Bool.and_eq_true_iff.mp win
      obtain rfl := of_decide_eq_true w
      exact hit_sound _ ok
    · exact ChessPerpetualCache.cache.sound _ _ draw

#print axioms any_history
#print axioms hit_sound
end ChessMateLookup
