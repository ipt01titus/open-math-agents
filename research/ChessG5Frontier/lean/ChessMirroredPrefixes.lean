import ChessDecisivePrefixes
import ChessRankOutcome
namespace ChessMirroredPrefixes
open OMA.S_wp_first_move_advantage_in_chess ChessPawnRepairs ChessRestart ChessMoveDecisions
open ChessDecisivePrefixes ChessBoundedSearch

structure Prefix where
  first : Opening
  file : File
  second : Move
  deriving DecidableEq
def before (p : Prefix) := cell p.first (d p.file)
def game (p : Prefix) := (before p).next p.second
structure Example where
  left : Prefix
  right : Prefix
  reply : Move

def check (e : Example) : Bool :=
  decide (Legal (before e.left).pos e.left.second ∧ (game e.left).clock = 0 ∧
          Legal (before e.right).pos e.right.second ∧ Legal (game e.right).pos e.reply ∧
          ((game e.right).next e.reply).clock = 0) &&
    ChessSafetyGraph.posEq ((game e.right).next e.reply).pos (ChessRankSwap.pos (game e.left).pos)

private theorem past (p : Prefix) : ChessIrreversible.Past (before p) :=
  ChessIrreversible.past_next (ChessIrreversible.past_next ChessIrreversible.initial_past (legal p.first (d p.file)).1)
    (legal p.first (d p.file)).2

theorem transfer {e : Example} (h : check e = true) (safe : Safe .white (game e.left)) : Safe .black (game e.right) := by
  obtain ⟨legs,matchpos⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ll,lz,rl,reply,rz⟩ := of_decide_eq_true legs
  have clean : Safe .white ⟨(game e.left).pos,0,[]⟩ :=
    (ChessClockRoot.fresh .white _ 0).mpr ((ChessClockRoot.after_reset (past e.left) ll lz .white).mp safe)
  have mirrored : Safe .black ⟨ChessRankSwap.pos (game e.left).pos,0,[]⟩ :=
    (ChessRankSwap.freshSwap .white _ 0).mpr clean
  rw [← ChessSafetyGraph.posEq_sound matchpos] at mirrored
  have child : Safe .black ((game e.right).next e.reply) :=
    (ChessClockRoot.after_reset (ChessIrreversible.past_next (past e.right) rl) reply rz .black).mpr
      ((ChessClockRoot.fresh .black _ 0).mp mirrored)
  exact pick rfl reply child

theorem oneHolds {e : Example} (h : check e = true) : Safe .black (game e.left) ∨ Safe .black (game e.right) := by
  classical
  by_cases b : Safe .black (game e.left)
  · exact .inl b
  · have white := (ChessOutcomeDuality.win_iff (c := .black)).mpr b
    exact .inr (transfer h (ChessDrawSearch.goal_mono white (by rintro o rfl; simp [nonloss,winOf,Color.other])))

def scandinavian : Example :=
  ⟨⟨11,3,⟨(4,3),(3,4),none⟩⟩,⟨8,4,⟨(3,2),(3,3),none⟩⟩,⟨(4,4),(3,3),none⟩⟩

theorem scandinavianOrSlow : Safe .black (game scandinavian.left) ∨ Safe .black (game scandinavian.right) :=
  oneHolds (by decide +kernel : check scandinavian = true)

#print axioms transfer
#print axioms scandinavianOrSlow
end ChessMirroredPrefixes
