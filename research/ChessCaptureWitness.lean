import ChessCleanCapture
import ChessE5Line

namespace ChessCaptureWitness
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessCleanCapture

structure Row where
  reply : Move
  before : Position
  take : Move
  after : Position

def verifies (q : Position) (row : Row) :=
  !officer (q.board row.reply.dst) &&
  ChessSafetyGraph.posEq (play q row.reply) row.before &&
  target (row.before.board row.take.dst) &&
  decide (Legal row.before row.take) &&
  ChessSafetyGraph.posEq (play row.before row.take) row.after &&
  ChessSparseCandidates.allLegal row.after
    (fun r => decide (r.dst ≠ row.take.dst) && !officer (row.after.board r.dst))

theorem row_sound {q : Position} {row : Row} (yes : verifies q row = true) :
    officer (q.board row.reply.dst) = false ∧ ∃ a, Clean (play q row.reply) a := by
  simp only [verifies,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at yes
  obtain ⟨⟨⟨⟨⟨safe,before⟩,target⟩,legal⟩,after⟩,answers⟩ := yes
  refine ⟨safe,row.take,?_⟩
  rw [ChessSafetyGraph.posEq_sound before]
  refine ⟨legal,target,?_⟩
  rw [ChessSafetyGraph.posEq_sound after]
  intro m hm
  have res := (ChessSparseCandidates.allLegal_spec ..).mp answers m hm
  simpa only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] using res

theorem witnessed {p q : Position} {a sample : Move} (rows : List Row)
    (legal : Legal p a) (board : play p a = q) (nonempty : Legal q sample)
    (all : ChessSparseCandidates.allLegal q (fun m => decide (m ∈ rows.map Row.reply)) = true)
    (ok : rows.all (verifies q) = true) : InTwo p := by
  refine Or.inr ⟨a,legal,board ▸ ⟨sample,nonempty⟩,?_⟩
  rw [board]
  intro r hr
  have mem := ChessFifthMoveBranches.covers all hr
  obtain ⟨row,inside,rfl⟩ := List.mem_map.mp mem
  exact row_sound (List.all_eq_true.mp ok row inside)

#print axioms witnessed
end ChessCaptureWitness
