import ChessMasterBishopBranch

namespace ChessBishopMaterial
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessMasterBishopBranch
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def points : Kind → Nat
  | .queen => 9
  | .rook => 5
  | .bishop | .knight => 3
  | .pawn => 1
  | .king => 0

def material (c : Color) (p : Position) := (squares.map fun s => match p.board s with
  | none => 0
  | some piece => if piece.color = c then points piece.kind else 0).sum

structure Row where
  black : Move
  white : Move
  margin : Nat
  replies : List Move

def before (r : Row) := play afterBishop.pos r.black
def captured (r : Row) := play (before r) r.white
def keeps (r : Row) (m : Move) :=
  let p := play (captured r) m
  material .black p + r.margin ≤ material .white p

def valid (r : Row) := unobserved.contains r.black && decide (Legal afterBishop.pos r.black) &&
  decide (Legal (before r) r.white) &&
  ChessSparseCandidates.allLegal (captured r) (fun m => r.replies.contains m) &&
  r.replies.all (fun m => decide (material .black (play (captured r) m) + r.margin ≤ material .white (play (captured r) m)))

theorem sound (r : Row) (ok : valid r = true) :
    r.black ∈ unobserved ∧ Legal afterBishop.pos r.black ∧ Legal (before r) r.white ∧
    ∀ m, Legal (captured r) m → keeps r m := by
  simp only [valid,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨unseen,a⟩,b⟩,covers⟩,every⟩ := ok
  refine ⟨unseen,a,b,?_⟩
  intro m legal
  unfold keeps
  exact of_decide_eq_true (List.all_eq_true.mp every m (List.contains_iff_mem.mp ((ChessSparseCandidates.allLegal_spec ..).mp covers m legal)))

def row0 : Row := ⟨⟨(4,7),(3,6),none⟩,⟨(2,3),(3,4),none⟩,3,[⟨(0,6),(0,4),none⟩, ⟨(0,6),(0,5),none⟩, ⟨(1,6),(1,4),none⟩, ⟨(1,6),(1,5),none⟩, ⟨(1,7),(0,5),none⟩, ⟨(1,7),(2,5),none⟩, ⟨(2,6),(2,4),none⟩, ⟨(2,6),(2,5),none⟩, ⟨(3,6),(3,5),none⟩, ⟨(3,6),(4,7),none⟩, ⟨(3,7),(4,7),none⟩, ⟨(4,6),(4,4),none⟩, ⟨(4,6),(4,5),none⟩, ⟨(5,6),(5,4),none⟩, ⟨(5,6),(5,5),none⟩, ⟨(6,6),(6,4),none⟩, ⟨(6,6),(6,5),none⟩, ⟨(7,6),(7,4),none⟩, ⟨(7,6),(7,5),none⟩, ⟨(7,7),(6,7),none⟩]⟩
private theorem check0 : valid row0 = true := by decide +kernel
def row1 : Row := ⟨⟨(2,7),(3,6),none⟩,⟨(2,3),(3,4),none⟩,3,[⟨(0,6),(0,4),none⟩, ⟨(0,6),(0,5),none⟩, ⟨(1,6),(1,4),none⟩, ⟨(1,6),(1,5),none⟩, ⟨(1,7),(0,5),none⟩, ⟨(1,7),(2,5),none⟩, ⟨(2,6),(2,4),none⟩, ⟨(2,6),(2,5),none⟩, ⟨(3,6),(0,3),none⟩, ⟨(3,6),(1,4),none⟩, ⟨(3,6),(2,5),none⟩, ⟨(3,6),(2,7),none⟩, ⟨(3,6),(4,5),none⟩, ⟨(3,6),(5,4),none⟩, ⟨(3,6),(6,3),none⟩, ⟨(3,6),(7,2),none⟩, ⟨(3,7),(2,7),none⟩, ⟨(4,6),(4,4),none⟩, ⟨(4,6),(4,5),none⟩, ⟨(5,6),(5,4),none⟩, ⟨(5,6),(5,5),none⟩, ⟨(6,6),(6,4),none⟩, ⟨(6,6),(6,5),none⟩, ⟨(7,6),(7,4),none⟩, ⟨(7,6),(7,5),none⟩, ⟨(7,7),(6,7),none⟩]⟩
private theorem check1 : valid row1 = true := by decide +kernel
def row2 : Row := ⟨⟨(1,7),(3,6),none⟩,⟨(2,3),(3,4),none⟩,3,[⟨(0,6),(0,4),none⟩, ⟨(0,6),(0,5),none⟩, ⟨(0,7),(1,7),none⟩, ⟨(1,6),(1,4),none⟩, ⟨(1,6),(1,5),none⟩, ⟨(2,6),(2,4),none⟩, ⟨(2,6),(2,5),none⟩, ⟨(3,6),(1,5),none⟩, ⟨(3,6),(1,7),none⟩, ⟨(3,6),(2,4),none⟩, ⟨(3,6),(4,4),none⟩, ⟨(3,6),(5,5),none⟩, ⟨(4,6),(4,4),none⟩, ⟨(4,6),(4,5),none⟩, ⟨(5,6),(5,4),none⟩, ⟨(5,6),(5,5),none⟩, ⟨(6,6),(6,4),none⟩, ⟨(6,6),(6,5),none⟩, ⟨(7,6),(7,4),none⟩, ⟨(7,6),(7,5),none⟩, ⟨(7,7),(6,7),none⟩]⟩
private theorem check2 : valid row2 = true := by decide +kernel
def row3 : Row := ⟨⟨(3,4),(4,2),none⟩,⟨(5,1),(4,2),none⟩,2,[⟨(0,6),(0,4),none⟩, ⟨(0,6),(0,5),none⟩, ⟨(1,6),(1,4),none⟩, ⟨(1,6),(1,5),none⟩, ⟨(1,7),(0,5),none⟩, ⟨(1,7),(2,5),none⟩, ⟨(1,7),(3,6),none⟩, ⟨(2,6),(2,4),none⟩, ⟨(2,6),(2,5),none⟩, ⟨(2,7),(3,6),none⟩, ⟨(2,7),(4,5),none⟩, ⟨(2,7),(5,4),none⟩, ⟨(2,7),(6,3),none⟩, ⟨(2,7),(7,2),none⟩, ⟨(3,7),(3,1),none⟩, ⟨(3,7),(3,2),none⟩, ⟨(3,7),(3,3),none⟩, ⟨(3,7),(3,4),none⟩, ⟨(3,7),(3,5),none⟩, ⟨(3,7),(3,6),none⟩, ⟨(4,6),(4,4),none⟩, ⟨(4,6),(4,5),none⟩, ⟨(4,7),(3,6),none⟩, ⟨(5,6),(5,4),none⟩, ⟨(5,6),(5,5),none⟩, ⟨(6,6),(6,4),none⟩, ⟨(6,6),(6,5),none⟩, ⟨(7,6),(7,4),none⟩, ⟨(7,6),(7,5),none⟩, ⟨(7,7),(6,7),none⟩]⟩
private theorem check3 : valid row3 = true := by decide +kernel
def rows := [row0, row1, row2, row3]
theorem fourReplies (r : Row) (mem : r ∈ rows) : r.black ∈ unobserved ∧ Legal afterBishop.pos r.black ∧ Legal (before r) r.white ∧ ∀ m, Legal (captured r) m → keeps r m := by
  apply sound
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

#print axioms fourReplies
end ChessBishopMaterial
