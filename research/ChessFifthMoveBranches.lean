import ChessCheckingMate
import ChessGuardedLine

namespace ChessFifthMoveBranches
open OMA.S_wp_first_move_advantage_in_chess ChessCheckingMate ChessMoveDecisions ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-! All replies to 5.Nxd2 in the real line beginning 1.e4 d5 2.exd5 Qxd5
3.g4 Bxg4 4.Qxg4 Qxd2+ 5.Nxd2. -/

abbrev position := ChessPawnRoomLine.p9
abbrev game := ChessPawnRoomLine.g9

instance : DecidableEq Move := fun m n =>
  decidable_of_iff (m.src = n.src ∧ m.dst = n.dst ∧ m.promotion = n.promotion)
    ⟨fun h => by cases m; cases n; simp_all, fun h => h ▸ ⟨rfl,rfl,rfl⟩⟩

theorem covers {p : Position} {ms : List Move}
    (ok : ChessSparseCandidates.allLegal p (fun m => decide (m ∈ ms)) = true)
    {m : Move} (hm : Legal p m) : m ∈ ms :=
  of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp ok m hm)

def a7a5 : Move := ⟨(0,6),(0,4),none⟩
def a7a6 : Move := ⟨(0,6),(0,5),none⟩
def b7b5 : Move := ⟨(1,6),(1,4),none⟩
def b7b6 : Move := ⟨(1,6),(1,5),none⟩
def b8a6 : Move := ⟨(1,7),(0,5),none⟩
def b8c6 : Move := ⟨(1,7),(2,5),none⟩
def b8d7 : Move := ⟨(1,7),(3,6),none⟩
def c7c5 : Move := ⟨(2,6),(2,4),none⟩
def c7c6 : Move := ⟨(2,6),(2,5),none⟩
def e7e5 : Move := ⟨(4,6),(4,4),none⟩
def e7e6 : Move := ⟨(4,6),(4,5),none⟩
def e8d8 : Move := ⟨(4,7),(3,7),none⟩
def f7f5 : Move := ⟨(5,6),(5,4),none⟩
def f7f6 : Move := ⟨(5,6),(5,5),none⟩
def g7g5 : Move := ⟨(6,6),(6,4),none⟩
def g7g6 : Move := ⟨(6,6),(6,5),none⟩
def g8f6 : Move := ⟨(6,7),(5,5),none⟩
def g8h6 : Move := ⟨(6,7),(7,5),none⟩
def h7h5 : Move := ⟨(7,6),(7,4),none⟩
def h7h6 : Move := ⟨(7,6),(7,5),none⟩

def allReplies : List Move := [a7a5,a7a6,b7b5,b7b6,b8a6,b8c6,b8d7,c7c5,c7c6,e7e5,e7e6,e8d8,f7f5,f7f6,g7g5,g7g6,g8f6,g8h6,h7h5,h7h6]

theorem legal_iff (m : Move) : Legal position m ↔ m ∈ allReplies := by
  constructor
  · exact covers (by decide)
  · intro hm
    have ok : allReplies.all (fun a => decide (Legal position a)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp ok m hm)

theorem twenty_replies : allReplies.length = 20 ∧ allReplies.Nodup := by decide

end ChessFifthMoveBranches
