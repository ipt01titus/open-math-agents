import ChessQuickPositive1
import ChessQuickPositive2
import ChessQuickPositive3
import ChessQuickPositive4
import ChessQuickPositive5
import ChessQuickPositive6
import ChessCleanDefense1
import ChessCleanDefense2
import ChessCleanDefense3
import ChessCleanDefense4
import ChessCleanDefense5
import ChessCleanDefense6
import ChessCleanDefense7
import ChessE5Alternatives

namespace ChessCleanCases
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessCleanCapture ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem deny_nd : ¬ InTwo nd := by
  apply deny direct_nd
  intro m hm
  have mem := ChessFifthMoveBranches.covers (ms := [⟨(1,4),(1,7),none⟩,⟨(1,4),(3,6),none⟩,⟨(1,4),(1,6),none⟩,⟨(1,4),(2,5),none⟩,⟨(1,4),(1,5),none⟩,⟨(1,4),(0,5),none⟩,⟨(1,4),(4,4),none⟩,⟨(1,4),(3,4),none⟩,⟨(1,4),(2,4),none⟩,⟨(1,4),(0,4),none⟩,⟨(1,4),(2,3),none⟩,⟨(1,4),(1,3),none⟩,⟨(1,4),(0,3),none⟩,⟨(1,4),(3,2),none⟩,⟨(1,4),(1,2),none⟩,⟨(1,4),(4,1),none⟩,⟨(3,1),(4,3),none⟩,⟨(3,1),(2,3),none⟩,⟨(3,1),(5,2),none⟩,⟨(3,1),(1,2),none⟩,⟨(3,1),(1,0),none⟩,⟨(6,0),(7,2),none⟩,⟨(6,0),(5,2),none⟩,⟨(6,0),(4,1),none⟩,⟨(5,0),(2,3),none⟩,⟨(5,0),(7,2),none⟩,⟨(5,0),(3,2),none⟩,⟨(5,0),(6,1),none⟩,⟨(5,0),(4,1),none⟩,⟨(4,0),(4,1),none⟩,⟨(4,0),(3,0),none⟩,⟨(0,0),(1,0),none⟩,⟨(7,1),(7,2),none⟩,⟨(5,1),(5,2),none⟩,⟨(2,1),(2,2),none⟩,⟨(1,1),(1,2),none⟩,⟨(0,1),(0,2),none⟩,⟨(7,1),(7,3),none⟩,⟨(5,1),(5,3),none⟩,⟨(2,1),(2,3),none⟩,⟨(1,1),(1,3),none⟩,⟨(0,1),(0,3),none⟩]) (by decide) hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact deny_b5b8
  · exact deny_b5d7
  · exact deny_b5b7
  · exact deny_b5c6
  · exact deny_b5b6
  · exact deny_b5a6
  · exact deny_b5e5
  · exact deny_b5d5
  · exact deny_b5c5
  · exact deny_b5a5
  · exact deny_b5c4
  · exact deny_b5b4
  · exact deny_b5a4
  · exact deny_b5d3
  · exact deny_b5b3
  · exact deny_b5e2
  · exact deny_d2e4
  · exact deny_d2c4
  · exact deny_d2f3
  · exact deny_d2b3
  · exact deny_d2b1
  · exact deny_g1h3
  · exact deny_g1f3
  · exact deny_g1e2
  · exact deny_f1c4
  · exact deny_f1h3
  · exact deny_f1d3
  · exact deny_f1g2
  · exact deny_f1e2
  · exact deny_e1e2
  · exact deny_e1d1
  · exact deny_a1b1
  · exact deny_h2h3
  · exact deny_f2f3
  · exact deny_c2c3
  · exact deny_b2b3
  · exact deny_a2a3
  · exact deny_h2h4
  · exact deny_f2f4
  · exact deny_c2c4
  · exact deny_b2b4
  · exact deny_a2a4
/-- Complete classification for the 24 legal Black replies to 8.Qb5. -/
theorem classification (b : Move) (hb : Legal p15 b) : InTwo (play p15 b) ↔ b ≠ ⟨(1,7),(3,6),none⟩ := by
  constructor
  · rintro yes rfl
    exact deny_nd (position_nd ▸ yes)
  · intro different
    have mem := ChessFifthMoveBranches.covers (ms := [⟨(6,7),(4,6),none⟩,⟨(6,7),(7,5),none⟩,⟨(6,7),(5,5),none⟩,⟨(5,7),(4,6),none⟩,⟨(5,7),(3,5),none⟩,⟨(5,7),(2,4),none⟩,⟨(5,7),(1,3),none⟩,⟨(5,7),(0,2),none⟩,⟨(3,7),(2,7),none⟩,⟨(3,7),(4,6),none⟩,⟨(1,7),(2,5),none⟩,⟨(1,7),(0,5),none⟩,⟨(7,6),(7,5),none⟩,⟨(6,6),(6,5),none⟩,⟨(5,6),(5,5),none⟩,⟨(2,6),(2,5),none⟩,⟨(0,6),(0,5),none⟩,⟨(4,4),(4,3),none⟩,⟨(7,6),(7,4),none⟩,⟨(6,6),(6,4),none⟩,⟨(5,6),(5,4),none⟩,⟨(2,6),(2,4),none⟩,⟨(0,6),(0,4),none⟩,⟨(1,7),(3,6),none⟩]) (by decide) hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact clean_g8e7
    · exact clean_g8h6
    · exact clean_g8f6
    · exact clean_f8e7
    · exact clean_f8d6
    · exact clean_f8c5
    · exact clean_f8b4
    · exact clean_f8a3
    · exact clean_d8c8
    · exact clean_d8e7
    · exact clean_b8c6
    · exact clean_b8a6
    · exact clean_h7h6
    · exact clean_g7g6
    · exact clean_f7f6
    · exact clean_c7c6
    · exact clean_a7a6
    · exact clean_e5e4
    · exact clean_h7h5
    · exact clean_g7g5
    · exact clean_f7f5
    · exact clean_c7c5
    · exact clean_a7a5
    · exact (different rfl).elim
#print axioms classification
end ChessCleanCases
