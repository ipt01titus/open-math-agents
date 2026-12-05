import ChessTalFrontier
namespace ChessTalReturns
open OMA.S_wp_first_move_advantage_in_chess ChessTalFrontier ChessTalTacticHistory ChessTalKristiansen ChessMoveDecisions ChessExecutable ChessSafetyGraph ChessHistoryDominance ChessRestart
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def loops : List Triple := [(⟨(5,4),(5,6),none⟩,⟨(6,7),(7,6),none⟩,⟨(5,6),(5,4),none⟩),(⟨(6,0),(7,0),none⟩,⟨(3,3),(5,5),none⟩,⟨(7,0),(6,0),none⟩),(⟨(6,2),(4,3),none⟩,⟨(3,4),(5,3),none⟩,⟨(4,3),(6,2),none⟩),(⟨(6,2),(5,0),none⟩,⟨(3,3),(5,5),none⟩,⟨(5,0),(6,2),none⟩)]
private theorem loop0 : Legal (state ⟨(5,4),(5,6),none⟩ ⟨(6,7),(7,6),none⟩ ⟨(5,6),(5,4),none⟩).pos ⟨(7,6),(6,7),none⟩ ∧ Dominates ((state ⟨(5,4),(5,6),none⟩ ⟨(6,7),(7,6),none⟩ ⟨(5,6),(5,4),none⟩).next ⟨(7,6),(6,7),none⟩) g58 := by
  refine ⟨by decide, richer (posEq_sound (by decide +kernel)) (by decide) ?_⟩
  exact List.Sublist.cons _ (.cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
private theorem loop1 : Legal (state ⟨(6,0),(7,0),none⟩ ⟨(3,3),(5,5),none⟩ ⟨(7,0),(6,0),none⟩).pos ⟨(5,5),(3,3),none⟩ ∧ Dominates ((state ⟨(6,0),(7,0),none⟩ ⟨(3,3),(5,5),none⟩ ⟨(7,0),(6,0),none⟩).next ⟨(5,5),(3,3),none⟩) g58 := by
  refine ⟨by decide, richer (posEq_sound (by decide +kernel)) (by decide) ?_⟩
  exact List.Sublist.cons _ (.cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
private theorem loop2 : Legal (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(4,3),(6,2),none⟩).pos ⟨(5,3),(3,4),none⟩ ∧ Dominates ((state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(4,3),(6,2),none⟩).next ⟨(5,3),(3,4),none⟩) g58 := by
  refine ⟨by decide, richer (posEq_sound (by decide +kernel)) (by decide) ?_⟩
  exact List.Sublist.cons _ (.cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
private theorem loop3 : Legal (state ⟨(6,2),(5,0),none⟩ ⟨(3,3),(5,5),none⟩ ⟨(5,0),(6,2),none⟩).pos ⟨(5,5),(3,3),none⟩ ∧ Dominates ((state ⟨(6,2),(5,0),none⟩ ⟨(3,3),(5,5),none⟩ ⟨(5,0),(6,2),none⟩).next ⟨(5,5),(3,3),none⟩) g58 := by
  refine ⟨by decide, richer (posEq_sound (by decide +kernel)) (by decide) ?_⟩
  exact List.Sublist.cons _ (.cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
theorem back (t : Triple) (mem : t ∈ loops) : ∃ a, Legal (state t.1 t.2.1 t.2.2).pos a ∧ Dominates ((state t.1 t.2.1 t.2.2).next a) g58 := by
  simp only [loops,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ⟨⟨(7,6),(6,7),none⟩,loop0⟩
  · exact ⟨⟨(5,5),(3,3),none⟩,loop1⟩
  · exact ⟨⟨(5,3),(3,4),none⟩,loop2⟩
  · exact ⟨⟨(5,5),(3,3),none⟩,loop3⟩
def captures : List Move := [⟨(5,4),(2,7),none⟩,⟨(5,4),(5,7),none⟩]

def pending (r : Row) := if captures.contains r.first then [] else
  r.rest.filter (fun m => !loops.contains (r.first,r.response,m))
theorem count : (rows.map (fun r => (pending r).length)).sum = 360 ∧ loops.Nodup ∧ loops.length = 4 := by decide +kernel
#print axioms back
#print axioms count
end ChessTalReturns
