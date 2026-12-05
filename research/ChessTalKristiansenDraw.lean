import ChessTalKristiansenGame
import ChessRepetitionClock

namespace ChessTalKristiansen
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

def escort : Move := ⟨(6,7),(7,6),none⟩
theorem onlyMove (m : Move) (l : Legal g59.pos m) : m = escort := by
  have ok : ChessSparseCandidates.allLegal g59.pos (fun a => decide (a = escort)) = true := by decide +kernel
  exact of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp ok m l)
theorem landing : g59.next escort = g60 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
theorem white58 : Guarantees .white (fun o => o = .draw) g58 := by
  apply force_claim (g := g58) (c := .white) (m := ⟨(5,4),(4,5),none⟩) rfl (by decide); exact .inr (.inr ⟨⟨(5,4),(4,5),none⟩,by decide,.inl (by decide +kernel)⟩)
theorem black59 : Guarantees .black (fun o => o = .draw) g59 := force_claim (m := escort) rfl (by decide) (.inl (by decide +kernel))
theorem white60 : Guarantees .white (fun o => o = .draw) g60 := force_claim (m := ⟨(6,5),(7,7),none⟩) rfl (by decide) (.inl (by decide +kernel))
theorem both59 : Guarantees .white (fun o => o = .draw) g59 ∧ Guarantees .black (fun o => o = .draw) g59 := by
  refine ⟨?_,black59⟩
  by_cases done : ∃ o, Ended g59 o
  · obtain ⟨o,fin⟩ := done
    apply Guarantees.ended fin
    rcases fin with ⟨mate,_⟩ | ⟨_,rfl,_⟩
    · exact (mate.2 ⟨escort,by decide⟩).elim
    · rfl
  · apply Guarantees.reply (c := .white) (goal := fun o => o = .draw) (fun o ho => done ⟨o,ho⟩) (by decide) (fun _ => rfl)
    intro m hm; rw [onlyMove m hm,landing]; exact white60
#print axioms white58
#print axioms onlyMove
#print axioms both59
end ChessTalKristiansen
