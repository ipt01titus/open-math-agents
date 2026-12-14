import ChessTradeBarrier60
import ChessTradeBarrier61
import ChessTradeBarrier62

namespace ChessTrade
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates ChessGenevaCover
set_option maxHeartbeats 80000000
set_option maxRecDepth 24000

theorem certificate (r : Move) (l : Legal trade.pos r) :
    barrierTest r (trade.next r).pos = true := by
  have hr := (recaptures r).mp l
  simp only [captures,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact check62
  · exact check61
  · exact check60

theorem alwaysLegal (r : Move) (l : Legal trade.pos r) :
    Legal (trade.next r).pos d3 ∧
    ∀ m, Legal (play (trade.next r).pos d3) m →
      Legal (play (play (trade.next r).pos d3) m) bishop := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (certificate r l)
  refine ⟨of_decide_eq_true a,?_⟩
  intro m lm
  have h := (allLegal_spec ..).mp b m lm
  simp only [lm,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.2

/-- Even comparing the positions at different stages (after either Black move)
    cannot create a common board with the correct rights. -/
theorem noCommon {p q s : Position} (a : After kingTake p) (b : After bishopTake q)
    (c : After knightTake s) : ¬ (Same p q ∧ Same p s) := by
  rintro ⟨pq,ps⟩
  have kb : bishopTake ≠ kingTake := by decide +kernel
  have kn : knightTake ≠ kingTake := by decide +kernel
  have bn : bishopTake ≠ knightTake := by decide +kernel
  have h : p.castleShort .black = false := by simpa [flag] using forcedFlag check60 a
  have hb := forcedFlag check61 b
  have hn := forcedFlag check62 c
  have hq : q.castleShort .black = false := by rw [← pq.2.2.1,h]
  have hs : s.castleShort .black = false := by rw [← ps.2.2.1,h]
  have no : q.board (5,7) ≠ some ⟨.black,.bishop⟩ := by
    simpa [flag,kb,bn,hq] using hb
  have yes : s.board (5,7) = some ⟨.black,.bishop⟩ := by
    simpa [flag,kn,hs] using hn
  exact no (by rw [← pq.1,ps.1,yes])

#print axioms alwaysLegal
#print axioms noCommon
end ChessTrade
