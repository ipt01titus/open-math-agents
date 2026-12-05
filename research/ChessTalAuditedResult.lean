import RunTalShortTrees
import ChessTalTwoCaptures
import ChessTalReturnPolicy

namespace ChessTalAuditedResult
open OMA.S_wp_first_move_advantage_in_chess ChessTalFrontier ChessTalShortAudit ChessTalTwoCaptures
open ChessTalTacticHistory ChessTalReturns ChessTalKristiansen ChessRestart ChessTacticalTree
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def path (s : Sample) : Triple := (s.x,s.b,s.a)
theorem coordinates : samples.map path = known := by decide +kernel

theorem shortWins (all : samples.all ChessTalShortAudit.test = true) :
    ∀ t ∈ known, ChessTalPolicyLogic.Won t := by
  intro t mem
  rw [← coordinates] at mem
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  exact ChessTalShortAudit.sound (List.all_eq_true.mp all s hs)

theorem thirty (small : samples.all ChessTalShortAudit.test = true)
    (f : Forced .black 17 boardF) (c : Forced .black 16 boardC) :
    (Safe .white g58 ∧ Safe .black g58) ↔ ∀ m ∈ remaining30, Safe .black (g58.next m) :=
  reduced (shortWins small) f c

theorem remainingReplies (small : samples.all ChessTalShortAudit.test = true)
    (f : Forced .black 17 boardF) (c : Forced .black 16 boardC)
    (todo : ∀ r ∈ rows, ∀ m ∈ pending r, Safe .black (state r.first r.response m)) :
    Safe .white g58 ∧ Safe .black g58 := by
  apply ChessTalReturnPolicy.sufficient (shortWins small) ?_ todo
  intro m hm
  simp only [captures,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact ChessDrawSearch.goal_mono (winC c) (by rintro _ rfl; intro h; cases h)
  · exact ChessDrawSearch.goal_mono (winF (shortWins small) f) (by rintro _ rfl; intro h; cases h)
#print axioms shortWins
#print axioms thirty
#print axioms remainingReplies
end ChessTalAuditedResult
