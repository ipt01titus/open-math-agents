import ChessTabCyclicBlock0
import ChessTabCyclicBlock160
import ChessTabCyclicBlock320
import ChessTabCyclicBlock480
import ChessTabCyclicBlock640
import ChessTabCyclicBlock800
import ChessTabCyclicBlock960
import ChessTabCyclicBlock1120
import ChessTabCyclicBlock1280
import ChessTabCyclicBlock1440
import ChessTabCyclicBlock1600
import ChessCornerSpareCache
namespace ChessTabCyclic
open OMA.S_wp_first_move_advantage_in_chess ChessCyclicRows ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
theorem allValid (i : Nat) (hi : i < size) : test i = true := by
  change i < 1667 at hi
  by_cases b0 : i < 160
  · exact interval0 i (by omega) b0
  by_cases b160 : i < 320
  · exact interval160 i (by omega) b160
  by_cases b320 : i < 480
  · exact interval320 i (by omega) b320
  by_cases b480 : i < 640
  · exact interval480 i (by omega) b480
  by_cases b640 : i < 800
  · exact interval640 i (by omega) b640
  by_cases b800 : i < 960
  · exact interval800 i (by omega) b800
  by_cases b960 : i < 1120
  · exact interval960 i (by omega) b960
  by_cases b1120 : i < 1280
  · exact interval1120 i (by omega) b1120
  by_cases b1280 : i < 1440
  · exact interval1280 i (by omega) b1280
  by_cases b1440 : i < 1600
  · exact interval1440 i (by omega) b1440
  exact interval1600 i (by omega) hi
theorem white {i : Nat} {g : Game} (bound : i < size) (same : g.pos = position i) : ChessRestart.Safe .white g :=
  ChessCyclicRows.sound allValid bound same
theorem white140 {g : Game} (p : g.pos = ChessMasterTab.p140) : ChessRestart.Safe .white g :=
  white (i := 1556) (by decide) (p.trans (ChessSafetyGraph.posEq_sound (by decide)))
theorem white141 {g : Game} (p : g.pos = ChessMasterTab.p141) : ChessRestart.Safe .white g :=
  white (i := 1554) (by decide) (p.trans (ChessSafetyGraph.posEq_sound (by decide)))
theorem white142 {g : Game} (p : g.pos = ChessMasterTab.p142) : ChessRestart.Safe .white g :=
  white (i := 1555) (by decide) (p.trans (ChessSafetyGraph.posEq_sound (by decide)))
theorem white143 {g : Game} (p : g.pos = ChessMasterTab.p143) : ChessRestart.Safe .white g :=
  white (i := 1560) (by decide) (p.trans (ChessSafetyGraph.posEq_sound (by decide)))
theorem white144 {g : Game} (p : g.pos = ChessMasterTab.p144) : ChessRestart.Safe .white g :=
  white (i := 1562) (by decide) (p.trans (ChessSafetyGraph.posEq_sound (by decide)))
theorem both {g : Game} (p : g.pos ∈ [ChessMasterTab.p140, ChessMasterTab.p141, ChessMasterTab.p142, ChessMasterTab.p143, ChessMasterTab.p144]) : ChessRestart.Safe .white g ∧ ChessRestart.Safe .black g := by
  refine ⟨?_,ChessCornerSpareCache.historicalBlack p⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with h|h|h|h|h
  · exact white140 h
  · exact white141 h
  · exact white142 h
  · exact white143 h
  · exact white144 h
#print axioms both
end ChessTabCyclic
