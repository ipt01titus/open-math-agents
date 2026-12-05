import ChessTabCyclicData
namespace ChessTabCyclic
open OMA.S_wp_first_move_advantage_in_chess ChessCyclicRows ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private theorem block1600 : ((List.range 10).map (1600 + ·)).all test = true := by decide +kernel
private theorem block1610 : ((List.range 10).map (1610 + ·)).all test = true := by decide +kernel
private theorem block1620 : ((List.range 10).map (1620 + ·)).all test = true := by decide +kernel
private theorem block1630 : ((List.range 10).map (1630 + ·)).all test = true := by decide +kernel
private theorem block1640 : ((List.range 10).map (1640 + ·)).all test = true := by decide +kernel
private theorem block1650 : ((List.range 10).map (1650 + ·)).all test = true := by decide +kernel
private theorem block1660 : ((List.range 7).map (1660 + ·)).all test = true := by decide +kernel
theorem interval1600 (i : Nat) (lo : 1600 ≤ i) (hi : i < 1667) : test i = true := by
  by_cases b1600 : i < 1610
  · apply List.all_eq_true.mp block1600
    exact List.mem_map.mpr ⟨i-1600,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1610 : i < 1620
  · apply List.all_eq_true.mp block1610
    exact List.mem_map.mpr ⟨i-1610,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1620 : i < 1630
  · apply List.all_eq_true.mp block1620
    exact List.mem_map.mpr ⟨i-1620,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1630 : i < 1640
  · apply List.all_eq_true.mp block1630
    exact List.mem_map.mpr ⟨i-1630,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1640 : i < 1650
  · apply List.all_eq_true.mp block1640
    exact List.mem_map.mpr ⟨i-1640,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1650 : i < 1660
  · apply List.all_eq_true.mp block1650
    exact List.mem_map.mpr ⟨i-1650,List.mem_range.mpr (by omega),by omega⟩
  apply List.all_eq_true.mp block1660
  exact List.mem_map.mpr ⟨i-1660,List.mem_range.mpr (by omega),by omega⟩
end ChessTabCyclic
