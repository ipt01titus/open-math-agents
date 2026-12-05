import ChessTabCyclicData
namespace ChessTabCyclic
open OMA.S_wp_first_move_advantage_in_chess ChessCyclicRows ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private theorem block960 : ((List.range 10).map (960 + ·)).all test = true := by decide +kernel
private theorem block970 : ((List.range 10).map (970 + ·)).all test = true := by decide +kernel
private theorem block980 : ((List.range 10).map (980 + ·)).all test = true := by decide +kernel
private theorem block990 : ((List.range 10).map (990 + ·)).all test = true := by decide +kernel
private theorem block1000 : ((List.range 10).map (1000 + ·)).all test = true := by decide +kernel
private theorem block1010 : ((List.range 10).map (1010 + ·)).all test = true := by decide +kernel
private theorem block1020 : ((List.range 10).map (1020 + ·)).all test = true := by decide +kernel
private theorem block1030 : ((List.range 10).map (1030 + ·)).all test = true := by decide +kernel
private theorem block1040 : ((List.range 10).map (1040 + ·)).all test = true := by decide +kernel
private theorem block1050 : ((List.range 10).map (1050 + ·)).all test = true := by decide +kernel
private theorem block1060 : ((List.range 10).map (1060 + ·)).all test = true := by decide +kernel
private theorem block1070 : ((List.range 10).map (1070 + ·)).all test = true := by decide +kernel
private theorem block1080 : ((List.range 10).map (1080 + ·)).all test = true := by decide +kernel
private theorem block1090 : ((List.range 10).map (1090 + ·)).all test = true := by decide +kernel
private theorem block1100 : ((List.range 10).map (1100 + ·)).all test = true := by decide +kernel
private theorem block1110 : ((List.range 10).map (1110 + ·)).all test = true := by decide +kernel
theorem interval960 (i : Nat) (lo : 960 ≤ i) (hi : i < 1120) : test i = true := by
  by_cases b960 : i < 970
  · apply List.all_eq_true.mp block960
    exact List.mem_map.mpr ⟨i-960,List.mem_range.mpr (by omega),by omega⟩
  by_cases b970 : i < 980
  · apply List.all_eq_true.mp block970
    exact List.mem_map.mpr ⟨i-970,List.mem_range.mpr (by omega),by omega⟩
  by_cases b980 : i < 990
  · apply List.all_eq_true.mp block980
    exact List.mem_map.mpr ⟨i-980,List.mem_range.mpr (by omega),by omega⟩
  by_cases b990 : i < 1000
  · apply List.all_eq_true.mp block990
    exact List.mem_map.mpr ⟨i-990,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1000 : i < 1010
  · apply List.all_eq_true.mp block1000
    exact List.mem_map.mpr ⟨i-1000,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1010 : i < 1020
  · apply List.all_eq_true.mp block1010
    exact List.mem_map.mpr ⟨i-1010,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1020 : i < 1030
  · apply List.all_eq_true.mp block1020
    exact List.mem_map.mpr ⟨i-1020,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1030 : i < 1040
  · apply List.all_eq_true.mp block1030
    exact List.mem_map.mpr ⟨i-1030,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1040 : i < 1050
  · apply List.all_eq_true.mp block1040
    exact List.mem_map.mpr ⟨i-1040,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1050 : i < 1060
  · apply List.all_eq_true.mp block1050
    exact List.mem_map.mpr ⟨i-1050,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1060 : i < 1070
  · apply List.all_eq_true.mp block1060
    exact List.mem_map.mpr ⟨i-1060,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1070 : i < 1080
  · apply List.all_eq_true.mp block1070
    exact List.mem_map.mpr ⟨i-1070,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1080 : i < 1090
  · apply List.all_eq_true.mp block1080
    exact List.mem_map.mpr ⟨i-1080,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1090 : i < 1100
  · apply List.all_eq_true.mp block1090
    exact List.mem_map.mpr ⟨i-1090,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1100 : i < 1110
  · apply List.all_eq_true.mp block1100
    exact List.mem_map.mpr ⟨i-1100,List.mem_range.mpr (by omega),by omega⟩
  apply List.all_eq_true.mp block1110
  exact List.mem_map.mpr ⟨i-1110,List.mem_range.mpr (by omega),by omega⟩
end ChessTabCyclic
