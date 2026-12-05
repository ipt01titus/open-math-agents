import ChessTabCyclicData
namespace ChessTabCyclic
open OMA.S_wp_first_move_advantage_in_chess ChessCyclicRows ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private theorem block0 : ((List.range 10).map (0 + ·)).all test = true := by decide +kernel
private theorem block10 : ((List.range 10).map (10 + ·)).all test = true := by decide +kernel
private theorem block20 : ((List.range 10).map (20 + ·)).all test = true := by decide +kernel
private theorem block30 : ((List.range 10).map (30 + ·)).all test = true := by decide +kernel
private theorem block40 : ((List.range 10).map (40 + ·)).all test = true := by decide +kernel
private theorem block50 : ((List.range 10).map (50 + ·)).all test = true := by decide +kernel
private theorem block60 : ((List.range 10).map (60 + ·)).all test = true := by decide +kernel
private theorem block70 : ((List.range 10).map (70 + ·)).all test = true := by decide +kernel
private theorem block80 : ((List.range 10).map (80 + ·)).all test = true := by decide +kernel
private theorem block90 : ((List.range 10).map (90 + ·)).all test = true := by decide +kernel
private theorem block100 : ((List.range 10).map (100 + ·)).all test = true := by decide +kernel
private theorem block110 : ((List.range 10).map (110 + ·)).all test = true := by decide +kernel
private theorem block120 : ((List.range 10).map (120 + ·)).all test = true := by decide +kernel
private theorem block130 : ((List.range 10).map (130 + ·)).all test = true := by decide +kernel
private theorem block140 : ((List.range 10).map (140 + ·)).all test = true := by decide +kernel
private theorem block150 : ((List.range 10).map (150 + ·)).all test = true := by decide +kernel
theorem interval0 (i : Nat) (lo : 0 ≤ i) (hi : i < 160) : test i = true := by
  by_cases b0 : i < 10
  · apply List.all_eq_true.mp block0
    exact List.mem_map.mpr ⟨i-0,List.mem_range.mpr (by omega),by omega⟩
  by_cases b10 : i < 20
  · apply List.all_eq_true.mp block10
    exact List.mem_map.mpr ⟨i-10,List.mem_range.mpr (by omega),by omega⟩
  by_cases b20 : i < 30
  · apply List.all_eq_true.mp block20
    exact List.mem_map.mpr ⟨i-20,List.mem_range.mpr (by omega),by omega⟩
  by_cases b30 : i < 40
  · apply List.all_eq_true.mp block30
    exact List.mem_map.mpr ⟨i-30,List.mem_range.mpr (by omega),by omega⟩
  by_cases b40 : i < 50
  · apply List.all_eq_true.mp block40
    exact List.mem_map.mpr ⟨i-40,List.mem_range.mpr (by omega),by omega⟩
  by_cases b50 : i < 60
  · apply List.all_eq_true.mp block50
    exact List.mem_map.mpr ⟨i-50,List.mem_range.mpr (by omega),by omega⟩
  by_cases b60 : i < 70
  · apply List.all_eq_true.mp block60
    exact List.mem_map.mpr ⟨i-60,List.mem_range.mpr (by omega),by omega⟩
  by_cases b70 : i < 80
  · apply List.all_eq_true.mp block70
    exact List.mem_map.mpr ⟨i-70,List.mem_range.mpr (by omega),by omega⟩
  by_cases b80 : i < 90
  · apply List.all_eq_true.mp block80
    exact List.mem_map.mpr ⟨i-80,List.mem_range.mpr (by omega),by omega⟩
  by_cases b90 : i < 100
  · apply List.all_eq_true.mp block90
    exact List.mem_map.mpr ⟨i-90,List.mem_range.mpr (by omega),by omega⟩
  by_cases b100 : i < 110
  · apply List.all_eq_true.mp block100
    exact List.mem_map.mpr ⟨i-100,List.mem_range.mpr (by omega),by omega⟩
  by_cases b110 : i < 120
  · apply List.all_eq_true.mp block110
    exact List.mem_map.mpr ⟨i-110,List.mem_range.mpr (by omega),by omega⟩
  by_cases b120 : i < 130
  · apply List.all_eq_true.mp block120
    exact List.mem_map.mpr ⟨i-120,List.mem_range.mpr (by omega),by omega⟩
  by_cases b130 : i < 140
  · apply List.all_eq_true.mp block130
    exact List.mem_map.mpr ⟨i-130,List.mem_range.mpr (by omega),by omega⟩
  by_cases b140 : i < 150
  · apply List.all_eq_true.mp block140
    exact List.mem_map.mpr ⟨i-140,List.mem_range.mpr (by omega),by omega⟩
  apply List.all_eq_true.mp block150
  exact List.mem_map.mpr ⟨i-150,List.mem_range.mpr (by omega),by omega⟩
end ChessTabCyclic
