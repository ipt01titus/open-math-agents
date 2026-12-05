import ChessTabCyclicData
namespace ChessTabCyclic
open OMA.S_wp_first_move_advantage_in_chess ChessCyclicRows ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private theorem block480 : ((List.range 10).map (480 + ·)).all test = true := by decide +kernel
private theorem block490 : ((List.range 10).map (490 + ·)).all test = true := by decide +kernel
private theorem block500 : ((List.range 10).map (500 + ·)).all test = true := by decide +kernel
private theorem block510 : ((List.range 10).map (510 + ·)).all test = true := by decide +kernel
private theorem block520 : ((List.range 10).map (520 + ·)).all test = true := by decide +kernel
private theorem block530 : ((List.range 10).map (530 + ·)).all test = true := by decide +kernel
private theorem block540 : ((List.range 10).map (540 + ·)).all test = true := by decide +kernel
private theorem block550 : ((List.range 10).map (550 + ·)).all test = true := by decide +kernel
private theorem block560 : ((List.range 10).map (560 + ·)).all test = true := by decide +kernel
private theorem block570 : ((List.range 10).map (570 + ·)).all test = true := by decide +kernel
private theorem block580 : ((List.range 10).map (580 + ·)).all test = true := by decide +kernel
private theorem block590 : ((List.range 10).map (590 + ·)).all test = true := by decide +kernel
private theorem block600 : ((List.range 10).map (600 + ·)).all test = true := by decide +kernel
private theorem block610 : ((List.range 10).map (610 + ·)).all test = true := by decide +kernel
private theorem block620 : ((List.range 10).map (620 + ·)).all test = true := by decide +kernel
private theorem block630 : ((List.range 10).map (630 + ·)).all test = true := by decide +kernel
theorem interval480 (i : Nat) (lo : 480 ≤ i) (hi : i < 640) : test i = true := by
  by_cases b480 : i < 490
  · apply List.all_eq_true.mp block480
    exact List.mem_map.mpr ⟨i-480,List.mem_range.mpr (by omega),by omega⟩
  by_cases b490 : i < 500
  · apply List.all_eq_true.mp block490
    exact List.mem_map.mpr ⟨i-490,List.mem_range.mpr (by omega),by omega⟩
  by_cases b500 : i < 510
  · apply List.all_eq_true.mp block500
    exact List.mem_map.mpr ⟨i-500,List.mem_range.mpr (by omega),by omega⟩
  by_cases b510 : i < 520
  · apply List.all_eq_true.mp block510
    exact List.mem_map.mpr ⟨i-510,List.mem_range.mpr (by omega),by omega⟩
  by_cases b520 : i < 530
  · apply List.all_eq_true.mp block520
    exact List.mem_map.mpr ⟨i-520,List.mem_range.mpr (by omega),by omega⟩
  by_cases b530 : i < 540
  · apply List.all_eq_true.mp block530
    exact List.mem_map.mpr ⟨i-530,List.mem_range.mpr (by omega),by omega⟩
  by_cases b540 : i < 550
  · apply List.all_eq_true.mp block540
    exact List.mem_map.mpr ⟨i-540,List.mem_range.mpr (by omega),by omega⟩
  by_cases b550 : i < 560
  · apply List.all_eq_true.mp block550
    exact List.mem_map.mpr ⟨i-550,List.mem_range.mpr (by omega),by omega⟩
  by_cases b560 : i < 570
  · apply List.all_eq_true.mp block560
    exact List.mem_map.mpr ⟨i-560,List.mem_range.mpr (by omega),by omega⟩
  by_cases b570 : i < 580
  · apply List.all_eq_true.mp block570
    exact List.mem_map.mpr ⟨i-570,List.mem_range.mpr (by omega),by omega⟩
  by_cases b580 : i < 590
  · apply List.all_eq_true.mp block580
    exact List.mem_map.mpr ⟨i-580,List.mem_range.mpr (by omega),by omega⟩
  by_cases b590 : i < 600
  · apply List.all_eq_true.mp block590
    exact List.mem_map.mpr ⟨i-590,List.mem_range.mpr (by omega),by omega⟩
  by_cases b600 : i < 610
  · apply List.all_eq_true.mp block600
    exact List.mem_map.mpr ⟨i-600,List.mem_range.mpr (by omega),by omega⟩
  by_cases b610 : i < 620
  · apply List.all_eq_true.mp block610
    exact List.mem_map.mpr ⟨i-610,List.mem_range.mpr (by omega),by omega⟩
  by_cases b620 : i < 630
  · apply List.all_eq_true.mp block620
    exact List.mem_map.mpr ⟨i-620,List.mem_range.mpr (by omega),by omega⟩
  apply List.all_eq_true.mp block630
  exact List.mem_map.mpr ⟨i-630,List.mem_range.mpr (by omega),by omega⟩
end ChessTabCyclic
