import ChessTabCyclicData
namespace ChessTabCyclic
open OMA.S_wp_first_move_advantage_in_chess ChessCyclicRows ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private theorem block1440 : ((List.range 10).map (1440 + ·)).all test = true := by decide +kernel
private theorem block1450 : ((List.range 10).map (1450 + ·)).all test = true := by decide +kernel
private theorem block1460 : ((List.range 10).map (1460 + ·)).all test = true := by decide +kernel
private theorem block1470 : ((List.range 10).map (1470 + ·)).all test = true := by decide +kernel
private theorem block1480 : ((List.range 10).map (1480 + ·)).all test = true := by decide +kernel
private theorem block1490 : ((List.range 10).map (1490 + ·)).all test = true := by decide +kernel
private theorem block1500 : ((List.range 10).map (1500 + ·)).all test = true := by decide +kernel
private theorem block1510 : ((List.range 10).map (1510 + ·)).all test = true := by decide +kernel
private theorem block1520 : ((List.range 10).map (1520 + ·)).all test = true := by decide +kernel
private theorem block1530 : ((List.range 10).map (1530 + ·)).all test = true := by decide +kernel
private theorem block1540 : ((List.range 10).map (1540 + ·)).all test = true := by decide +kernel
private theorem block1550 : ((List.range 10).map (1550 + ·)).all test = true := by decide +kernel
private theorem block1560 : ((List.range 10).map (1560 + ·)).all test = true := by decide +kernel
private theorem block1570 : ((List.range 10).map (1570 + ·)).all test = true := by decide +kernel
private theorem block1580 : ((List.range 10).map (1580 + ·)).all test = true := by decide +kernel
private theorem block1590 : ((List.range 10).map (1590 + ·)).all test = true := by decide +kernel
theorem interval1440 (i : Nat) (lo : 1440 ≤ i) (hi : i < 1600) : test i = true := by
  by_cases b1440 : i < 1450
  · apply List.all_eq_true.mp block1440
    exact List.mem_map.mpr ⟨i-1440,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1450 : i < 1460
  · apply List.all_eq_true.mp block1450
    exact List.mem_map.mpr ⟨i-1450,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1460 : i < 1470
  · apply List.all_eq_true.mp block1460
    exact List.mem_map.mpr ⟨i-1460,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1470 : i < 1480
  · apply List.all_eq_true.mp block1470
    exact List.mem_map.mpr ⟨i-1470,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1480 : i < 1490
  · apply List.all_eq_true.mp block1480
    exact List.mem_map.mpr ⟨i-1480,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1490 : i < 1500
  · apply List.all_eq_true.mp block1490
    exact List.mem_map.mpr ⟨i-1490,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1500 : i < 1510
  · apply List.all_eq_true.mp block1500
    exact List.mem_map.mpr ⟨i-1500,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1510 : i < 1520
  · apply List.all_eq_true.mp block1510
    exact List.mem_map.mpr ⟨i-1510,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1520 : i < 1530
  · apply List.all_eq_true.mp block1520
    exact List.mem_map.mpr ⟨i-1520,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1530 : i < 1540
  · apply List.all_eq_true.mp block1530
    exact List.mem_map.mpr ⟨i-1530,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1540 : i < 1550
  · apply List.all_eq_true.mp block1540
    exact List.mem_map.mpr ⟨i-1540,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1550 : i < 1560
  · apply List.all_eq_true.mp block1550
    exact List.mem_map.mpr ⟨i-1550,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1560 : i < 1570
  · apply List.all_eq_true.mp block1560
    exact List.mem_map.mpr ⟨i-1560,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1570 : i < 1580
  · apply List.all_eq_true.mp block1570
    exact List.mem_map.mpr ⟨i-1570,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1580 : i < 1590
  · apply List.all_eq_true.mp block1580
    exact List.mem_map.mpr ⟨i-1580,List.mem_range.mpr (by omega),by omega⟩
  apply List.all_eq_true.mp block1590
  exact List.mem_map.mpr ⟨i-1590,List.mem_range.mpr (by omega),by omega⟩
end ChessTabCyclic
