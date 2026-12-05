import ChessTabCyclicData
namespace ChessTabCyclic
open OMA.S_wp_first_move_advantage_in_chess ChessCyclicRows ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private theorem block640 : ((List.range 10).map (640 + ·)).all test = true := by decide +kernel
private theorem block650 : ((List.range 10).map (650 + ·)).all test = true := by decide +kernel
private theorem block660 : ((List.range 10).map (660 + ·)).all test = true := by decide +kernel
private theorem block670 : ((List.range 10).map (670 + ·)).all test = true := by decide +kernel
private theorem block680 : ((List.range 10).map (680 + ·)).all test = true := by decide +kernel
private theorem block690 : ((List.range 10).map (690 + ·)).all test = true := by decide +kernel
private theorem block700 : ((List.range 10).map (700 + ·)).all test = true := by decide +kernel
private theorem block710 : ((List.range 10).map (710 + ·)).all test = true := by decide +kernel
private theorem block720 : ((List.range 10).map (720 + ·)).all test = true := by decide +kernel
private theorem block730 : ((List.range 10).map (730 + ·)).all test = true := by decide +kernel
private theorem block740 : ((List.range 10).map (740 + ·)).all test = true := by decide +kernel
private theorem block750 : ((List.range 10).map (750 + ·)).all test = true := by decide +kernel
private theorem block760 : ((List.range 10).map (760 + ·)).all test = true := by decide +kernel
private theorem block770 : ((List.range 10).map (770 + ·)).all test = true := by decide +kernel
private theorem block780 : ((List.range 10).map (780 + ·)).all test = true := by decide +kernel
private theorem block790 : ((List.range 10).map (790 + ·)).all test = true := by decide +kernel
theorem interval640 (i : Nat) (lo : 640 ≤ i) (hi : i < 800) : test i = true := by
  by_cases b640 : i < 650
  · apply List.all_eq_true.mp block640
    exact List.mem_map.mpr ⟨i-640,List.mem_range.mpr (by omega),by omega⟩
  by_cases b650 : i < 660
  · apply List.all_eq_true.mp block650
    exact List.mem_map.mpr ⟨i-650,List.mem_range.mpr (by omega),by omega⟩
  by_cases b660 : i < 670
  · apply List.all_eq_true.mp block660
    exact List.mem_map.mpr ⟨i-660,List.mem_range.mpr (by omega),by omega⟩
  by_cases b670 : i < 680
  · apply List.all_eq_true.mp block670
    exact List.mem_map.mpr ⟨i-670,List.mem_range.mpr (by omega),by omega⟩
  by_cases b680 : i < 690
  · apply List.all_eq_true.mp block680
    exact List.mem_map.mpr ⟨i-680,List.mem_range.mpr (by omega),by omega⟩
  by_cases b690 : i < 700
  · apply List.all_eq_true.mp block690
    exact List.mem_map.mpr ⟨i-690,List.mem_range.mpr (by omega),by omega⟩
  by_cases b700 : i < 710
  · apply List.all_eq_true.mp block700
    exact List.mem_map.mpr ⟨i-700,List.mem_range.mpr (by omega),by omega⟩
  by_cases b710 : i < 720
  · apply List.all_eq_true.mp block710
    exact List.mem_map.mpr ⟨i-710,List.mem_range.mpr (by omega),by omega⟩
  by_cases b720 : i < 730
  · apply List.all_eq_true.mp block720
    exact List.mem_map.mpr ⟨i-720,List.mem_range.mpr (by omega),by omega⟩
  by_cases b730 : i < 740
  · apply List.all_eq_true.mp block730
    exact List.mem_map.mpr ⟨i-730,List.mem_range.mpr (by omega),by omega⟩
  by_cases b740 : i < 750
  · apply List.all_eq_true.mp block740
    exact List.mem_map.mpr ⟨i-740,List.mem_range.mpr (by omega),by omega⟩
  by_cases b750 : i < 760
  · apply List.all_eq_true.mp block750
    exact List.mem_map.mpr ⟨i-750,List.mem_range.mpr (by omega),by omega⟩
  by_cases b760 : i < 770
  · apply List.all_eq_true.mp block760
    exact List.mem_map.mpr ⟨i-760,List.mem_range.mpr (by omega),by omega⟩
  by_cases b770 : i < 780
  · apply List.all_eq_true.mp block770
    exact List.mem_map.mpr ⟨i-770,List.mem_range.mpr (by omega),by omega⟩
  by_cases b780 : i < 790
  · apply List.all_eq_true.mp block780
    exact List.mem_map.mpr ⟨i-780,List.mem_range.mpr (by omega),by omega⟩
  apply List.all_eq_true.mp block790
  exact List.mem_map.mpr ⟨i-790,List.mem_range.mpr (by omega),by omega⟩
end ChessTabCyclic
