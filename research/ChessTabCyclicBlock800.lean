import ChessTabCyclicData
namespace ChessTabCyclic
open OMA.S_wp_first_move_advantage_in_chess ChessCyclicRows ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private theorem block800 : ((List.range 10).map (800 + ·)).all test = true := by decide +kernel
private theorem block810 : ((List.range 10).map (810 + ·)).all test = true := by decide +kernel
private theorem block820 : ((List.range 10).map (820 + ·)).all test = true := by decide +kernel
private theorem block830 : ((List.range 10).map (830 + ·)).all test = true := by decide +kernel
private theorem block840 : ((List.range 10).map (840 + ·)).all test = true := by decide +kernel
private theorem block850 : ((List.range 10).map (850 + ·)).all test = true := by decide +kernel
private theorem block860 : ((List.range 10).map (860 + ·)).all test = true := by decide +kernel
private theorem block870 : ((List.range 10).map (870 + ·)).all test = true := by decide +kernel
private theorem block880 : ((List.range 10).map (880 + ·)).all test = true := by decide +kernel
private theorem block890 : ((List.range 10).map (890 + ·)).all test = true := by decide +kernel
private theorem block900 : ((List.range 10).map (900 + ·)).all test = true := by decide +kernel
private theorem block910 : ((List.range 10).map (910 + ·)).all test = true := by decide +kernel
private theorem block920 : ((List.range 10).map (920 + ·)).all test = true := by decide +kernel
private theorem block930 : ((List.range 10).map (930 + ·)).all test = true := by decide +kernel
private theorem block940 : ((List.range 10).map (940 + ·)).all test = true := by decide +kernel
private theorem block950 : ((List.range 10).map (950 + ·)).all test = true := by decide +kernel
theorem interval800 (i : Nat) (lo : 800 ≤ i) (hi : i < 960) : test i = true := by
  by_cases b800 : i < 810
  · apply List.all_eq_true.mp block800
    exact List.mem_map.mpr ⟨i-800,List.mem_range.mpr (by omega),by omega⟩
  by_cases b810 : i < 820
  · apply List.all_eq_true.mp block810
    exact List.mem_map.mpr ⟨i-810,List.mem_range.mpr (by omega),by omega⟩
  by_cases b820 : i < 830
  · apply List.all_eq_true.mp block820
    exact List.mem_map.mpr ⟨i-820,List.mem_range.mpr (by omega),by omega⟩
  by_cases b830 : i < 840
  · apply List.all_eq_true.mp block830
    exact List.mem_map.mpr ⟨i-830,List.mem_range.mpr (by omega),by omega⟩
  by_cases b840 : i < 850
  · apply List.all_eq_true.mp block840
    exact List.mem_map.mpr ⟨i-840,List.mem_range.mpr (by omega),by omega⟩
  by_cases b850 : i < 860
  · apply List.all_eq_true.mp block850
    exact List.mem_map.mpr ⟨i-850,List.mem_range.mpr (by omega),by omega⟩
  by_cases b860 : i < 870
  · apply List.all_eq_true.mp block860
    exact List.mem_map.mpr ⟨i-860,List.mem_range.mpr (by omega),by omega⟩
  by_cases b870 : i < 880
  · apply List.all_eq_true.mp block870
    exact List.mem_map.mpr ⟨i-870,List.mem_range.mpr (by omega),by omega⟩
  by_cases b880 : i < 890
  · apply List.all_eq_true.mp block880
    exact List.mem_map.mpr ⟨i-880,List.mem_range.mpr (by omega),by omega⟩
  by_cases b890 : i < 900
  · apply List.all_eq_true.mp block890
    exact List.mem_map.mpr ⟨i-890,List.mem_range.mpr (by omega),by omega⟩
  by_cases b900 : i < 910
  · apply List.all_eq_true.mp block900
    exact List.mem_map.mpr ⟨i-900,List.mem_range.mpr (by omega),by omega⟩
  by_cases b910 : i < 920
  · apply List.all_eq_true.mp block910
    exact List.mem_map.mpr ⟨i-910,List.mem_range.mpr (by omega),by omega⟩
  by_cases b920 : i < 930
  · apply List.all_eq_true.mp block920
    exact List.mem_map.mpr ⟨i-920,List.mem_range.mpr (by omega),by omega⟩
  by_cases b930 : i < 940
  · apply List.all_eq_true.mp block930
    exact List.mem_map.mpr ⟨i-930,List.mem_range.mpr (by omega),by omega⟩
  by_cases b940 : i < 950
  · apply List.all_eq_true.mp block940
    exact List.mem_map.mpr ⟨i-940,List.mem_range.mpr (by omega),by omega⟩
  apply List.all_eq_true.mp block950
  exact List.mem_map.mpr ⟨i-950,List.mem_range.mpr (by omega),by omega⟩
end ChessTabCyclic
