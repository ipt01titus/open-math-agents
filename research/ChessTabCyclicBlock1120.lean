import ChessTabCyclicData
namespace ChessTabCyclic
open OMA.S_wp_first_move_advantage_in_chess ChessCyclicRows ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private theorem block1120 : ((List.range 10).map (1120 + ·)).all test = true := by decide +kernel
private theorem block1130 : ((List.range 10).map (1130 + ·)).all test = true := by decide +kernel
private theorem block1140 : ((List.range 10).map (1140 + ·)).all test = true := by decide +kernel
private theorem block1150 : ((List.range 10).map (1150 + ·)).all test = true := by decide +kernel
private theorem block1160 : ((List.range 10).map (1160 + ·)).all test = true := by decide +kernel
private theorem block1170 : ((List.range 10).map (1170 + ·)).all test = true := by decide +kernel
private theorem block1180 : ((List.range 10).map (1180 + ·)).all test = true := by decide +kernel
private theorem block1190 : ((List.range 10).map (1190 + ·)).all test = true := by decide +kernel
private theorem block1200 : ((List.range 10).map (1200 + ·)).all test = true := by decide +kernel
private theorem block1210 : ((List.range 10).map (1210 + ·)).all test = true := by decide +kernel
private theorem block1220 : ((List.range 10).map (1220 + ·)).all test = true := by decide +kernel
private theorem block1230 : ((List.range 10).map (1230 + ·)).all test = true := by decide +kernel
private theorem block1240 : ((List.range 10).map (1240 + ·)).all test = true := by decide +kernel
private theorem block1250 : ((List.range 10).map (1250 + ·)).all test = true := by decide +kernel
private theorem block1260 : ((List.range 10).map (1260 + ·)).all test = true := by decide +kernel
private theorem block1270 : ((List.range 10).map (1270 + ·)).all test = true := by decide +kernel
theorem interval1120 (i : Nat) (lo : 1120 ≤ i) (hi : i < 1280) : test i = true := by
  by_cases b1120 : i < 1130
  · apply List.all_eq_true.mp block1120
    exact List.mem_map.mpr ⟨i-1120,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1130 : i < 1140
  · apply List.all_eq_true.mp block1130
    exact List.mem_map.mpr ⟨i-1130,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1140 : i < 1150
  · apply List.all_eq_true.mp block1140
    exact List.mem_map.mpr ⟨i-1140,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1150 : i < 1160
  · apply List.all_eq_true.mp block1150
    exact List.mem_map.mpr ⟨i-1150,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1160 : i < 1170
  · apply List.all_eq_true.mp block1160
    exact List.mem_map.mpr ⟨i-1160,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1170 : i < 1180
  · apply List.all_eq_true.mp block1170
    exact List.mem_map.mpr ⟨i-1170,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1180 : i < 1190
  · apply List.all_eq_true.mp block1180
    exact List.mem_map.mpr ⟨i-1180,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1190 : i < 1200
  · apply List.all_eq_true.mp block1190
    exact List.mem_map.mpr ⟨i-1190,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1200 : i < 1210
  · apply List.all_eq_true.mp block1200
    exact List.mem_map.mpr ⟨i-1200,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1210 : i < 1220
  · apply List.all_eq_true.mp block1210
    exact List.mem_map.mpr ⟨i-1210,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1220 : i < 1230
  · apply List.all_eq_true.mp block1220
    exact List.mem_map.mpr ⟨i-1220,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1230 : i < 1240
  · apply List.all_eq_true.mp block1230
    exact List.mem_map.mpr ⟨i-1230,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1240 : i < 1250
  · apply List.all_eq_true.mp block1240
    exact List.mem_map.mpr ⟨i-1240,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1250 : i < 1260
  · apply List.all_eq_true.mp block1250
    exact List.mem_map.mpr ⟨i-1250,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1260 : i < 1270
  · apply List.all_eq_true.mp block1260
    exact List.mem_map.mpr ⟨i-1260,List.mem_range.mpr (by omega),by omega⟩
  apply List.all_eq_true.mp block1270
  exact List.mem_map.mpr ⟨i-1270,List.mem_range.mpr (by omega),by omega⟩
end ChessTabCyclic
