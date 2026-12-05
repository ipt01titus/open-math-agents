import ChessTabCyclicData
namespace ChessTabCyclic
open OMA.S_wp_first_move_advantage_in_chess ChessCyclicRows ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private theorem block1280 : ((List.range 10).map (1280 + ·)).all test = true := by decide +kernel
private theorem block1290 : ((List.range 10).map (1290 + ·)).all test = true := by decide +kernel
private theorem block1300 : ((List.range 10).map (1300 + ·)).all test = true := by decide +kernel
private theorem block1310 : ((List.range 10).map (1310 + ·)).all test = true := by decide +kernel
private theorem block1320 : ((List.range 10).map (1320 + ·)).all test = true := by decide +kernel
private theorem block1330 : ((List.range 10).map (1330 + ·)).all test = true := by decide +kernel
private theorem block1340 : ((List.range 10).map (1340 + ·)).all test = true := by decide +kernel
private theorem block1350 : ((List.range 10).map (1350 + ·)).all test = true := by decide +kernel
private theorem block1360 : ((List.range 10).map (1360 + ·)).all test = true := by decide +kernel
private theorem block1370 : ((List.range 10).map (1370 + ·)).all test = true := by decide +kernel
private theorem block1380 : ((List.range 10).map (1380 + ·)).all test = true := by decide +kernel
private theorem block1390 : ((List.range 10).map (1390 + ·)).all test = true := by decide +kernel
private theorem block1400 : ((List.range 10).map (1400 + ·)).all test = true := by decide +kernel
private theorem block1410 : ((List.range 10).map (1410 + ·)).all test = true := by decide +kernel
private theorem block1420 : ((List.range 10).map (1420 + ·)).all test = true := by decide +kernel
private theorem block1430 : ((List.range 10).map (1430 + ·)).all test = true := by decide +kernel
theorem interval1280 (i : Nat) (lo : 1280 ≤ i) (hi : i < 1440) : test i = true := by
  by_cases b1280 : i < 1290
  · apply List.all_eq_true.mp block1280
    exact List.mem_map.mpr ⟨i-1280,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1290 : i < 1300
  · apply List.all_eq_true.mp block1290
    exact List.mem_map.mpr ⟨i-1290,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1300 : i < 1310
  · apply List.all_eq_true.mp block1300
    exact List.mem_map.mpr ⟨i-1300,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1310 : i < 1320
  · apply List.all_eq_true.mp block1310
    exact List.mem_map.mpr ⟨i-1310,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1320 : i < 1330
  · apply List.all_eq_true.mp block1320
    exact List.mem_map.mpr ⟨i-1320,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1330 : i < 1340
  · apply List.all_eq_true.mp block1330
    exact List.mem_map.mpr ⟨i-1330,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1340 : i < 1350
  · apply List.all_eq_true.mp block1340
    exact List.mem_map.mpr ⟨i-1340,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1350 : i < 1360
  · apply List.all_eq_true.mp block1350
    exact List.mem_map.mpr ⟨i-1350,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1360 : i < 1370
  · apply List.all_eq_true.mp block1360
    exact List.mem_map.mpr ⟨i-1360,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1370 : i < 1380
  · apply List.all_eq_true.mp block1370
    exact List.mem_map.mpr ⟨i-1370,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1380 : i < 1390
  · apply List.all_eq_true.mp block1380
    exact List.mem_map.mpr ⟨i-1380,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1390 : i < 1400
  · apply List.all_eq_true.mp block1390
    exact List.mem_map.mpr ⟨i-1390,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1400 : i < 1410
  · apply List.all_eq_true.mp block1400
    exact List.mem_map.mpr ⟨i-1400,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1410 : i < 1420
  · apply List.all_eq_true.mp block1410
    exact List.mem_map.mpr ⟨i-1410,List.mem_range.mpr (by omega),by omega⟩
  by_cases b1420 : i < 1430
  · apply List.all_eq_true.mp block1420
    exact List.mem_map.mpr ⟨i-1420,List.mem_range.mpr (by omega),by omega⟩
  apply List.all_eq_true.mp block1430
  exact List.mem_map.mpr ⟨i-1430,List.mem_range.mpr (by omega),by omega⟩
end ChessTabCyclic
