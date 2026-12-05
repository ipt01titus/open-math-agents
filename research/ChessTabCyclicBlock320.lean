import ChessTabCyclicData
namespace ChessTabCyclic
open OMA.S_wp_first_move_advantage_in_chess ChessCyclicRows ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private theorem block320 : ((List.range 10).map (320 + ·)).all test = true := by decide +kernel
private theorem block330 : ((List.range 10).map (330 + ·)).all test = true := by decide +kernel
private theorem block340 : ((List.range 10).map (340 + ·)).all test = true := by decide +kernel
private theorem block350 : ((List.range 10).map (350 + ·)).all test = true := by decide +kernel
private theorem block360 : ((List.range 10).map (360 + ·)).all test = true := by decide +kernel
private theorem block370 : ((List.range 10).map (370 + ·)).all test = true := by decide +kernel
private theorem block380 : ((List.range 10).map (380 + ·)).all test = true := by decide +kernel
private theorem block390 : ((List.range 10).map (390 + ·)).all test = true := by decide +kernel
private theorem block400 : ((List.range 10).map (400 + ·)).all test = true := by decide +kernel
private theorem block410 : ((List.range 10).map (410 + ·)).all test = true := by decide +kernel
private theorem block420 : ((List.range 10).map (420 + ·)).all test = true := by decide +kernel
private theorem block430 : ((List.range 10).map (430 + ·)).all test = true := by decide +kernel
private theorem block440 : ((List.range 10).map (440 + ·)).all test = true := by decide +kernel
private theorem block450 : ((List.range 10).map (450 + ·)).all test = true := by decide +kernel
private theorem block460 : ((List.range 10).map (460 + ·)).all test = true := by decide +kernel
private theorem block470 : ((List.range 10).map (470 + ·)).all test = true := by decide +kernel
theorem interval320 (i : Nat) (lo : 320 ≤ i) (hi : i < 480) : test i = true := by
  by_cases b320 : i < 330
  · apply List.all_eq_true.mp block320
    exact List.mem_map.mpr ⟨i-320,List.mem_range.mpr (by omega),by omega⟩
  by_cases b330 : i < 340
  · apply List.all_eq_true.mp block330
    exact List.mem_map.mpr ⟨i-330,List.mem_range.mpr (by omega),by omega⟩
  by_cases b340 : i < 350
  · apply List.all_eq_true.mp block340
    exact List.mem_map.mpr ⟨i-340,List.mem_range.mpr (by omega),by omega⟩
  by_cases b350 : i < 360
  · apply List.all_eq_true.mp block350
    exact List.mem_map.mpr ⟨i-350,List.mem_range.mpr (by omega),by omega⟩
  by_cases b360 : i < 370
  · apply List.all_eq_true.mp block360
    exact List.mem_map.mpr ⟨i-360,List.mem_range.mpr (by omega),by omega⟩
  by_cases b370 : i < 380
  · apply List.all_eq_true.mp block370
    exact List.mem_map.mpr ⟨i-370,List.mem_range.mpr (by omega),by omega⟩
  by_cases b380 : i < 390
  · apply List.all_eq_true.mp block380
    exact List.mem_map.mpr ⟨i-380,List.mem_range.mpr (by omega),by omega⟩
  by_cases b390 : i < 400
  · apply List.all_eq_true.mp block390
    exact List.mem_map.mpr ⟨i-390,List.mem_range.mpr (by omega),by omega⟩
  by_cases b400 : i < 410
  · apply List.all_eq_true.mp block400
    exact List.mem_map.mpr ⟨i-400,List.mem_range.mpr (by omega),by omega⟩
  by_cases b410 : i < 420
  · apply List.all_eq_true.mp block410
    exact List.mem_map.mpr ⟨i-410,List.mem_range.mpr (by omega),by omega⟩
  by_cases b420 : i < 430
  · apply List.all_eq_true.mp block420
    exact List.mem_map.mpr ⟨i-420,List.mem_range.mpr (by omega),by omega⟩
  by_cases b430 : i < 440
  · apply List.all_eq_true.mp block430
    exact List.mem_map.mpr ⟨i-430,List.mem_range.mpr (by omega),by omega⟩
  by_cases b440 : i < 450
  · apply List.all_eq_true.mp block440
    exact List.mem_map.mpr ⟨i-440,List.mem_range.mpr (by omega),by omega⟩
  by_cases b450 : i < 460
  · apply List.all_eq_true.mp block450
    exact List.mem_map.mpr ⟨i-450,List.mem_range.mpr (by omega),by omega⟩
  by_cases b460 : i < 470
  · apply List.all_eq_true.mp block460
    exact List.mem_map.mpr ⟨i-460,List.mem_range.mpr (by omega),by omega⟩
  apply List.all_eq_true.mp block470
  exact List.mem_map.mpr ⟨i-470,List.mem_range.mpr (by omega),by omega⟩
end ChessTabCyclic
