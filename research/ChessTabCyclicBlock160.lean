import ChessTabCyclicData
namespace ChessTabCyclic
open OMA.S_wp_first_move_advantage_in_chess ChessCyclicRows ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private theorem block160 : ((List.range 10).map (160 + ·)).all test = true := by decide +kernel
private theorem block170 : ((List.range 10).map (170 + ·)).all test = true := by decide +kernel
private theorem block180 : ((List.range 10).map (180 + ·)).all test = true := by decide +kernel
private theorem block190 : ((List.range 10).map (190 + ·)).all test = true := by decide +kernel
private theorem block200 : ((List.range 10).map (200 + ·)).all test = true := by decide +kernel
private theorem block210 : ((List.range 10).map (210 + ·)).all test = true := by decide +kernel
private theorem block220 : ((List.range 10).map (220 + ·)).all test = true := by decide +kernel
private theorem block230 : ((List.range 10).map (230 + ·)).all test = true := by decide +kernel
private theorem block240 : ((List.range 10).map (240 + ·)).all test = true := by decide +kernel
private theorem block250 : ((List.range 10).map (250 + ·)).all test = true := by decide +kernel
private theorem block260 : ((List.range 10).map (260 + ·)).all test = true := by decide +kernel
private theorem block270 : ((List.range 10).map (270 + ·)).all test = true := by decide +kernel
private theorem block280 : ((List.range 10).map (280 + ·)).all test = true := by decide +kernel
private theorem block290 : ((List.range 10).map (290 + ·)).all test = true := by decide +kernel
private theorem block300 : ((List.range 10).map (300 + ·)).all test = true := by decide +kernel
private theorem block310 : ((List.range 10).map (310 + ·)).all test = true := by decide +kernel
theorem interval160 (i : Nat) (lo : 160 ≤ i) (hi : i < 320) : test i = true := by
  by_cases b160 : i < 170
  · apply List.all_eq_true.mp block160
    exact List.mem_map.mpr ⟨i-160,List.mem_range.mpr (by omega),by omega⟩
  by_cases b170 : i < 180
  · apply List.all_eq_true.mp block170
    exact List.mem_map.mpr ⟨i-170,List.mem_range.mpr (by omega),by omega⟩
  by_cases b180 : i < 190
  · apply List.all_eq_true.mp block180
    exact List.mem_map.mpr ⟨i-180,List.mem_range.mpr (by omega),by omega⟩
  by_cases b190 : i < 200
  · apply List.all_eq_true.mp block190
    exact List.mem_map.mpr ⟨i-190,List.mem_range.mpr (by omega),by omega⟩
  by_cases b200 : i < 210
  · apply List.all_eq_true.mp block200
    exact List.mem_map.mpr ⟨i-200,List.mem_range.mpr (by omega),by omega⟩
  by_cases b210 : i < 220
  · apply List.all_eq_true.mp block210
    exact List.mem_map.mpr ⟨i-210,List.mem_range.mpr (by omega),by omega⟩
  by_cases b220 : i < 230
  · apply List.all_eq_true.mp block220
    exact List.mem_map.mpr ⟨i-220,List.mem_range.mpr (by omega),by omega⟩
  by_cases b230 : i < 240
  · apply List.all_eq_true.mp block230
    exact List.mem_map.mpr ⟨i-230,List.mem_range.mpr (by omega),by omega⟩
  by_cases b240 : i < 250
  · apply List.all_eq_true.mp block240
    exact List.mem_map.mpr ⟨i-240,List.mem_range.mpr (by omega),by omega⟩
  by_cases b250 : i < 260
  · apply List.all_eq_true.mp block250
    exact List.mem_map.mpr ⟨i-250,List.mem_range.mpr (by omega),by omega⟩
  by_cases b260 : i < 270
  · apply List.all_eq_true.mp block260
    exact List.mem_map.mpr ⟨i-260,List.mem_range.mpr (by omega),by omega⟩
  by_cases b270 : i < 280
  · apply List.all_eq_true.mp block270
    exact List.mem_map.mpr ⟨i-270,List.mem_range.mpr (by omega),by omega⟩
  by_cases b280 : i < 290
  · apply List.all_eq_true.mp block280
    exact List.mem_map.mpr ⟨i-280,List.mem_range.mpr (by omega),by omega⟩
  by_cases b290 : i < 300
  · apply List.all_eq_true.mp block290
    exact List.mem_map.mpr ⟨i-290,List.mem_range.mpr (by omega),by omega⟩
  by_cases b300 : i < 310
  · apply List.all_eq_true.mp block300
    exact List.mem_map.mpr ⟨i-300,List.mem_range.mpr (by omega),by omega⟩
  apply List.all_eq_true.mp block310
  exact List.mem_map.mpr ⟨i-310,List.mem_range.mpr (by omega),by omega⟩
end ChessTabCyclic
