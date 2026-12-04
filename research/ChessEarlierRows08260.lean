import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step8260  : Safe .white (position 0x40000c0060000700000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8261  : Safe .white (position 0x4000000060000c00000006060000570000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8262  : Safe .white (position 0x4000000060000c00000007060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8263 (h8261 : Safe .white (position 0x4000000060000c00000006060000570000010000 .white)) (h8262 : Safe .white (position 0x4000000060000c00000007060000500000010000 .white)) (h5976 : Safe .white (position 0x4000000060000c00000706060000500000010000 .white)) : Safe .white (position 0x4000000060000c00000076060000500000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x4000000060000c00000006060000570000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x4000000060000c00000007060000500000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x4000000060000c00000706060000500000010000 .white)⟩]) (by decide) (.cons h8261 (.cons h8262 (.cons h5976 .nil)))

theorem step8264 (h8263 : Safe .white (position 0x4000000060000c00000076060000500000010000 .black)) : Safe .white (position 0x4000000060000c00000076560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x4000000060000c00000076060000500000010000 .black)⟩]) (by decide) (.cons h8263 .nil)

theorem step8265 (h8258 : Safe .white (position 0x40000c0060000000000006560000070000010000 .white)) (h8259 : Safe .white (position 0x40000c0060000000000007560000000000010000 .white)) (h5971 : Safe .white (position 0x40000c0060000000000706560000000000010000 .white)) (h8260 : Safe .white (position 0x40000c0060000700000006560000000000010000 .white)) (h5984 : Safe .white (position 0x40000c0060070000000006560000000000010000 .white)) (h8264 : Safe .white (position 0x4000000060000c00000076560000000000010000 .white)) : Safe .white (position 0x40000c0060000000000076560000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x40000c0060000000000006560000070000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x40000c0060000000000007560000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x40000c0060000000000706560000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060000700000006560000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x40000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060000c00000076560000000000010000 .white)⟩]) (by decide) (.cons h8258 (.cons h8259 (.cons h5971 (.cons h8260 (.cons h5984 (.cons h8264 .nil))))))

theorem step8266 (h8265 : Safe .white (position 0x40000c0060000000000076560000000000010000 .black)) : Safe .white (position 0x40000c0060000000000076060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0060000000000076560000000000010000 .black)⟩]) (by decide) (.cons h8265 .nil)

theorem step8267 (h5975 : Safe .white (position 0x4000000060000c00000076060000500000010000 .white)) (h5660 : Safe .white (position 0x4000000060700c00000006060000500000010000 .white)) : Safe .white (position 0x4000000060000c00000706060000500000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x4000000060000c00000076060000500000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x4000000060700c00000006060000500000010000 .white)⟩]) (by decide) (.cons h5975 (.cons h5660 .nil))

theorem step8268 (h8267 : Safe .white (position 0x4000000060000c00000706060000500000010000 .black)) : Safe .white (position 0x4000000060000c00000706560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x4000000060000c00000706060000500000010000 .black)⟩]) (by decide) (.cons h8267 .nil)

theorem step8269 (h5970 : Safe .white (position 0x40000c0060000000000076560000000000010000 .white)) (h5984 : Safe .white (position 0x40000c0060070000000006560000000000010000 .white)) (h5658 : Safe .white (position 0x40000c0060700000000006560000000000010000 .white)) (h8268 : Safe .white (position 0x4000000060000c00000706560000000000010000 .white)) : Safe .white (position 0x40000c0060000000000706560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x40000c0060000000000076560000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x40000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x40000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060000c00000706560000000000010000 .white)⟩]) (by decide) (.cons h5970 (.cons h5984 (.cons h5658 (.cons h8268 .nil))))

theorem step8270 (h8269 : Safe .white (position 0x40000c0060000000000706560000000000010000 .black)) : Safe .white (position 0x40000c0060000000000706060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0060000000000706560000000000010000 .black)⟩]) (by decide) (.cons h8269 .nil)

theorem step8271  : Safe .white (position 0x40000c0060000000070006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8272  : Safe .white (position 0x4000000060000c00070006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8273 (h5976 : Safe .white (position 0x4000000060000c00000706060000500000010000 .white)) (h8272 : Safe .white (position 0x4000000060000c00070006060000500000010000 .white)) (h5978 : Safe .white (position 0x4007000060000c00000006060000500000010000 .white)) (h5979 : Safe .white (position 0x4070000060000c00000006060000500000010000 .white)) : Safe .white (position 0x4000000060700c00000006060000500000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x4000000060000c00000706060000500000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x4000000060000c00070006060000500000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x4007000060000c00000006060000500000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x4070000060000c00000006060000500000010000 .white)⟩]) (by decide) (.cons h5976 (.cons h8272 (.cons h5978 (.cons h5979 .nil))))

theorem step8274 (h8273 : Safe .white (position 0x4000000060700c00000006060000500000010000 .black)) : Safe .white (position 0x4000000060700c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x4000000060700c00000006060000500000010000 .black)⟩]) (by decide) (.cons h8273 .nil)

theorem step8275 (h5971 : Safe .white (position 0x40000c0060000000000706560000000000010000 .white)) (h8271 : Safe .white (position 0x40000c0060000000070006560000000000010000 .white)) (h5984 : Safe .white (position 0x40000c0060070000000006560000000000010000 .white)) (h5973 : Safe .white (position 0x40070c0060000000000006560000000000010000 .white)) (h5974 : Safe .white (position 0x40700c0060000000000006560000000000010000 .white)) (h8274 : Safe .white (position 0x4000000060700c00000006560000000000010000 .white)) : Safe .white (position 0x40000c0060700000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x40000c0060000000000706560000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x40000c0060000000070006560000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x40000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x40070c0060000000000006560000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x40700c0060000000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060700c00000006560000000000010000 .white)⟩]) (by decide) (.cons h5971 (.cons h8271 (.cons h5984 (.cons h5973 (.cons h5974 (.cons h8274 .nil))))))

theorem step8276 (h8275 : Safe .white (position 0x40000c0060700000000006560000000000010000 .black)) : Safe .white (position 0x40000c0060700000000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0060700000000006560000000000010000 .black)⟩]) (by decide) (.cons h8275 .nil)

theorem step8277  : Safe .white (position 0x70040000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8278  : Safe .white (position 0x4000070060000c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8279  : Safe .white (position 0x7004000000060000c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8280 (h8278 : Safe .white (position 0x4000070060000c00000006060000500000010000 .white)) (h5978 : Safe .white (position 0x4007000060000c00000006060000500000010000 .white)) (h8279 : Safe .white (position 0x7004000000060000c00000006060000500000010000 .white)) (h5988 : Safe .white (position 0x70004000000060000c00000006060000500000010000 .white)) (h5989 : Safe .white (position 0x700004000000060000c00000006060000500000010000 .white)) : Safe .white (position 0x4000700060000c00000006060000500000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x4000070060000c00000006060000500000010000 .white)⟩, ⟨⟨(3,4),(4,4),none⟩,some (position 0x4007000060000c00000006060000500000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x7004000000060000c00000006060000500000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x70004000000060000c00000006060000500000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x700004000000060000c00000006060000500000010000 .white)⟩]) (by decide) (.cons h8278 (.cons h5978 (.cons h8279 (.cons h5988 (.cons h5989 .nil)))))

theorem step8281 (h8280 : Safe .white (position 0x4000700060000c00000006060000500000010000 .black)) : Safe .white (position 0x4000700060000c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x4000700060000c00000006060000500000010000 .black)⟩]) (by decide) (.cons h8280 .nil)

theorem step8282 (h8260 : Safe .white (position 0x40000c0060000700000006560000000000010000 .white)) (h5984 : Safe .white (position 0x40000c0060070000000006560000000000010000 .white)) (h5973 : Safe .white (position 0x40070c0060000000000006560000000000010000 .white)) (h8277 : Safe .white (position 0x70040000c0060000000000006560000000000010000 .white)) (h5985 : Safe .white (position 0x700040000c0060000000000006560000000000010000 .white)) (h5986 : Safe .white (position 0x7000040000c0060000000000006560000000000010000 .white)) (h8281 : Safe .white (position 0x4000700060000c00000006560000000000010000 .white)) : Safe .white (position 0x40007c0060000000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x40000c0060000700000006560000000000010000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0x40000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(3,4),(4,4),none⟩,some (position 0x40070c0060000000000006560000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x70040000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700040000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x7000040000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000700060000c00000006560000000000010000 .white)⟩]) (by decide) (.cons h8260 (.cons h5984 (.cons h5973 (.cons h8277 (.cons h5985 (.cons h5986 (.cons h8281 .nil)))))))

theorem step8283 (h8282 : Safe .white (position 0x40007c0060000000000006560000000000010000 .black)) : Safe .white (position 0x40007c0060000000000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40007c0060000000000006560000000000010000 .black)⟩]) (by decide) (.cons h8282 .nil)

theorem step8284 (h5993 : Safe .white (position 0x40070c0060000000000006560000000000010000 .black)) : Safe .white (position 0x40070c0060000000000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40070c0060000000000006560000000000010000 .black)⟩]) (by decide) (.cons h5993 .nil)

theorem step8285 (h5660 : Safe .white (position 0x4000000060700c00000006060000500000010000 .white)) (h5978 : Safe .white (position 0x4007000060000c00000006060000500000010000 .white)) (h5989 : Safe .white (position 0x700004000000060000c00000006060000500000010000 .white)) (h5990 : Safe .white (position 0x7000004000000060000c00000006060000500000010000 .white)) : Safe .white (position 0x4070000060000c00000006060000500000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(5,3),none⟩,some (position 0x4000000060700c00000006060000500000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x4007000060000c00000006060000500000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700004000000060000c00000006060000500000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000004000000060000c00000006060000500000010000 .white)⟩]) (by decide) (.cons h5660 (.cons h5978 (.cons h5989 (.cons h5990 .nil))))

theorem step8286 (h8285 : Safe .white (position 0x4070000060000c00000006060000500000010000 .black)) : Safe .white (position 0x4070000060000c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x4070000060000c00000006060000500000010000 .black)⟩]) (by decide) (.cons h8285 .nil)

theorem step8287 (h5984 : Safe .white (position 0x40000c0060070000000006560000000000010000 .white)) (h5658 : Safe .white (position 0x40000c0060700000000006560000000000010000 .white)) (h5973 : Safe .white (position 0x40070c0060000000000006560000000000010000 .white)) (h5986 : Safe .white (position 0x7000040000c0060000000000006560000000000010000 .white)) (h5987 : Safe .white (position 0x70000040000c0060000000000006560000000000010000 .white)) (h8286 : Safe .white (position 0x4070000060000c00000006560000000000010000 .white)) : Safe .white (position 0x40700c0060000000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x40000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x40000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x40070c0060000000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000040000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000040000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4070000060000c00000006560000000000010000 .white)⟩]) (by decide) (.cons h5984 (.cons h5658 (.cons h5973 (.cons h5986 (.cons h5987 (.cons h8286 .nil))))))

theorem step8288 (h8287 : Safe .white (position 0x40700c0060000000000006560000000000010000 .black)) : Safe .white (position 0x40700c0060000000000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40700c0060000000000006560000000000010000 .black)⟩]) (by decide) (.cons h8287 .nil)

theorem step8289 (h8266 : Safe .white (position 0x40000c0060000000000076060000500000010000 .white)) (h8270 : Safe .white (position 0x40000c0060000000000706060000500000010000 .white)) (h8276 : Safe .white (position 0x40000c0060700000000006060000500000010000 .white)) (h8283 : Safe .white (position 0x40007c0060000000000006060000500000010000 .white)) (h8284 : Safe .white (position 0x40070c0060000000000006060000500000010000 .white)) (h8288 : Safe .white (position 0x40700c0060000000000006060000500000010000 .white)) : Safe .white (position 0x40000c0060070000000006060000500000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000c0060000000000076060000500000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0060000000000706060000500000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x40000c0060700000000006060000500000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x40007c0060000000000006060000500000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x40070c0060000000000006060000500000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0060000000000006060000500000010000 .white)⟩]) (by decide) (.cons h8266 (.cons h8270 (.cons h8276 (.cons h8283 (.cons h8284 (.cons h8288 .nil))))))

theorem step8290 (h8289 : Safe .white (position 0x40000c0060070000000006060000500000010000 .black)) : Safe .white (position 0x40000c0060070000005006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x40000c0060070000000006060000500000010000 .black)⟩]) (by decide) (.cons h8289 .nil)

theorem step8291  : Safe .white (position 0x40000c0060000600000000560000070000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8292 (h8291 : Safe .white (position 0x40000c0060000600000000560000070000010000 .white)) (h5875 : Safe .white (position 0x40000c0060000600000007560000000000010000 .white)) (h5877 : Safe .white (position 0x40000c0060000600000700560000000000010000 .white)) (h5878 : Safe .white (position 0x40000c0060000700000000560000000000010000 .white)) (h5879 : Safe .white (position 0x40000c0060070600000000560000000000010000 .white)) : Safe .white (position 0x40000c0060000600000070560000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x40000c0060000600000000560000070000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x40000c0060000600000007560000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x40000c0060000600000700560000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060000700000000560000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x40000c0060070600000000560000000000010000 .white)⟩]) (by decide) (.cons h8291 (.cons h5875 (.cons h5877 (.cons h5878 (.cons h5879 .nil)))))

theorem step8293 (h8292 : Safe .white (position 0x40000c0060000600000070560000000000010000 .black)) : Safe .white (position 0x40000c0060000600000070060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0060000600000070560000000000010000 .black)⟩]) (by decide) (.cons h8292 .nil)

theorem step8294 (h5881 : Safe .white (position 0x40000c0060007600000000560000000000010000 .black)) : Safe .white (position 0x40000c0060007600000000060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0060007600000000560000000000010000 .black)⟩]) (by decide) (.cons h5881 .nil)

theorem step8295 (h8293 : Safe .white (position 0x40000c0060000600000070060000500000010000 .white)) (h8294 : Safe .white (position 0x40000c0060007600000000060000500000010000 .white)) (h6363 : Safe .white (position 0x40000c0060700600000000060000500000010000 .white)) : Safe .white (position 0x40000c0060000600000700060000500000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x40000c0060000600000070060000500000010000 .white)⟩, ⟨⟨(4,2),(3,3),none⟩,some (position 0x40000c0060007600000000060000500000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x40000c0060700600000000060000500000010000 .white)⟩]) (by decide) (.cons h8293 (.cons h8294 (.cons h6363 .nil)))

theorem step8296 (h8295 : Safe .white (position 0x40000c0060000600000700060000500000010000 .black)) : Safe .white (position 0x40000c0060000600005700060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x40000c0060000600000700060000500000010000 .black)⟩]) (by decide) (.cons h8295 .nil)

theorem step8297  : Safe .white (position 0x40000c0060000600000000560000000007010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8298  : Safe .white (position 0x40000c0060000600000000560000000070010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8299  : Safe .white (position 0x40000c0060000600000000567000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8300  : Safe .white (position 0x40000c0060000600700000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8301 (h8297 : Safe .white (position 0x40000c0060000600000000560000000007010000 .white)) (h8298 : Safe .white (position 0x40000c0060000600000000560000000070010000 .white)) (h8299 : Safe .white (position 0x40000c0060000600000000567000000000010000 .white)) (h6361 : Safe .white (position 0x40000c0060000600070000560000000000010000 .white)) (h8300 : Safe .white (position 0x40000c0060000600700000560000000000010000 .white)) : Safe .white (position 0x40000c0060000600000000560700000000010000 .black) :=
  node_sound (es := [⟨⟨(6,1),(6,0),none⟩,some (position 0x40000c0060000600000000560000000007010000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x40000c0060000600000000560000000070010000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x40000c0060000600000000567000000000010000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x40000c0060000600070000560000000000010000 .white)⟩, ⟨⟨(6,1),(7,2),none⟩,some (position 0x40000c0060000600700000560000000000010000 .white)⟩]) (by decide) (.cons h8297 (.cons h8298 (.cons h8299 (.cons h6361 (.cons h8300 .nil)))))

theorem step8302 (h8301 : Safe .white (position 0x40000c0060000600000000560700000000010000 .black)) : Safe .white (position 0x40000c0060000600000000060700500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0060000600000000560700000000010000 .black)⟩]) (by decide) (.cons h8301 .nil)

theorem step8303  : Safe .white (position 0x40000c0060000600000000560700000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8304 (h8297 : Safe .white (position 0x40000c0060000600000000560000000007010000 .white)) (h8298 : Safe .white (position 0x40000c0060000600000000560000000070010000 .white)) (h8303 : Safe .white (position 0x40000c0060000600000000560700000000010000 .white)) (h6361 : Safe .white (position 0x40000c0060000600070000560000000000010000 .white)) (h8300 : Safe .white (position 0x40000c0060000600700000560000000000010000 .white)) : Safe .white (position 0x40000c0060000600000000567000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x40000c0060000600000000560000000007010000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x40000c0060000600000000560000000070010000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x40000c0060000600000000560700000000010000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x40000c0060000600070000560000000000010000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x40000c0060000600700000560000000000010000 .white)⟩]) (by decide) (.cons h8297 (.cons h8298 (.cons h8303 (.cons h6361 (.cons h8300 .nil)))))

theorem step8305 (h8304 : Safe .white (position 0x40000c0060000600000000567000000000010000 .black)) : Safe .white (position 0x40000c0060000600000000067000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0060000600000000567000000000010000 .black)⟩]) (by decide) (.cons h8304 .nil)

theorem step8306  : Safe .white (position 0x40000c0070000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8307 (h8303 : Safe .white (position 0x40000c0060000600000000560700000000010000 .white)) (h8299 : Safe .white (position 0x40000c0060000600000000567000000000010000 .white)) (h6361 : Safe .white (position 0x40000c0060000600070000560000000000010000 .white)) (h8306 : Safe .white (position 0x40000c0070000600000000560000000000010000 .white)) : Safe .white (position 0x40000c0060000600700000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x40000c0060000600000000560700000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x40000c0060000600000000567000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0x40000c0060000600070000560000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x40000c0070000600000000560000000000010000 .white)⟩]) (by decide) (.cons h8303 (.cons h8299 (.cons h6361 (.cons h8306 .nil))))

theorem step8308 (h8307 : Safe .white (position 0x40000c0060000600700000560000000000010000 .black)) : Safe .white (position 0x40000c0060000600700000060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0060000600700000560000000000010000 .black)⟩]) (by decide) (.cons h8307 .nil)

theorem step8309  : Safe .white (position 0x40000c0000000600070000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8310  : Safe .white (position 0x40000c0000000600700000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8311  : Safe .white (position 0x70000c0000000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8312 (h8309 : Safe .white (position 0x40000c0000000600070000560000000000010000 .white)) (h8310 : Safe .white (position 0x40000c0000000600700000560000000000010000 .white)) (h4141 : Safe .white (position 0x47000c0000000600000000560000000000010000 .white)) (h8311 : Safe .white (position 0x70000c0000000600000000560000000000010000 .white)) : Safe .white (position 0x40000c0070000600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x40000c0000000600070000560000000000010000 .white)⟩, ⟨⟨(7,3),(7,2),none⟩,some (position 0x40000c0000000600700000560000000000010000 .white)⟩, ⟨⟨(7,3),(6,4),none⟩,some (position 0x47000c0000000600000000560000000000010000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x70000c0000000600000000560000000000010000 .white)⟩]) (by decide) (.cons h8309 (.cons h8310 (.cons h4141 (.cons h8311 .nil))))

theorem step8313 (h8312 : Safe .white (position 0x40000c0070000600000000560000000000010000 .black)) : Safe .white (position 0x40000c0070000600000000060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0070000600000000560000000000010000 .black)⟩]) (by decide) (.cons h8312 .nil)

theorem step8314 (h8302 : Safe .white (position 0x40000c0060000600000000060700500000010000 .white)) (h8305 : Safe .white (position 0x40000c0060000600000000067000500000010000 .white)) (h8308 : Safe .white (position 0x40000c0060000600700000060000500000010000 .white)) (h6363 : Safe .white (position 0x40000c0060700600000000060000500000010000 .white)) (h8313 : Safe .white (position 0x40000c0070000600000000060000500000010000 .white)) : Safe .white (position 0x40000c0060000600070000060000500000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x40000c0060000600000000060700500000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x40000c0060000600000000067000500000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x40000c0060000600700000060000500000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x40000c0060700600000000060000500000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x40000c0070000600000000060000500000010000 .white)⟩]) (by decide) (.cons h8302 (.cons h8305 (.cons h8308 (.cons h6363 (.cons h8313 .nil)))))

theorem step8315 (h8314 : Safe .white (position 0x40000c0060000600070000060000500000010000 .black)) : Safe .white (position 0x40000c0060000600075000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x40000c0060000600070000060000500000010000 .black)⟩]) (by decide) (.cons h8314 .nil)

theorem step8316 (h8293 : Safe .white (position 0x40000c0060000600000070060000500000010000 .white)) (h6367 : Safe .white (position 0x40000c0060000600000700060000500000010000 .white)) (h8294 : Safe .white (position 0x40000c0060007600000000060000500000010000 .white)) (h6363 : Safe .white (position 0x40000c0060700600000000060000500000010000 .white)) (h6376 : Safe .white (position 0x40070c0060000600000000060000500000010000 .white)) (h6377 : Safe .white (position 0x40700c0060000600000000060000500000010000 .white)) : Safe .white (position 0x40000c0060070600000000060000500000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000c0060000600000070060000500000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0060000600000700060000500000010000 .white)⟩, ⟨⟨(4,3),(3,3),none⟩,some (position 0x40000c0060007600000000060000500000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x40000c0060700600000000060000500000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x40070c0060000600000000060000500000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0060000600000000060000500000010000 .white)⟩]) (by decide) (.cons h8293 (.cons h6367 (.cons h8294 (.cons h6363 (.cons h6376 (.cons h6377 .nil))))))

theorem step8317 (h8316 : Safe .white (position 0x40000c0060070600000000060000500000010000 .black)) : Safe .white (position 0x40000c0060070600005000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x40000c0060070600000000060000500000010000 .black)⟩]) (by decide) (.cons h8316 .nil)

theorem step8318 (h5906 : Safe .white (position 0x7000040000c0060000600000000560000000000010000 .black)) : Safe .white (position 0x7000040000c0060000600000000060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x7000040000c0060000600000000560000000000010000 .black)⟩]) (by decide) (.cons h5906 .nil)

theorem step8319  : Safe .white (position 0x40070c0060050600000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8320  : Safe .white (position 0x40700c0060050600000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8321  : Safe .white (position 0x7000040000c0060050600000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8322  : Safe .white (position 0x700000000000040000c0060050600000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8323  : Safe .white (position 0x70000000000000040000c0060050600000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8324 (h8319 : Safe .white (position 0x40070c0060050600000000060000000000010000 .white)) (h8320 : Safe .white (position 0x40700c0060050600000000060000000000010000 .white)) (h8321 : Safe .white (position 0x7000040000c0060050600000000060000000000010000 .white)) (h8322 : Safe .white (position 0x700000000000040000c0060050600000000060000000000010000 .white)) (h8323 : Safe .white (position 0x70000000000000040000c0060050600000000060000000000010000 .white)) : Safe .white (position 0x70000040000c0060050600000000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(4,4),none⟩,some (position 0x40070c0060050600000000060000000000010000 .white)⟩, ⟨⟨(5,5),(5,4),none⟩,some (position 0x40700c0060050600000000060000000000010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x7000040000c0060050600000000060000000000010000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x700000000000040000c0060050600000000060000000000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x70000000000000040000c0060050600000000060000000000010000 .white)⟩]) (by decide) (.cons h8319 (.cons h8320 (.cons h8321 (.cons h8322 (.cons h8323 .nil)))))

theorem step8325 (h8324 : Safe .white (position 0x70000040000c0060050600000000060000000000010000 .black)) : Safe .white (position 0x70000040000c0060000600000000060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x70000040000c0060050600000000060000000000010000 .black)⟩]) (by decide) (.cons h8324 .nil)

theorem step8326 (h6363 : Safe .white (position 0x40000c0060700600000000060000500000010000 .white)) (h6376 : Safe .white (position 0x40070c0060000600000000060000500000010000 .white)) (h8318 : Safe .white (position 0x7000040000c0060000600000000060000500000010000 .white)) (h8325 : Safe .white (position 0x70000040000c0060000600000000060000500000010000 .white)) : Safe .white (position 0x40700c0060000600000000060000500000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(5,3),none⟩,some (position 0x40000c0060700600000000060000500000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x40070c0060000600000000060000500000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000040000c0060000600000000060000500000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000040000c0060000600000000060000500000010000 .white)⟩]) (by decide) (.cons h6363 (.cons h6376 (.cons h8318 (.cons h8325 .nil))))

theorem step8327 (h8326 : Safe .white (position 0x40700c0060000600000000060000500000010000 .black)) : Safe .white (position 0x40700c0060000600005000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x40700c0060000600000000060000500000010000 .black)⟩]) (by decide) (.cons h8326 .nil)

theorem step8328 (h8296 : Safe .white (position 0x40000c0060000600005700060000000000010000 .white)) (h8315 : Safe .white (position 0x40000c0060000600075000060000000000010000 .white)) (h8317 : Safe .white (position 0x40000c0060070600005000060000000000010000 .white)) (h8327 : Safe .white (position 0x40700c0060000600005000060000000000010000 .white)) : Safe .white (position 0x40000c0060700600005000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x40000c0060000600005700060000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x40000c0060000600075000060000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x40000c0060070600005000060000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x40700c0060000600005000060000000000010000 .white)⟩]) (by decide) (.cons h8296 (.cons h8315 (.cons h8317 (.cons h8327 .nil))))

theorem step8329 (h8328 : Safe .white (position 0x40000c0060700600005000060000000000010000 .black)) : Safe .white (position 0x40000c0060700000005006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(2,3),none⟩,some (position 0x40000c0060700600005000060000000000010000 .black)⟩]) (by decide) (.cons h8328 .nil)

theorem step8330  : Safe .white (position 0x4000000000000000000c0060000000000006560000070000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8331  : Safe .white (position 0x4000000000000000000c0060000000000007560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8332  : Safe .white (position 0x4000000000000000000c0060000000000706560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8333  : Safe .white (position 0x4000000000000000000c0060070000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8334  : Safe .white (position 0x400000000000000000000060000c00000076560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8335 (h8330 : Safe .white (position 0x4000000000000000000c0060000000000006560000070000010000 .white)) (h8331 : Safe .white (position 0x4000000000000000000c0060000000000007560000000000010000 .white)) (h8332 : Safe .white (position 0x4000000000000000000c0060000000000706560000000000010000 .white)) (h8333 : Safe .white (position 0x4000000000000000000c0060070000000006560000000000010000 .white)) (h8334 : Safe .white (position 0x400000000000000000000060000c00000076560000000000010000 .white)) : Safe .white (position 0x4000000000000000000c0060000000000076560000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x4000000000000000000c0060000000000006560000070000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x4000000000000000000c0060000000000007560000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x4000000000000000000c0060000000000706560000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x4000000000000000000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000000000000060000c00000076560000000000010000 .white)⟩]) (by decide) (.cons h8330 (.cons h8331 (.cons h8332 (.cons h8333 (.cons h8334 .nil)))))

theorem step8336 (h8335 : Safe .white (position 0x4000000000000000000c0060000000000076560000000000010000 .black)) : Safe .white (position 0x4000000000000000000c0060000000000076060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x4000000000000000000c0060000000000076560000000000010000 .black)⟩]) (by decide) (.cons h8335 .nil)

theorem step8337  : Safe .white (position 0x4000000000000000000c0060000000000076560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8338  : Safe .white (position 0x4000000000000000000c0060000000007006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8339  : Safe .white (position 0x400000000000000000000060000c00000706560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8340 (h8337 : Safe .white (position 0x4000000000000000000c0060000000000076560000000000010000 .white)) (h8338 : Safe .white (position 0x4000000000000000000c0060000000007006560000000000010000 .white)) (h8333 : Safe .white (position 0x4000000000000000000c0060070000000006560000000000010000 .white)) (h5706 : Safe .white (position 0x4000000000000000000c0060700000000006560000000000010000 .white)) (h8339 : Safe .white (position 0x400000000000000000000060000c00000706560000000000010000 .white)) : Safe .white (position 0x4000000000000000000c0060000000000706560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x4000000000000000000c0060000000000076560000000000010000 .white)⟩, ⟨⟨(4,2),(5,2),none⟩,some (position 0x4000000000000000000c0060000000007006560000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x4000000000000000000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x4000000000000000000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000000000000060000c00000706560000000000010000 .white)⟩]) (by decide) (.cons h8337 (.cons h8338 (.cons h8333 (.cons h5706 (.cons h8339 .nil)))))

theorem step8341 (h8340 : Safe .white (position 0x4000000000000000000c0060000000000706560000000000010000 .black)) : Safe .white (position 0x4000000000000000000c0060000000000706060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x4000000000000000000c0060000000000706560000000000010000 .black)⟩]) (by decide) (.cons h8340 .nil)

theorem step8342  : Safe .white (position 0x4000000000000000000c0060000000070006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8343  : Safe .white (position 0x4000000000000000000c0067000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8344  : Safe .white (position 0x4000000000000000070c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8345  : Safe .white (position 0x4000000000000000700c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8346  : Safe .white (position 0x400000000000000000000060700c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8347 (h8332 : Safe .white (position 0x4000000000000000000c0060000000000706560000000000010000 .white)) (h8338 : Safe .white (position 0x4000000000000000000c0060000000007006560000000000010000 .white)) (h8342 : Safe .white (position 0x4000000000000000000c0060000000070006560000000000010000 .white)) (h8333 : Safe .white (position 0x4000000000000000000c0060070000000006560000000000010000 .white)) (h8343 : Safe .white (position 0x4000000000000000000c0067000000000006560000000000010000 .white)) (h8344 : Safe .white (position 0x4000000000000000070c0060000000000006560000000000010000 .white)) (h8345 : Safe .white (position 0x4000000000000000700c0060000000000006560000000000010000 .white)) (h8346 : Safe .white (position 0x400000000000000000000060700c00000006560000000000010000 .white)) : Safe .white (position 0x4000000000000000000c0060700000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x4000000000000000000c0060000000000706560000000000010000 .white)⟩, ⟨⟨(5,3),(5,2),none⟩,some (position 0x4000000000000000000c0060000000007006560000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x4000000000000000000c0060000000070006560000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x4000000000000000000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0x4000000000000000000c0067000000000006560000000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x4000000000000000070c0060000000000006560000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x4000000000000000700c0060000000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000000000000060700c00000006560000000000010000 .white)⟩]) (by decide) (.cons h8332 (.cons h8338 (.cons h8342 (.cons h8333 (.cons h8343 (.cons h8344 (.cons h8345 (.cons h8346 .nil))))))))

theorem step8348 (h8347 : Safe .white (position 0x4000000000000000000c0060700000000006560000000000010000 .black)) : Safe .white (position 0x4000000000000000000c0060700000000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x4000000000000000000c0060700000000006560000000000010000 .black)⟩]) (by decide) (.cons h8347 .nil)

theorem step8349  : Safe .white (position 0x4000000000700000000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8350  : Safe .white (position 0x4000000070000000000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8351  : Safe .white (position 0x400000000000000007000060000c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8352 (h8333 : Safe .white (position 0x4000000000000000000c0060070000000006560000000000010000 .white)) (h5706 : Safe .white (position 0x4000000000000000000c0060700000000006560000000000010000 .white)) (h8345 : Safe .white (position 0x4000000000000000700c0060000000000006560000000000010000 .white)) (h8349 : Safe .white (position 0x4000000000700000000c0060000000000006560000000000010000 .white)) (h8350 : Safe .white (position 0x4000000070000000000c0060000000000006560000000000010000 .white)) (h8351 : Safe .white (position 0x400000000000000007000060000c00000006560000000000010000 .white)) : Safe .white (position 0x4000000000000000070c0060000000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x4000000000000000000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x4000000000000000000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x4000000000000000700c0060000000000006560000000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x4000000000700000000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x4000000070000000000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000000007000060000c00000006560000000000010000 .white)⟩]) (by decide) (.cons h8333 (.cons h5706 (.cons h8345 (.cons h8349 (.cons h8350 (.cons h8351 .nil))))))

theorem step8353 (h8352 : Safe .white (position 0x4000000000000000070c0060000000000006560000000000010000 .black)) : Safe .white (position 0x4000000000000000070c0060000000000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x4000000000000000070c0060000000000006560000000000010000 .black)⟩]) (by decide) (.cons h8352 .nil)

theorem step8354  : Safe .white (position 0x400000000000000070000060000c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8355 (h8333 : Safe .white (position 0x4000000000000000000c0060070000000006560000000000010000 .white)) (h5706 : Safe .white (position 0x4000000000000000000c0060700000000006560000000000010000 .white)) (h8343 : Safe .white (position 0x4000000000000000000c0067000000000006560000000000010000 .white)) (h8344 : Safe .white (position 0x4000000000000000070c0060000000000006560000000000010000 .white)) (h8350 : Safe .white (position 0x4000000070000000000c0060000000000006560000000000010000 .white)) (h8354 : Safe .white (position 0x400000000000000070000060000c00000006560000000000010000 .white)) : Safe .white (position 0x4000000000000000700c0060000000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x4000000000000000000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x4000000000000000000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x4000000000000000000c0067000000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x4000000000000000070c0060000000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x4000000070000000000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000000070000060000c00000006560000000000010000 .white)⟩]) (by decide) (.cons h8333 (.cons h5706 (.cons h8343 (.cons h8344 (.cons h8350 (.cons h8354 .nil))))))

theorem step8356 (h8355 : Safe .white (position 0x4000000000000000700c0060000000000006560000000000010000 .black)) : Safe .white (position 0x4000000000000000700c0060000000000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x4000000000000000700c0060000000000006560000000000010000 .black)⟩]) (by decide) (.cons h8355 .nil)

theorem step8357 (h8336 : Safe .white (position 0x4000000000000000000c0060000000000076060000500000010000 .white)) (h8341 : Safe .white (position 0x4000000000000000000c0060000000000706060000500000010000 .white)) (h8348 : Safe .white (position 0x4000000000000000000c0060700000000006060000500000010000 .white)) (h8353 : Safe .white (position 0x4000000000000000070c0060000000000006060000500000010000 .white)) (h8356 : Safe .white (position 0x4000000000000000700c0060000000000006060000500000010000 .white)) : Safe .white (position 0x4000000000000000000c0060070000000006060000500000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x4000000000000000000c0060000000000076060000500000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x4000000000000000000c0060000000000706060000500000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x4000000000000000000c0060700000000006060000500000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x4000000000000000070c0060000000000006060000500000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x4000000000000000700c0060000000000006060000500000010000 .white)⟩]) (by decide) (.cons h8336 (.cons h8341 (.cons h8348 (.cons h8353 (.cons h8356 .nil)))))

theorem step8358 (h8357 : Safe .white (position 0x4000000000000000000c0060070000000006060000500000010000 .black)) : Safe .white (position 0x4000000000000000000c0060070000005006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x4000000000000000000c0060070000000006060000500000010000 .black)⟩]) (by decide) (.cons h8357 .nil)

theorem step8359  : Safe .white (position 0x4000000000000000000c7060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessEarlierStrategy
