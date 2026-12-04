import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step8560 (h8559 : Safe .white (position 0xc000000060670000000006060004000005010000 .black)) : Safe .white (position 0xc000000060670400000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0xc000000060670000000006060004000005010000 .black)⟩]) (by decide) (.cons h8559 .nil)

theorem step8561  : Safe .white (position 0xc000000060000000000706060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8562  : Safe .white (position 0xc000000060000000070006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8563  : Safe .white (position 0xc000000060070000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8564  : Safe .white (position 0xc007000060000000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8565  : Safe .white (position 0xc070000060000000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8566 (h8561 : Safe .white (position 0xc000000060000000000706060004000005010000 .white)) (h8562 : Safe .white (position 0xc000000060000000070006060004000005010000 .white)) (h8563 : Safe .white (position 0xc000000060070000000006060004000005010000 .white)) (h8564 : Safe .white (position 0xc007000060000000000006060004000005010000 .white)) (h8565 : Safe .white (position 0xc070000060000000000006060004000005010000 .white)) : Safe .white (position 0xc000000060700000000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc000000060000000000706060004000005010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc000000060000000070006060004000005010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc000000060070000000006060004000005010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0xc007000060000000000006060004000005010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0xc070000060000000000006060004000005010000 .white)⟩]) (by decide) (.cons h8561 (.cons h8562 (.cons h8563 (.cons h8564 (.cons h8565 .nil)))))

theorem step8567 (h8566 : Safe .white (position 0xc000000060700000000006060004000005010000 .black)) : Safe .white (position 0xc000000060700400000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0xc000000060700000000006060004000005010000 .black)⟩]) (by decide) (.cons h8566 .nil)

theorem step8568  : Safe .white (position 0x40000000000000c000000060600000070006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8569  : Safe .white (position 0x40000000000000c000000060700000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8570  : Safe .white (position 0x40000000000000c000000070600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8571  : Safe .white (position 0x40000000000000c070000060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8572 (h8568 : Safe .white (position 0x40000000000000c000000060600000070006060000000005010000 .white)) (h8569 : Safe .white (position 0x40000000000000c000000060700000000006060000000005010000 .white)) (h8570 : Safe .white (position 0x40000000000000c000000070600000000006060000000005010000 .white)) (h8571 : Safe .white (position 0x40000000000000c070000060600000000006060000000005010000 .white)) : Safe .white (position 0x40000000000000c000000067600000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x40000000000000c000000060600000070006060000000005010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x40000000000000c000000060700000000006060000000005010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x40000000000000c000000070600000000006060000000005010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x40000000000000c070000060600000000006060000000005010000 .white)⟩]) (by decide) (.cons h8568 (.cons h8569 (.cons h8570 (.cons h8571 .nil))))

theorem step8573 (h8572 : Safe .white (position 0x40000000000000c000000067600000000006060000000005010000 .black)) : Safe .white (position 0xc000000067600400000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(5,6),none⟩,some (position 0x40000000000000c000000067600000000006060000000005010000 .black)⟩]) (by decide) (.cons h8572 .nil)

theorem step8574 (h8560 : Safe .white (position 0xc000000060670400000006060000000005010000 .white)) (h8567 : Safe .white (position 0xc000000060700400000006060000000005010000 .white)) (h8573 : Safe .white (position 0xc000000067600400000006060000000005010000 .white)) (h3602 : Safe .white (position 0x700000c000000060600400000006060000000005010000 .white)) (h6661 : Safe .white (position 0x7000000c000000060600400000006060000000005010000 .white)) : Safe .white (position 0xc070000060600400000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc000000060670400000006060000000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc000000060700400000006060000000005010000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0xc000000067600400000006060000000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c000000060600400000006060000000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c000000060600400000006060000000005010000 .white)⟩]) (by decide) (.cons h8560 (.cons h8567 (.cons h8573 (.cons h3602 (.cons h6661 .nil)))))

theorem step8575 (h8574 : Safe .white (position 0xc070000060600400000006060000000005010000 .black)) : Safe .white (position 0xc070000060600c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,some (position 0xc070000060600400000006060000000005010000 .black)⟩]) (by decide) (.cons h8574 .nil)

theorem step8576 (h8010 : Safe .white (position 0xc0000c0060670000000006060004000005010000 .white)) (h8552 : Safe .white (position 0xc0000c0060700000000006060004000005010000 .white)) (h6435 : Safe .white (position 0x70000c0000c0060600000000006060004000005010000 .white)) (h8557 : Safe .white (position 0x700000c0000c0060600000000006060004000005010000 .white)) (h6628 : Safe .white (position 0x7000000c0000c0060600000000006060004000005010000 .white)) (h8575 : Safe .white (position 0xc070000060600c00000006060004000005010000 .white)) : Safe .white (position 0xc0700c0060600000000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc0000c0060670000000006060004000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc0000c0060700000000006060004000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c0000c0060600000000006060004000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c0000c0060600000000006060004000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c0000c0060600000000006060004000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0xc070000060600c00000006060004000005010000 .white)⟩]) (by decide) (.cons h8010 (.cons h8552 (.cons h6435 (.cons h8557 (.cons h6628 (.cons h8575 .nil))))))

theorem step8577 (h8576 : Safe .white (position 0xc0700c0060600000000006060004000005010000 .black)) : Safe .white (position 0x4c0700c0060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc0700c0060600000000006060004000005010000 .black)⟩]) (by decide) (.cons h8576 .nil)

theorem step8578  : Safe .white (position 0x60600c00000006060004500700010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8579 (h7764 : Safe .white (position 0xc0060600000000006060004500000010007 .white)) (h7781 : Safe .white (position 0xc0060600000000006060004507000010000 .white)) (h7796 : Safe .white (position 0xc0060600000000006070004500000010000 .white)) (h8578 : Safe .white (position 0x60600c00000006060004500700010000 .white)) : Safe .white (position 0xc0060600000000006060004500700010000 .black) :=
  node_sound (es := [⟨⟨(0,1),(0,0),none⟩,some (position 0xc0060600000000006060004500000010007 .white)⟩, ⟨⟨(0,1),(1,1),none⟩,some (position 0xc0060600000000006060004507000010000 .white)⟩, ⟨⟨(0,1),(0,2),none⟩,some (position 0xc0060600000000006070004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60600c00000006060004500700010000 .white)⟩]) (by decide) (.cons h7764 (.cons h7781 (.cons h7796 (.cons h8578 .nil))))

theorem step8580 (h8579 : Safe .white (position 0xc0060600000000006060004500700010000 .black)) : Safe .white (position 0xc0060600000005006060004000700010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0060600000000006060004500700010000 .black)⟩]) (by decide) (.cons h8579 .nil)

theorem step8581  : Safe .white (position 0x60600c00000006560004000000010070 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8582 (h7761 : Safe .white (position 0xc0060600000000006560004000700010000 .white)) (h7762 : Safe .white (position 0xc0060600000000006560004007000010000 .white)) (h7765 : Safe .white (position 0xc0060600000000006560004070000010000 .white)) (h8581 : Safe .white (position 0x60600c00000006560004000000010070 .white)) : Safe .white (position 0xc0060600000000006560004000000010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,1),none⟩,some (position 0xc0060600000000006560004000700010000 .white)⟩, ⟨⟨(1,0),(1,1),none⟩,some (position 0xc0060600000000006560004007000010000 .white)⟩, ⟨⟨(1,0),(2,1),none⟩,some (position 0xc0060600000000006560004070000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60600c00000006560004000000010070 .white)⟩]) (by decide) (.cons h7761 (.cons h7762 (.cons h7765 (.cons h8581 .nil))))

theorem step8583 (h8582 : Safe .white (position 0xc0060600000000006560004000000010070 .black)) : Safe .white (position 0xc0060605000000006060004000000010070 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0xc0060600000000006560004000000010070 .black)⟩]) (by decide) (.cons h8582 .nil)

theorem step8584 (h7766 : Safe .white (position 0xc0060600000000006560004000000010700 .black)) : Safe .white (position 0xc0060605000000006060004000000010700 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0xc0060600000000006560004000000010700 .black)⟩]) (by decide) (.cons h7766 .nil)

theorem step8585  : Safe .white (position 0x5000000000c0060600000000006060004000000010007 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8586  : Safe .white (position 0x5000000000c0060600000000006060004000000010070 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8587  : Safe .white (position 0x5000000000c0060600000000006060004000000010700 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8588  : Safe .white (position 0x5000000000c0060600000000006060004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8589  : Safe .white (position 0x5000000000c0060600000000006060004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8590  : Safe .white (position 0x5000000000c0060600000000006070004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8591  : Safe .white (position 0x5000000000c0060600000000006760004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8592  : Safe .white (position 0x5000000000c0060600000000007060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8593  : Safe .white (position 0x500000000000060600c00000006060004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8594 (h8585 : Safe .white (position 0x5000000000c0060600000000006060004000000010007 .white)) (h8586 : Safe .white (position 0x5000000000c0060600000000006060004000000010070 .white)) (h8587 : Safe .white (position 0x5000000000c0060600000000006060004000000010700 .white)) (h8588 : Safe .white (position 0x5000000000c0060600000000006060004000700010000 .white)) (h8589 : Safe .white (position 0x5000000000c0060600000000006060004070000010000 .white)) (h8590 : Safe .white (position 0x5000000000c0060600000000006070004000000010000 .white)) (h8591 : Safe .white (position 0x5000000000c0060600000000006760004000000010000 .white)) (h8592 : Safe .white (position 0x5000000000c0060600000000007060004000000010000 .white)) (h8593 : Safe .white (position 0x500000000000060600c00000006060004007000010000 .white)) : Safe .white (position 0x5000000000c0060600000000006060004007000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x5000000000c0060600000000006060004000000010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x5000000000c0060600000000006060004000000010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x5000000000c0060600000000006060004000000010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x5000000000c0060600000000006060004000700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x5000000000c0060600000000006060004070000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x5000000000c0060600000000006070004000000010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x5000000000c0060600000000006760004000000010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0x5000000000c0060600000000007060004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x500000000000060600c00000006060004007000010000 .white)⟩]) (by decide) (.cons h8585 (.cons h8586 (.cons h8587 (.cons h8588 (.cons h8589 (.cons h8590 (.cons h8591 (.cons h8592 (.cons h8593 .nil)))))))))

theorem step8595 (h8594 : Safe .white (position 0x5000000000c0060600000000006060004007000010000 .black)) : Safe .white (position 0xc0060605000000006060004007000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(4,5),none⟩,some (position 0x5000000000c0060600000000006060004007000010000 .black)⟩]) (by decide) (.cons h8594 .nil)

theorem step8596  : Safe .white (position 0x5000000000c0060600000000000060004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8597  : Safe .white (position 0x5000000000c0060600000000000060004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8598  : Safe .white (position 0x5000000000c0060600000000000760004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8599  : Safe .white (position 0x500000000000060600c00000007060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8600 (h8596 : Safe .white (position 0x5000000000c0060600000000000060004007000010000 .white)) (h8597 : Safe .white (position 0x5000000000c0060600000000000060004070000010000 .white)) (h8598 : Safe .white (position 0x5000000000c0060600000000000760004000000010000 .white)) (h8599 : Safe .white (position 0x500000000000060600c00000007060004000000010000 .white)) : Safe .white (position 0x5000000000c0060600000000007060004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x5000000000c0060600000000000060004007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x5000000000c0060600000000000060004070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x5000000000c0060600000000000760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x500000000000060600c00000007060004000000010000 .white)⟩]) (by decide) (.cons h8596 (.cons h8597 (.cons h8598 (.cons h8599 .nil))))

theorem step8601 (h8600 : Safe .white (position 0x5000000000c0060600000000007060004000000010000 .black)) : Safe .white (position 0xc0060605000000007060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(4,5),none⟩,some (position 0x5000000000c0060600000000007060004000000010000 .black)⟩]) (by decide) (.cons h8600 .nil)

theorem step8602  : Safe .white (position 0x6060c000000006060004070000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8603 (h8583 : Safe .white (position 0xc0060605000000006060004000000010070 .white)) (h8584 : Safe .white (position 0xc0060605000000006060004000000010700 .white)) (h8595 : Safe .white (position 0xc0060605000000006060004007000010000 .white)) (h8601 : Safe .white (position 0xc0060605000000007060004000000010000 .white)) (h8602 : Safe .white (position 0x6060c000000006060004070000010000 .white)) : Safe .white (position 0xc0060605000000006060004070000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0xc0060605000000006060004000000010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0xc0060605000000006060004000000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0xc0060605000000006060004007000010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0xc0060605000000007060004000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x6060c000000006060004070000010000 .white)⟩]) (by decide) (.cons h8583 (.cons h8584 (.cons h8595 (.cons h8601 (.cons h8602 .nil)))))

theorem step8604 (h8603 : Safe .white (position 0xc0060605000000006060004070000010000 .black)) : Safe .white (position 0xc0060600000005006060004070000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,3),none⟩,some (position 0xc0060605000000006060004070000010000 .black)⟩]) (by decide) (.cons h8603 .nil)

theorem step8605  : Safe .white (position 0xc0060650000000006000004000000010007 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8606  : Safe .white (position 0xc0060650000000006000004000000010070 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8607  : Safe .white (position 0x60650c00000006000004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8608 (h8605 : Safe .white (position 0xc0060650000000006000004000000010007 .white)) (h8606 : Safe .white (position 0xc0060650000000006000004000000010070 .white)) (h7791 : Safe .white (position 0xc0060650000000006000004007000010000 .white)) (h7771 : Safe .white (position 0xc0060650000000006070004000000010000 .white)) (h7792 : Safe .white (position 0xc0060650000000006700004000000010000 .white)) (h8607 : Safe .white (position 0x60650c00000006000004000700010000 .white)) : Safe .white (position 0xc0060650000000006000004000700010000 .black) :=
  node_sound (es := [⟨⟨(0,1),(0,0),none⟩,some (position 0xc0060650000000006000004000000010007 .white)⟩, ⟨⟨(0,1),(1,0),none⟩,some (position 0xc0060650000000006000004000000010070 .white)⟩, ⟨⟨(0,1),(1,1),none⟩,some (position 0xc0060650000000006000004007000010000 .white)⟩, ⟨⟨(0,1),(0,2),none⟩,some (position 0xc0060650000000006070004000000010000 .white)⟩, ⟨⟨(0,1),(1,2),none⟩,some (position 0xc0060650000000006700004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60650c00000006000004000700010000 .white)⟩]) (by decide) (.cons h8605 (.cons h8606 (.cons h7791 (.cons h7771 (.cons h7792 (.cons h8607 .nil))))))

theorem step8609 (h8608 : Safe .white (position 0xc0060650000000006000004000700010000 .black)) : Safe .white (position 0xc0060600000000006000004500700010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0xc0060650000000006000004000700010000 .black)⟩]) (by decide) (.cons h8608 .nil)

theorem step8610  : Safe .white (position 0xc0060650000000006000004000000010700 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8611  : Safe .white (position 0xc0060650000000006000004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8612  : Safe .white (position 0x60650c00000006000004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8613 (h8605 : Safe .white (position 0xc0060650000000006000004000000010007 .white)) (h8606 : Safe .white (position 0xc0060650000000006000004000000010070 .white)) (h8610 : Safe .white (position 0xc0060650000000006000004000000010700 .white)) (h7790 : Safe .white (position 0xc0060650000000006000004000700010000 .white)) (h8611 : Safe .white (position 0xc0060650000000006000004070000010000 .white)) (h7771 : Safe .white (position 0xc0060650000000006070004000000010000 .white)) (h7792 : Safe .white (position 0xc0060650000000006700004000000010000 .white)) (h8612 : Safe .white (position 0x60650c00000006000004007000010000 .white)) : Safe .white (position 0xc0060650000000006000004007000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0xc0060650000000006000004000000010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0xc0060650000000006000004000000010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0xc0060650000000006000004000000010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0xc0060650000000006000004000700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0xc0060650000000006000004070000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0xc0060650000000006070004000000010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0xc0060650000000006700004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60650c00000006000004007000010000 .white)⟩]) (by decide) (.cons h8605 (.cons h8606 (.cons h8610 (.cons h7790 (.cons h8611 (.cons h7771 (.cons h7792 (.cons h8612 .nil))))))))

theorem step8614 (h8613 : Safe .white (position 0xc0060650000000006000004007000010000 .black)) : Safe .white (position 0xc0060600000000006000004507000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0xc0060650000000006000004007000010000 .black)⟩]) (by decide) (.cons h8613 .nil)

theorem step8615  : Safe .white (position 0xc0760650000000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8616  : Safe .white (position 0x60650c07000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8617 (h7771 : Safe .white (position 0xc0060650000000006070004000000010000 .white)) (h7792 : Safe .white (position 0xc0060650000000006700004000000010000 .white)) (h8615 : Safe .white (position 0xc0760650000000006000004000000010000 .white)) (h8616 : Safe .white (position 0x60650c07000006000004000000010000 .white)) : Safe .white (position 0xc0060650007000006000004000000010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0xc0060650000000006070004000000010000 .white)⟩, ⟨⟨(0,3),(1,2),none⟩,some (position 0xc0060650000000006700004000000010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0xc0760650000000006000004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60650c07000006000004000000010000 .white)⟩]) (by decide) (.cons h7771 (.cons h7792 (.cons h8615 (.cons h8616 .nil))))

theorem step8618 (h8617 : Safe .white (position 0xc0060650007000006000004000000010000 .black)) : Safe .white (position 0xc0060600007000006000004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0xc0060650007000006000004000000010000 .black)⟩]) (by decide) (.cons h8617 .nil)

theorem step8619  : Safe .white (position 0x60600c00000006070004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8620 (h8609 : Safe .white (position 0xc0060600000000006000004500700010000 .white)) (h8614 : Safe .white (position 0xc0060600000000006000004507000010000 .white)) (h8618 : Safe .white (position 0xc0060600007000006000004500000010000 .white)) (h8619 : Safe .white (position 0x60600c00000006070004500000010000 .white)) : Safe .white (position 0xc0060600000000006070004500000010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0xc0060600000000006000004500700010000 .white)⟩, ⟨⟨(0,2),(1,1),none⟩,some (position 0xc0060600000000006000004507000010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0xc0060600007000006000004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60600c00000006070004500000010000 .white)⟩]) (by decide) (.cons h8609 (.cons h8614 (.cons h8618 (.cons h8619 .nil))))

theorem step8621 (h8620 : Safe .white (position 0xc0060600000000006070004500000010000 .black)) : Safe .white (position 0xc0060600000005006070004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0060600000000006070004500000010000 .black)⟩]) (by decide) (.cons h8620 .nil)

theorem step8622  : Safe .white (position 0xc0060600007000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8623 (h8622 : Safe .white (position 0xc0060600007000006560004000000010000 .white)) (h7926 : Safe .white (position 0x7000000c0060600000000006560004000000010000 .white)) : Safe .white (position 0xc0760600000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(0,4),(0,3),none⟩,some (position 0xc0060600007000006560004000000010000 .white)⟩, ⟨⟨(0,4),(1,5),none⟩,some (position 0x7000000c0060600000000006560004000000010000 .white)⟩]) (by decide) (.cons h8622 (.cons h7926 .nil))

theorem step8624 (h8623 : Safe .white (position 0xc0760600000000006560004000000010000 .black)) : Safe .white (position 0xc0760600000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0xc0760600000000006560004000000010000 .black)⟩]) (by decide) (.cons h8623 .nil)

theorem step8625  : Safe .white (position 0x60600c07000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8626 (h7796 : Safe .white (position 0xc0060600000000006070004500000010000 .white)) (h8624 : Safe .white (position 0xc0760600000000006060004500000010000 .white)) (h8625 : Safe .white (position 0x60600c07000006060004500000010000 .white)) : Safe .white (position 0xc0060600007000006060004500000010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0xc0060600000000006070004500000010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0xc0760600000000006060004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60600c07000006060004500000010000 .white)⟩]) (by decide) (.cons h7796 (.cons h8624 (.cons h8625 .nil)))

theorem step8627 (h8626 : Safe .white (position 0xc0060600007000006060004500000010000 .black)) : Safe .white (position 0xc0060600007005006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0060600007000006060004500000010000 .black)⟩]) (by decide) (.cons h8626 .nil)

theorem step8628  : Safe .white (position 0x60600c00005006760004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8629 (h8580 : Safe .white (position 0xc0060600000005006060004000700010000 .white)) (h7805 : Safe .white (position 0xc0060600000005006060004007000010000 .white)) (h8604 : Safe .white (position 0xc0060600000005006060004070000010000 .white)) (h8621 : Safe .white (position 0xc0060600000005006070004000000010000 .white)) (h7831 : Safe .white (position 0xc0060600000005007060004000000010000 .white)) (h8627 : Safe .white (position 0xc0060600007005006060004000000010000 .white)) (h8628 : Safe .white (position 0x60600c00005006760004000000010000 .white)) : Safe .white (position 0xc0060600000005006760004000000010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0xc0060600000005006060004000700010000 .white)⟩, ⟨⟨(1,2),(1,1),none⟩,some (position 0xc0060600000005006060004007000010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0xc0060600000005006060004070000010000 .white)⟩, ⟨⟨(1,2),(0,2),none⟩,some (position 0xc0060600000005006070004000000010000 .white)⟩, ⟨⟨(1,2),(2,2),none⟩,some (position 0xc0060600000005007060004000000010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0xc0060600007005006060004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60600c00005006760004000000010000 .white)⟩]) (by decide) (.cons h8580 (.cons h7805 (.cons h8604 (.cons h8621 (.cons h7831 (.cons h8627 (.cons h8628 .nil)))))))

theorem step8630 (h8629 : Safe .white (position 0xc0060600000005006760004000000010000 .black)) : Safe .white (position 0xc0060600000000006760004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(5,2),none⟩,some (position 0xc0060600000005006760004000000010000 .black)⟩]) (by decide) (.cons h8629 .nil)

theorem step8631 (h7886 : Safe .white (position 0x7c0060600000000006560004000000010000 .black)) : Safe .white (position 0x7c0060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x7c0060600000000006560004000000010000 .black)⟩]) (by decide) (.cons h7886 .nil)

theorem step8632  : Safe .white (position 0x70000000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8633  : Safe .white (position 0x700000000060600c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8634 (h7882 : Safe .white (position 0x70000000c0060600000000006560004000000010000 .white)) (h8632 : Safe .white (position 0x70000000000000c0060600000000006560004000000010000 .white)) (h7927 : Safe .white (position 0x700000000000000c0060600000000006560004000000010000 .white)) (h7928 : Safe .white (position 0x7000000000000000c0060600000000006560004000000010000 .white)) (h8633 : Safe .white (position 0x700000000060600c00000006560004000000010000 .white)) : Safe .white (position 0x7000000c0060600000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(2,5),none⟩,some (position 0x70000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x70000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(1,5),(1,6),none⟩,some (position 0x700000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x7000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700000000060600c00000006560004000000010000 .white)⟩]) (by decide) (.cons h7882 (.cons h8632 (.cons h7927 (.cons h7928 (.cons h8633 .nil)))))

theorem step8635 (h8634 : Safe .white (position 0x7000000c0060600000000006560004000000010000 .black)) : Safe .white (position 0x7000000c0060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x7000000c0060600000000006560004000000010000 .black)⟩]) (by decide) (.cons h8634 .nil)

theorem step8636  : Safe .white (position 0x70000000000060600c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8637 (h7925 : Safe .white (position 0x7c0060600000000006560004000000010000 .white)) (h7882 : Safe .white (position 0x70000000c0060600000000006560004000000010000 .white)) (h7884 : Safe .white (position 0x7000000000c0060600000000006560004000000010000 .white)) (h7928 : Safe .white (position 0x7000000000000000c0060600000000006560004000000010000 .white)) (h7929 : Safe .white (position 0x70000000000000000c0060600000000006560004000000010000 .white)) (h7942 : Safe .white (position 0x700000000000000000c0060600000000006560004000000010000 .white)) (h8636 : Safe .white (position 0x70000000000060600c00000006560004000000010000 .white)) : Safe .white (position 0x700000000c0060600000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0x7c0060600000000006560004000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x70000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x7000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000000000060600c00000006560004000000010000 .white)⟩]) (by decide) (.cons h7925 (.cons h7882 (.cons h7884 (.cons h7928 (.cons h7929 (.cons h7942 (.cons h8636 .nil)))))))

theorem step8638 (h8637 : Safe .white (position 0x700000000c0060600000000006560004000000010000 .black)) : Safe .white (position 0x700000000c0060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x700000000c0060600000000006560004000000010000 .black)⟩]) (by decide) (.cons h8637 .nil)

theorem step8639  : Safe .white (position 0x7000000000000000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8640  : Safe .white (position 0x70000000000000000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8641  : Safe .white (position 0x700000000000000000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8642  : Safe .white (position 0x70000000000000000060600c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8643 (h7926 : Safe .white (position 0x7000000c0060600000000006560004000000010000 .white)) (h7882 : Safe .white (position 0x70000000c0060600000000006560004000000010000 .white)) (h8632 : Safe .white (position 0x70000000000000c0060600000000006560004000000010000 .white)) (h7928 : Safe .white (position 0x7000000000000000c0060600000000006560004000000010000 .white)) (h8639 : Safe .white (position 0x7000000000000000000000c0060600000000006560004000000010000 .white)) (h8640 : Safe .white (position 0x70000000000000000000000c0060600000000006560004000000010000 .white)) (h8641 : Safe .white (position 0x700000000000000000000000c0060600000000006560004000000010000 .white)) (h8642 : Safe .white (position 0x70000000000000000060600c00000006560004000000010000 .white)) : Safe .white (position 0x700000000000000c0060600000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(1,6),(1,5),none⟩,some (position 0x7000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(1,6),(2,5),none⟩,some (position 0x70000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(1,6),(0,6),none⟩,some (position 0x70000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(1,6),(2,6),none⟩,some (position 0x7000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(1,6),(0,7),none⟩,some (position 0x7000000000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(1,6),(1,7),none⟩,some (position 0x70000000000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(1,6),(2,7),none⟩,some (position 0x700000000000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000000000000000060600c00000006560004000000010000 .white)⟩]) (by decide) (.cons h7926 (.cons h7882 (.cons h8632 (.cons h7928 (.cons h8639 (.cons h8640 (.cons h8641 (.cons h8642 .nil))))))))

theorem step8644 (h8643 : Safe .white (position 0x700000000000000c0060600000000006560004000000010000 .black)) : Safe .white (position 0x700000000000000c0060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x700000000000000c0060600000000006560004000000010000 .black)⟩]) (by decide) (.cons h8643 .nil)

theorem step8645  : Safe .white (position 0x5007000000c0060600000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8646  : Safe .white (position 0x5070000000c0060600000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8647  : Safe .white (position 0x5700000000c0060600000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8648  : Safe .white (position 0x700005000000000c0060600000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8649  : Safe .white (position 0x70000005000000000c0060600000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8650  : Safe .white (position 0x70000000000005000000000c0060600000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8651  : Safe .white (position 0x700000000000005000000000c0060600000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8652 (h8645 : Safe .white (position 0x5007000000c0060600000000006060004000000010000 .white)) (h8646 : Safe .white (position 0x5070000000c0060600000000006060004000000010000 .white)) (h8647 : Safe .white (position 0x5700000000c0060600000000006060004000000010000 .white)) (h8648 : Safe .white (position 0x700005000000000c0060600000000006060004000000010000 .white)) (h8649 : Safe .white (position 0x70000005000000000c0060600000000006060004000000010000 .white)) (h8650 : Safe .white (position 0x70000000000005000000000c0060600000000006060004000000010000 .white)) (h8651 : Safe .white (position 0x700000000000005000000000c0060600000000006060004000000010000 .white)) : Safe .white (position 0x7000005000000000c0060600000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(1,5),none⟩,some (position 0x5007000000c0060600000000006060004000000010000 .white)⟩, ⟨⟨(2,6),(2,5),none⟩,some (position 0x5070000000c0060600000000006060004000000010000 .white)⟩, ⟨⟨(2,6),(3,5),none⟩,some (position 0x5700000000c0060600000000006060004000000010000 .white)⟩, ⟨⟨(2,6),(1,6),none⟩,some (position 0x700005000000000c0060600000000006060004000000010000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x70000005000000000c0060600000000006060004000000010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x70000000000005000000000c0060600000000006060004000000010000 .white)⟩, ⟨⟨(2,6),(2,7),none⟩,some (position 0x700000000000005000000000c0060600000000006060004000000010000 .white)⟩]) (by decide) (.cons h8645 (.cons h8646 (.cons h8647 (.cons h8648 (.cons h8649 (.cons h8650 (.cons h8651 .nil)))))))

theorem step8653 (h8652 : Safe .white (position 0x7000005000000000c0060600000000006060004000000010000 .black)) : Safe .white (position 0x7000000000000000c0060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(4,5),none⟩,some (position 0x7000005000000000c0060600000000006060004000000010000 .black)⟩]) (by decide) (.cons h8652 .nil)

theorem step8654  : Safe .white (position 0x7000000000000000000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8655  : Safe .white (position 0x70000000000000000000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8656  : Safe .white (position 0x7000000000000000000060600c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8657 (h7882 : Safe .white (position 0x70000000c0060600000000006560004000000010000 .white)) (h7883 : Safe .white (position 0x700000000c0060600000000006560004000000010000 .white)) (h7884 : Safe .white (position 0x7000000000c0060600000000006560004000000010000 .white)) (h7928 : Safe .white (position 0x7000000000000000c0060600000000006560004000000010000 .white)) (h7942 : Safe .white (position 0x700000000000000000c0060600000000006560004000000010000 .white)) (h8641 : Safe .white (position 0x700000000000000000000000c0060600000000006560004000000010000 .white)) (h8654 : Safe .white (position 0x7000000000000000000000000c0060600000000006560004000000010000 .white)) (h8655 : Safe .white (position 0x70000000000000000000000000c0060600000000006560004000000010000 .white)) (h8656 : Safe .white (position 0x7000000000000000000060600c00000006560004000000010000 .white)) : Safe .white (position 0x70000000000000000c0060600000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,5),none⟩,some (position 0x70000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(3,6),(3,5),none⟩,some (position 0x700000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x7000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x7000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(3,6),(4,6),none⟩,some (position 0x700000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(3,6),(2,7),none⟩,some (position 0x700000000000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x7000000000000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(3,6),(4,7),none⟩,some (position 0x70000000000000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7000000000000000000060600c00000006560004000000010000 .white)⟩]) (by decide) (.cons h7882 (.cons h7883 (.cons h7884 (.cons h7928 (.cons h7942 (.cons h8641 (.cons h8654 (.cons h8655 (.cons h8656 .nil)))))))))

theorem step8658 (h8657 : Safe .white (position 0x70000000000000000c0060600000000006560004000000010000 .black)) : Safe .white (position 0x70000000000000000c0060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x70000000000000000c0060600000000006560004000000010000 .black)⟩]) (by decide) (.cons h8657 .nil)

theorem step8659  : Safe .white (position 0x700000000006060c000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessEarlierStrategy
