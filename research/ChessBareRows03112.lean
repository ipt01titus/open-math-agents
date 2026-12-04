import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step3112 (h3111 : Safe .white (position 0x700000c000040060000006000006000004000005010000 .black)) : Safe .white (position 0x700000c000040060000006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x700000c000040060000006000006000004000005010000 .black)⟩]) (by decide) (.cons h3111 .nil)

theorem step3113 (h452 : Safe .white (position 0xc000040060070006000006000000000005410000 .white)) (h437 : Safe .white (position 0xc000040060700006000006000000000005410000 .white)) (h3101 : Safe .white (position 0xc000740060000006000006000000000005410000 .white)) (h461 : Safe .white (position 0xc070040060000006000006000000000005410000 .white)) (h3109 : Safe .white (position 0x70000c000040060000006000006000000000005410000 .white)) (h3112 : Safe .white (position 0x700000c000040060000006000006000000000005410000 .white)) : Safe .white (position 0xc007040060000006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0xc000040060070006000006000000000005410000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0xc000040060700006000006000000000005410000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0xc000740060000006000006000000000005410000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0xc070040060000006000006000000000005410000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x70000c000040060000006000006000000000005410000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x700000c000040060000006000006000000000005410000 .white)⟩]) (by decide) (.cons h452 (.cons h437 (.cons h3101 (.cons h461 (.cons h3109 (.cons h3112 .nil))))))

theorem step3114 (h3113 : Safe .white (position 0xc007040060000006000006000000000005410000 .black)) : Safe .white (position 0xc0070c0060000046000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,some (position 0xc007040060000006000006000000000005410000 .black)⟩]) (by decide) (.cons h3113 .nil)

theorem step3115  : Safe .white (position 0x70000000c000040060000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3116  : Safe .white (position 0x7000000000000000c000040060000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3117 (h435 : Safe .white (position 0xc070040060000006000006000004000005010000 .white)) (h456 : Safe .white (position 0x700000c000040060000006000006000004000005010000 .white)) (h3115 : Safe .white (position 0x70000000c000040060000006000006000004000005010000 .white)) (h3107 : Safe .white (position 0x70000000000000c000040060000006000006000004000005010000 .white)) (h3110 : Safe .white (position 0x700000000000000c000040060000006000006000004000005010000 .white)) (h3116 : Safe .white (position 0x7000000000000000c000040060000006000006000004000005010000 .white)) : Safe .white (position 0x7000000c000040060000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0xc070040060000006000006000004000005010000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x700000c000040060000006000006000004000005010000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x70000000c000040060000006000006000004000005010000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x70000000000000c000040060000006000006000004000005010000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x700000000000000c000040060000006000006000004000005010000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x7000000000000000c000040060000006000006000004000005010000 .white)⟩]) (by decide) (.cons h435 (.cons h456 (.cons h3115 (.cons h3107 (.cons h3110 (.cons h3116 .nil))))))

theorem step3118 (h3117 : Safe .white (position 0x7000000c000040060000006000006000004000005010000 .black)) : Safe .white (position 0x7000000c000040060000006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x7000000c000040060000006000006000004000005010000 .black)⟩]) (by decide) (.cons h3117 .nil)

theorem step3119 (h452 : Safe .white (position 0xc000040060070006000006000000000005410000 .white)) (h437 : Safe .white (position 0xc000040060700006000006000000000005410000 .white)) (h454 : Safe .white (position 0xc000040067000006000006000000000005410000 .white)) (h458 : Safe .white (position 0xc007040060000006000006000000000005410000 .white)) (h3109 : Safe .white (position 0x70000c000040060000006000006000000000005410000 .white)) (h3112 : Safe .white (position 0x700000c000040060000006000006000000000005410000 .white)) (h3118 : Safe .white (position 0x7000000c000040060000006000006000000000005410000 .white)) : Safe .white (position 0xc070040060000006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc000040060070006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc000040060700006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0xc000040067000006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0xc007040060000006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c000040060000006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c000040060000006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c000040060000006000006000000000005410000 .white)⟩]) (by decide) (.cons h452 (.cons h437 (.cons h454 (.cons h458 (.cons h3109 (.cons h3112 (.cons h3118 .nil)))))))

theorem step3120 (h3119 : Safe .white (position 0xc070040060000006000006000000000005410000 .black)) : Safe .white (position 0xc0700c0060000046000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,some (position 0xc070040060000006000006000000000005410000 .black)⟩]) (by decide) (.cons h3119 .nil)

theorem step3121  : Safe .white (position 0xc000000060007066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3122 (h3121 : Safe .white (position 0xc000000060007066000000000004000005010000 .white)) (h507 : Safe .white (position 0xc000000060070066000000000004000005010000 .white)) (h501 : Safe .white (position 0xc000000060700066000000000004000005010000 .white)) : Safe .white (position 0xc000000060000066000700000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,3),none⟩,some (position 0xc000000060007066000000000004000005010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0xc000000060070066000000000004000005010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0xc000000060700066000000000004000005010000 .white)⟩]) (by decide) (.cons h3121 (.cons h507 (.cons h501 .nil)))

theorem step3123 (h3122 : Safe .white (position 0xc000000060000066000700000004000005010000 .black)) : Safe .white (position 0xc000000060000066000700000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000060000066000700000004000005010000 .black)⟩]) (by decide) (.cons h3122 .nil)

theorem step3124  : Safe .white (position 0xc000000060000066000000000704000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3125  : Safe .white (position 0xc000000060000066000000007004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3126  : Safe .white (position 0xc000000070000066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3127 (h3124 : Safe .white (position 0xc000000060000066000000000704000005010000 .white)) (h3125 : Safe .white (position 0xc000000060000066000000007004000005010000 .white)) (h501 : Safe .white (position 0xc000000060700066000000000004000005010000 .white)) (h3126 : Safe .white (position 0xc000000070000066000000000004000005010000 .white)) : Safe .white (position 0xc000000060000066070000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0xc000000060000066000000000704000005010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0xc000000060000066000000007004000005010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc000000060700066000000000004000005010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc000000070000066000000000004000005010000 .white)⟩]) (by decide) (.cons h3124 (.cons h3125 (.cons h501 (.cons h3126 .nil))))

theorem step3128 (h3127 : Safe .white (position 0xc000000060000066070000000004000005010000 .black)) : Safe .white (position 0xc000000060000066070000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000060000066070000000004000005010000 .black)⟩]) (by decide) (.cons h3127 .nil)

theorem step3129  : Safe .white (position 0xc000700060000066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3130 (h505 : Safe .white (position 0xc000000060000066000700000004000005010000 .white)) (h3121 : Safe .white (position 0xc000000060007066000000000004000005010000 .white)) (h501 : Safe .white (position 0xc000000060700066000000000004000005010000 .white)) (h3129 : Safe .white (position 0xc000700060000066000000000004000005010000 .white)) (h508 : Safe .white (position 0xc007000060000066000000000004000005010000 .white)) (h509 : Safe .white (position 0xc070000060000066000000000004000005010000 .white)) : Safe .white (position 0xc000000060070066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0xc000000060000066000700000004000005010000 .white)⟩, ⟨⟨(4,3),(3,3),none⟩,some (position 0xc000000060007066000000000004000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0xc000000060700066000000000004000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0xc000700060000066000000000004000005010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0xc007000060000066000000000004000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0xc070000060000066000000000004000005010000 .white)⟩]) (by decide) (.cons h505 (.cons h3121 (.cons h501 (.cons h3129 (.cons h508 (.cons h509 .nil))))))

theorem step3131 (h3130 : Safe .white (position 0xc000000060070066000000000004000005010000 .black)) : Safe .white (position 0xc000000060070066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000060070066000000000004000005010000 .black)⟩]) (by decide) (.cons h3130 .nil)

theorem step3132 (h506 : Safe .white (position 0xc000000060000066070000000004000005010000 .white)) (h501 : Safe .white (position 0xc000000060700066000000000004000005010000 .white)) (h3126 : Safe .white (position 0xc000000070000066000000000004000005010000 .white)) (h509 : Safe .white (position 0xc070000060000066000000000004000005010000 .white)) : Safe .white (position 0xc000000067000066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc000000060000066070000000004000005010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc000000060700066000000000004000005010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc000000070000066000000000004000005010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0xc070000060000066000000000004000005010000 .white)⟩]) (by decide) (.cons h506 (.cons h501 (.cons h3126 (.cons h509 .nil))))

theorem step3133 (h3132 : Safe .white (position 0xc000000067000066000000000004000005010000 .black)) : Safe .white (position 0xc000000067000066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000067000066000000000004000005010000 .black)⟩]) (by decide) (.cons h3132 .nil)

theorem step3134  : Safe .white (position 0x7000c000000060000066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3135  : Safe .white (position 0x70000c000000060000066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3136  : Safe .white (position 0x700000c000000060000066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3137 (h3121 : Safe .white (position 0xc000000060007066000000000004000005010000 .white)) (h507 : Safe .white (position 0xc000000060070066000000000004000005010000 .white)) (h501 : Safe .white (position 0xc000000060700066000000000004000005010000 .white)) (h3129 : Safe .white (position 0xc000700060000066000000000004000005010000 .white)) (h509 : Safe .white (position 0xc070000060000066000000000004000005010000 .white)) (h3134 : Safe .white (position 0x7000c000000060000066000000000004000005010000 .white)) (h3135 : Safe .white (position 0x70000c000000060000066000000000004000005010000 .white)) (h3136 : Safe .white (position 0x700000c000000060000066000000000004000005010000 .white)) : Safe .white (position 0xc007000060000066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(3,3),none⟩,some (position 0xc000000060007066000000000004000005010000 .white)⟩, ⟨⟨(4,4),(4,3),none⟩,some (position 0xc000000060070066000000000004000005010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0xc000000060700066000000000004000005010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0xc000700060000066000000000004000005010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0xc070000060000066000000000004000005010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x7000c000000060000066000000000004000005010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x70000c000000060000066000000000004000005010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x700000c000000060000066000000000004000005010000 .white)⟩]) (by decide) (.cons h3121 (.cons h507 (.cons h501 (.cons h3129 (.cons h509 (.cons h3134 (.cons h3135 (.cons h3136 .nil))))))))

theorem step3138 (h3137 : Safe .white (position 0xc007000060000066000000000004000005010000 .black)) : Safe .white (position 0xc007000060000066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc007000060000066000000000004000005010000 .black)⟩]) (by decide) (.cons h3137 .nil)

theorem step3139  : Safe .white (position 0x7000000c000000060000066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3140 (h507 : Safe .white (position 0xc000000060070066000000000004000005010000 .white)) (h501 : Safe .white (position 0xc000000060700066000000000004000005010000 .white)) (h508 : Safe .white (position 0xc007000060000066000000000004000005010000 .white)) (h3135 : Safe .white (position 0x70000c000000060000066000000000004000005010000 .white)) (h3136 : Safe .white (position 0x700000c000000060000066000000000004000005010000 .white)) (h3139 : Safe .white (position 0x7000000c000000060000066000000000004000005010000 .white)) : Safe .white (position 0xc070000060000066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc000000060070066000000000004000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc000000060700066000000000004000005010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0xc007000060000066000000000004000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c000000060000066000000000004000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c000000060000066000000000004000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c000000060000066000000000004000005010000 .white)⟩]) (by decide) (.cons h507 (.cons h501 (.cons h508 (.cons h3135 (.cons h3136 (.cons h3139 .nil))))))

theorem step3141 (h3140 : Safe .white (position 0xc070000060000066000000000004000005010000 .black)) : Safe .white (position 0xc070000060000066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc070000060000066000000000004000005010000 .black)⟩]) (by decide) (.cons h3140 .nil)

theorem step3142 (h3123 : Safe .white (position 0xc000000060000066000700000000000005410000 .white)) (h3128 : Safe .white (position 0xc000000060000066070000000000000005410000 .white)) (h3131 : Safe .white (position 0xc000000060070066000000000000000005410000 .white)) (h3133 : Safe .white (position 0xc000000067000066000000000000000005410000 .white)) (h3138 : Safe .white (position 0xc007000060000066000000000000000005410000 .white)) (h3141 : Safe .white (position 0xc070000060000066000000000000000005410000 .white)) : Safe .white (position 0xc000000060700066000000000000000005410000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc000000060000066000700000000000005410000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc000000060000066070000000000000005410000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc000000060070066000000000000000005410000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0xc000000067000066000000000000000005410000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0xc007000060000066000000000000000005410000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0xc070000060000066000000000000000005410000 .white)⟩]) (by decide) (.cons h3123 (.cons h3128 (.cons h3131 (.cons h3133 (.cons h3138 (.cons h3141 .nil))))))

theorem step3143 (h3142 : Safe .white (position 0xc000000060700066000000000000000005410000 .black)) : Safe .white (position 0xc0000000607000c6000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,some (position 0xc000000060700066000000000000000005410000 .black)⟩]) (by decide) (.cons h3142 .nil)

theorem step3144 (h539 : Safe .white (position 0xc000000060070046000006000004000005010000 .white)) (h532 : Safe .white (position 0xc000000060700046000006000004000005010000 .white)) : Safe .white (position 0xc000000060000046000706000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0xc000000060070046000006000004000005010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0xc000000060700046000006000004000005010000 .white)⟩]) (by decide) (.cons h539 (.cons h532 .nil))

theorem step3145 (h3144 : Safe .white (position 0xc000000060000046000706000004000005010000 .black)) : Safe .white (position 0xc000000060000446000706000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0xc000000060000046000706000004000005010000 .black)⟩]) (by decide) (.cons h3144 .nil)

theorem step3146  : Safe .white (position 0xc000000060000046000006000704000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3147  : Safe .white (position 0xc000000060000046000006007004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3148  : Safe .white (position 0xc000000070000046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3149 (h3146 : Safe .white (position 0xc000000060000046000006000704000005010000 .white)) (h3147 : Safe .white (position 0xc000000060000046000006007004000005010000 .white)) (h532 : Safe .white (position 0xc000000060700046000006000004000005010000 .white)) (h3148 : Safe .white (position 0xc000000070000046000006000004000005010000 .white)) : Safe .white (position 0xc000000060000046070006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0xc000000060000046000006000704000005010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0xc000000060000046000006007004000005010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc000000060700046000006000004000005010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc000000070000046000006000004000005010000 .white)⟩]) (by decide) (.cons h3146 (.cons h3147 (.cons h532 (.cons h3148 .nil))))

theorem step3150 (h3149 : Safe .white (position 0xc000000060000046070006000004000005010000 .black)) : Safe .white (position 0xc000000060000446070006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0xc000000060000046070006000004000005010000 .black)⟩]) (by decide) (.cons h3149 .nil)

theorem step3151  : Safe .white (position 0xc000700060000046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3152 (h537 : Safe .white (position 0xc000000060000046000706000004000005010000 .white)) (h532 : Safe .white (position 0xc000000060700046000006000004000005010000 .white)) (h3151 : Safe .white (position 0xc000700060000046000006000004000005010000 .white)) (h540 : Safe .white (position 0xc007000060000046000006000004000005010000 .white)) (h541 : Safe .white (position 0xc070000060000046000006000004000005010000 .white)) : Safe .white (position 0xc000000060070046000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0xc000000060000046000706000004000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0xc000000060700046000006000004000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0xc000700060000046000006000004000005010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0xc007000060000046000006000004000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0xc070000060000046000006000004000005010000 .white)⟩]) (by decide) (.cons h537 (.cons h532 (.cons h3151 (.cons h540 (.cons h541 .nil)))))

theorem step3153 (h3152 : Safe .white (position 0xc000000060070046000006000004000005010000 .black)) : Safe .white (position 0xc000000060070446000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0xc000000060070046000006000004000005010000 .black)⟩]) (by decide) (.cons h3152 .nil)

theorem step3154  : Safe .white (position 0x40000000000000c000000060000046070006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3155  : Safe .white (position 0x40000000000000c000000070000046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3156  : Safe .white (position 0x40000000000000c070000060000046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3157 (h3154 : Safe .white (position 0x40000000000000c000000060000046070006000000000005010000 .white)) (h545 : Safe .white (position 0x40000000000000c000000060700046000006000000000005010000 .white)) (h3155 : Safe .white (position 0x40000000000000c000000070000046000006000000000005010000 .white)) (h3156 : Safe .white (position 0x40000000000000c070000060000046000006000000000005010000 .white)) : Safe .white (position 0x40000000000000c000000067000046000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x40000000000000c000000060000046070006000000000005010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x40000000000000c000000060700046000006000000000005010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x40000000000000c000000070000046000006000000000005010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x40000000000000c070000060000046000006000000000005010000 .white)⟩]) (by decide) (.cons h3154 (.cons h545 (.cons h3155 (.cons h3156 .nil))))

theorem step3158 (h3157 : Safe .white (position 0x40000000000000c000000067000046000006000000000005010000 .black)) : Safe .white (position 0xc000000067000446000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(5,6),none⟩,some (position 0x40000000000000c000000067000046000006000000000005010000 .black)⟩]) (by decide) (.cons h3157 .nil)

theorem step3159  : Safe .white (position 0x70000c000000060000046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3160  : Safe .white (position 0x700000c000000060000046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3161 (h539 : Safe .white (position 0xc000000060070046000006000004000005010000 .white)) (h532 : Safe .white (position 0xc000000060700046000006000004000005010000 .white)) (h3151 : Safe .white (position 0xc000700060000046000006000004000005010000 .white)) (h541 : Safe .white (position 0xc070000060000046000006000004000005010000 .white)) (h3159 : Safe .white (position 0x70000c000000060000046000006000004000005010000 .white)) (h3160 : Safe .white (position 0x700000c000000060000046000006000004000005010000 .white)) : Safe .white (position 0xc007000060000046000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0xc000000060070046000006000004000005010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0xc000000060700046000006000004000005010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0xc000700060000046000006000004000005010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0xc070000060000046000006000004000005010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x70000c000000060000046000006000004000005010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x700000c000000060000046000006000004000005010000 .white)⟩]) (by decide) (.cons h539 (.cons h532 (.cons h3151 (.cons h541 (.cons h3159 (.cons h3160 .nil))))))

theorem step3162 (h3161 : Safe .white (position 0xc007000060000046000006000004000005010000 .black)) : Safe .white (position 0xc007000060000446000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0xc007000060000046000006000004000005010000 .black)⟩]) (by decide) (.cons h3161 .nil)

theorem step3163  : Safe .white (position 0x7000000c000000060000046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3164 (h539 : Safe .white (position 0xc000000060070046000006000004000005010000 .white)) (h532 : Safe .white (position 0xc000000060700046000006000004000005010000 .white)) (h540 : Safe .white (position 0xc007000060000046000006000004000005010000 .white)) (h3159 : Safe .white (position 0x70000c000000060000046000006000004000005010000 .white)) (h3160 : Safe .white (position 0x700000c000000060000046000006000004000005010000 .white)) (h3163 : Safe .white (position 0x7000000c000000060000046000006000004000005010000 .white)) : Safe .white (position 0xc070000060000046000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc000000060070046000006000004000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc000000060700046000006000004000005010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0xc007000060000046000006000004000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c000000060000046000006000004000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c000000060000046000006000004000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c000000060000046000006000004000005010000 .white)⟩]) (by decide) (.cons h539 (.cons h532 (.cons h540 (.cons h3159 (.cons h3160 (.cons h3163 .nil))))))

theorem step3165 (h3164 : Safe .white (position 0xc070000060000046000006000004000005010000 .black)) : Safe .white (position 0xc070000060000446000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0xc070000060000046000006000004000005010000 .black)⟩]) (by decide) (.cons h3164 .nil)

theorem step3166 (h3145 : Safe .white (position 0xc000000060000446000706000000000005010000 .white)) (h3150 : Safe .white (position 0xc000000060000446070006000000000005010000 .white)) (h3153 : Safe .white (position 0xc000000060070446000006000000000005010000 .white)) (h3158 : Safe .white (position 0xc000000067000446000006000000000005010000 .white)) (h3162 : Safe .white (position 0xc007000060000446000006000000000005010000 .white)) (h3165 : Safe .white (position 0xc070000060000446000006000000000005010000 .white)) : Safe .white (position 0xc000000060700446000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc000000060000446000706000000000005010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc000000060000446070006000000000005010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc000000060070446000006000000000005010000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0xc000000067000446000006000000000005010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0xc007000060000446000006000000000005010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0xc070000060000446000006000000000005010000 .white)⟩]) (by decide) (.cons h3145 (.cons h3150 (.cons h3153 (.cons h3158 (.cons h3162 (.cons h3165 .nil))))))

theorem step3167 (h3166 : Safe .white (position 0xc000000060700446000006000000000005010000 .black)) : Safe .white (position 0xc000000060700c46000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(2,3),none⟩,some (position 0xc000000060700446000006000000000005010000 .black)⟩]) (by decide) (.cons h3166 .nil)

theorem step3168 (h3088 : Safe .white (position 0xc0000c0060000046000706000000000005410000 .white)) (h3097 : Safe .white (position 0xc0000c0060000046070006000000000005410000 .white)) (h3103 : Safe .white (position 0xc0000c0060070046000006000000000005410000 .white)) (h3105 : Safe .white (position 0xc0000c0067000046000006000000000005410000 .white)) (h3114 : Safe .white (position 0xc0070c0060000046000006000000000005410000 .white)) (h3120 : Safe .white (position 0xc0700c0060000046000006000000000005410000 .white)) (h3143 : Safe .white (position 0xc0000000607000c6000006000000000005410000 .white)) (h3167 : Safe .white (position 0xc000000060700c46000006000000000005410000 .white)) : Safe .white (position 0xc0000c0060700046000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc0000c0060000046000706000000000005410000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc0000c0060000046070006000000000005410000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc0000c0060070046000006000000000005410000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0xc0000c0067000046000006000000000005410000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0xc0070c0060000046000006000000000005410000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0xc0700c0060000046000006000000000005410000 .white)⟩, ⟨⟨(2,4),(1,3),none⟩,some (position 0xc0000000607000c6000006000000000005410000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0xc000000060700c46000006000000000005410000 .white)⟩]) (by decide) (.cons h3088 (.cons h3097 (.cons h3103 (.cons h3105 (.cons h3114 (.cons h3120 (.cons h3143 (.cons h3167 .nil))))))))

theorem step3169 (h3168 : Safe .white (position 0xc0000c0060700046000006000000000005410000 .black)) : Safe .white (position 0xc0000c0460700006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,3),none⟩,some (position 0xc0000c0060700046000006000000000005410000 .black)⟩]) (by decide) (.cons h3168 .nil)

theorem step3170  : Safe .white (position 0xc000040060600006000006000004000075010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3171 (h3170 : Safe .white (position 0xc000040060600006000006000004000075010000 .white)) (h464 : Safe .white (position 0xc000040060600006000006000704000005010000 .white)) (h618 : Safe .white (position 0xc000040060600006070006000004000005010000 .white)) : Safe .white (position 0xc000040060600006000006007004000005010000 .black) :=
  node_sound (es := [⟨⟨(7,1),(7,0),none⟩,some (position 0xc000040060600006000006000004000075010000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0xc000040060600006000006000704000005010000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0xc000040060600006070006000004000005010000 .white)⟩]) (by decide) (.cons h3170 (.cons h464 (.cons h618 .nil)))

theorem step3172 (h3171 : Safe .white (position 0xc000040060600006000006007004000005010000 .black)) : Safe .white (position 0xc000040060600006000006007000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000040060600006000006007004000005010000 .black)⟩]) (by decide) (.cons h3171 .nil)

theorem step3173 (h3172 : Safe .white (position 0xc000040060600006000006007000000005410000 .white)) (h437 : Safe .white (position 0xc000040060700006000006000000000005410000 .white)) (h620 : Safe .white (position 0xc000040067600006000006000000000005410000 .white)) (h471 : Safe .white (position 0xc000040070600006000006000000000005410000 .white)) : Safe .white (position 0xc000040060600006070006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(6,2),(7,1),none⟩,some (position 0xc000040060600006000006007000000005410000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc000040060700006000006000000000005410000 .white)⟩, ⟨⟨(6,2),(6,3),none⟩,some (position 0xc000040067600006000006000000000005410000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc000040070600006000006000000000005410000 .white)⟩]) (by decide) (.cons h3172 (.cons h437 (.cons h620 (.cons h471 .nil))))

theorem step3174 (h3173 : Safe .white (position 0xc000040060600006070006000000000005410000 .black)) : Safe .white (position 0xc0000c0060600046070006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,some (position 0xc000040060600006070006000000000005410000 .black)⟩]) (by decide) (.cons h3173 .nil)

theorem step3175  : Safe .white (position 0xc000040000600006000006000704000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3176  : Safe .white (position 0xc000040000600006000006007004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3177  : Safe .white (position 0xc000040000700006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3178  : Safe .white (position 0x400000000000000000000c0600006000006000704000005010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(7,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3179  : Safe .white (position 0x400000000000000000000c0600006000006007004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(7,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3180  : Safe .white (position 0x400000000000000000000c0700006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(7,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3181  : Safe .white (position 0x40000000000000000000000600006c70006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(7,2),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3182 (h3178 : Safe .white (position 0x400000000000000000000c0600006000006000704000005010000 .white)) (h3179 : Safe .white (position 0x400000000000000000000c0600006000006007004000005010000 .white)) (h3180 : Safe .white (position 0x400000000000000000000c0700006000006000004000005010000 .white)) (h3181 : Safe .white (position 0x40000000000000000000000600006c70006000004000005010000 .white)) : Safe .white (position 0x400000000000000000000c0600006070006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x400000000000000000000c0600006000006000704000005010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x400000000000000000000c0600006000006007004000005010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x400000000000000000000c0700006000006000004000005010000 .white)⟩, ⟨⟨(7,3),(7,2),none⟩,some (position 0x40000000000000000000000600006c70006000004000005010000 .white)⟩]) (by decide) (.cons h3178 (.cons h3179 (.cons h3180 (.cons h3181 .nil))))

theorem step3183 (h3182 : Safe .white (position 0x400000000000000000000c0600006070006000004000005010000 .black)) : Safe .white (position 0x400c0600006070006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(4,6),none⟩,some (position 0x400000000000000000000c0600006070006000004000005010000 .black)⟩]) (by decide) (.cons h3182 .nil)

theorem step3184 (h3175 : Safe .white (position 0xc000040000600006000006000704000005010000 .white)) (h3176 : Safe .white (position 0xc000040000600006000006007004000005010000 .white)) (h3177 : Safe .white (position 0xc000040000700006000006000004000005010000 .white)) (h466 : Safe .white (position 0xc000040070600006000006000004000005010000 .white)) (h3183 : Safe .white (position 0x400c0600006070006000004000005010000 .white)) : Safe .white (position 0xc000040000600006070006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0xc000040000600006000006000704000005010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0xc000040000600006000006007004000005010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc000040000700006000006000004000005010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc000040070600006000006000004000005010000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0x400c0600006070006000004000005010000 .white)⟩]) (by decide) (.cons h3175 (.cons h3176 (.cons h3177 (.cons h466 (.cons h3183 .nil)))))

theorem step3185 (h3184 : Safe .white (position 0xc000040000600006070006000004000005010000 .black)) : Safe .white (position 0xc000040000600006070006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000040000600006070006000004000005010000 .black)⟩]) (by decide) (.cons h3184 .nil)

theorem step3186  : Safe .white (position 0xc070040000600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3187 (h469 : Safe .white (position 0xc000040000600006070006000004000005010000 .white)) (h3177 : Safe .white (position 0xc000040000700006000006000004000005010000 .white)) (h466 : Safe .white (position 0xc000040070600006000006000004000005010000 .white)) (h3186 : Safe .white (position 0xc070040000600006000006000004000005010000 .white)) : Safe .white (position 0xc000040007600006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc000040000600006070006000004000005010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc000040000700006000006000004000005010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc000040070600006000006000004000005010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0xc070040000600006000006000004000005010000 .white)⟩]) (by decide) (.cons h469 (.cons h3177 (.cons h466 (.cons h3186 .nil))))

theorem step3188 (h3187 : Safe .white (position 0xc000040007600006000006000004000005010000 .black)) : Safe .white (position 0xc000040007600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000040007600006000006000004000005010000 .black)⟩]) (by decide) (.cons h3187 .nil)

theorem step3189 (h3185 : Safe .white (position 0xc000040000600006070006000000000005410000 .white)) (h3188 : Safe .white (position 0xc000040007600006000006000000000005410000 .white)) : Safe .white (position 0xc000040070600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0xc000040000600006070006000000000005410000 .white)⟩, ⟨⟨(7,3),(6,3),none⟩,some (position 0xc000040007600006000006000000000005410000 .white)⟩]) (by decide) (.cons h3185 (.cons h3188 .nil))

theorem step3190 (h3189 : Safe .white (position 0xc000040070600006000006000000000005410000 .black)) : Safe .white (position 0xc0000c0070600046000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,some (position 0xc000040070600006000006000000000005410000 .black)⟩]) (by decide) (.cons h3189 .nil)

theorem step3191  : Safe .white (position 0xc000000060600066000000000704000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3192  : Safe .white (position 0xc000000060600066000000007004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3193 (h3191 : Safe .white (position 0xc000000060600066000000000704000005010000 .white)) (h3192 : Safe .white (position 0xc000000060600066000000007004000005010000 .white)) (h501 : Safe .white (position 0xc000000060700066000000000004000005010000 .white)) (h513 : Safe .white (position 0xc000000070600066000000000004000005010000 .white)) : Safe .white (position 0xc000000060600066070000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0xc000000060600066000000000704000005010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0xc000000060600066000000007004000005010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc000000060700066000000000004000005010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc000000070600066000000000004000005010000 .white)⟩]) (by decide) (.cons h3191 (.cons h3192 (.cons h501 (.cons h513 .nil))))

theorem step3194 (h3193 : Safe .white (position 0xc000000060600066070000000004000005010000 .black)) : Safe .white (position 0xc000000060600066070000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000060600066070000000004000005010000 .black)⟩]) (by decide) (.cons h3193 .nil)

theorem step3195  : Safe .white (position 0xc000000000600066070000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3196 (h3195 : Safe .white (position 0xc000000000600066070000000004000005010000 .white)) : Safe .white (position 0xc000000070600066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0xc000000000600066070000000004000005010000 .white)⟩]) (by decide) (.cons h3195 .nil)

theorem step3197 (h3196 : Safe .white (position 0xc000000070600066000000000004000005010000 .black)) : Safe .white (position 0xc000000070600066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000070600066000000000004000005010000 .black)⟩]) (by decide) (.cons h3196 .nil)

theorem step3198 (h3194 : Safe .white (position 0xc000000060600066070000000000000005410000 .white)) (h511 : Safe .white (position 0xc000000060700066000000000000000005410000 .white)) (h3197 : Safe .white (position 0xc000000070600066000000000000000005410000 .white)) (h632 : Safe .white (position 0xc070000060600066000000000000000005410000 .white)) : Safe .white (position 0xc000000067600066000000000000000005410000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc000000060600066070000000000000005410000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc000000060700066000000000000000005410000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc000000070600066000000000000000005410000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0xc070000060600066000000000000000005410000 .white)⟩]) (by decide) (.cons h3194 (.cons h511 (.cons h3197 (.cons h632 .nil))))

theorem step3199 (h3198 : Safe .white (position 0xc000000067600066000000000000000005410000 .black)) : Safe .white (position 0xc0000000676000c6000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,some (position 0xc000000067600066000000000000000005410000 .black)⟩]) (by decide) (.cons h3198 .nil)

theorem step3200  : Safe .white (position 0xc000000060600046000006000704000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3201  : Safe .white (position 0xc000000060600046000006007004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3202  : Safe .white (position 0xc000000070600046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3203 (h3200 : Safe .white (position 0xc000000060600046000006000704000005010000 .white)) (h3201 : Safe .white (position 0xc000000060600046000006007004000005010000 .white)) (h532 : Safe .white (position 0xc000000060700046000006000004000005010000 .white)) (h3202 : Safe .white (position 0xc000000070600046000006000004000005010000 .white)) : Safe .white (position 0xc000000060600046070006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0xc000000060600046000006000704000005010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0xc000000060600046000006007004000005010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc000000060700046000006000004000005010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc000000070600046000006000004000005010000 .white)⟩]) (by decide) (.cons h3200 (.cons h3201 (.cons h532 (.cons h3202 .nil))))

theorem step3204 (h3203 : Safe .white (position 0xc000000060600046070006000004000005010000 .black)) : Safe .white (position 0xc000000060600446070006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0xc000000060600046070006000004000005010000 .black)⟩]) (by decide) (.cons h3203 .nil)

theorem step3205  : Safe .white (position 0xc000000000600046070006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3206 (h3205 : Safe .white (position 0xc000000000600046070006000004000005010000 .white)) : Safe .white (position 0xc000000070600046000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0xc000000000600046070006000004000005010000 .white)⟩]) (by decide) (.cons h3205 .nil)

theorem step3207 (h3206 : Safe .white (position 0xc000000070600046000006000004000005010000 .black)) : Safe .white (position 0xc000000070600446000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0xc000000070600046000006000004000005010000 .black)⟩]) (by decide) (.cons h3206 .nil)

theorem step3208 (h3204 : Safe .white (position 0xc000000060600446070006000000000005010000 .white)) (h543 : Safe .white (position 0xc000000060700446000006000000000005010000 .white)) (h3207 : Safe .white (position 0xc000000070600446000006000000000005010000 .white)) (h643 : Safe .white (position 0xc070000060600446000006000000000005010000 .white)) : Safe .white (position 0xc000000067600446000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc000000060600446070006000000000005010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc000000060700446000006000000000005010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc000000070600446000006000000000005010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0xc070000060600446000006000000000005010000 .white)⟩]) (by decide) (.cons h3204 (.cons h543 (.cons h3207 (.cons h643 .nil))))

theorem step3209 (h3208 : Safe .white (position 0xc000000067600446000006000000000005010000 .black)) : Safe .white (position 0xc000000067600c46000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(2,3),none⟩,some (position 0xc000000067600446000006000000000005010000 .black)⟩]) (by decide) (.cons h3208 .nil)

theorem step3210 (h3174 : Safe .white (position 0xc0000c0060600046070006000000000005410000 .white)) (h463 : Safe .white (position 0xc0000c0060700046000006000000000005410000 .white)) (h3190 : Safe .white (position 0xc0000c0070600046000006000000000005410000 .white)) (h622 : Safe .white (position 0xc0700c0060600046000006000000000005410000 .white)) (h3199 : Safe .white (position 0xc0000000676000c6000006000000000005410000 .white)) (h3209 : Safe .white (position 0xc000000067600c46000006000000000005410000 .white)) : Safe .white (position 0xc0000c0067600046000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc0000c0060600046070006000000000005410000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc0000c0060700046000006000000000005410000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc0000c0070600046000006000000000005410000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0xc0700c0060600046000006000000000005410000 .white)⟩, ⟨⟨(2,4),(1,3),none⟩,some (position 0xc0000000676000c6000006000000000005410000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0xc000000067600c46000006000000000005410000 .white)⟩]) (by decide) (.cons h3174 (.cons h463 (.cons h3190 (.cons h622 (.cons h3199 (.cons h3209 .nil))))))

theorem step3211 (h3210 : Safe .white (position 0xc0000c0067600046000006000000000005410000 .black)) : Safe .white (position 0xc0000c0467600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,3),none⟩,some (position 0xc0000c0067600046000006000000000005410000 .black)⟩]) (by decide) (.cons h3210 .nil)

theorem step3212 (h205 : Safe .white (position 0xc070000460600406000006000000000005010000 .black)) : Safe .white (position 0xc070000460600c06000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(2,3),none⟩,some (position 0xc070000460600406000006000000000005010000 .black)⟩]) (by decide) (.cons h205 .nil)

theorem step3213 (h2997 : Safe .white (position 0xc0000c0460670006000006000000000005410000 .white)) (h3169 : Safe .white (position 0xc0000c0460700006000006000000000005410000 .white)) (h3211 : Safe .white (position 0xc0000c0467600006000006000000000005410000 .white)) (h3022 : Safe .white (position 0x70000c0000c0460600006000006000000000005410000 .white)) (h651 : Safe .white (position 0x700000c0000c0460600006000006000000000005410000 .white)) (h758 : Safe .white (position 0x7000000c0000c0460600006000006000000000005410000 .white)) (h3212 : Safe .white (position 0xc070000460600c06000006000000000005410000 .white)) : Safe .white (position 0xc0700c0460600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc0000c0460670006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc0000c0460700006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0xc0000c0467600006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c0000c0460600006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c0000c0460600006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c0000c0460600006000006000000000005410000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0xc070000460600c06000006000000000005410000 .white)⟩]) (by decide) (.cons h2997 (.cons h3169 (.cons h3211 (.cons h3022 (.cons h651 (.cons h758 (.cons h3212 .nil)))))))

theorem step3214 (h3213 : Safe .white (position 0xc0700c0460600006000006000000000005410000 .black)) : Safe .white (position 0x40000000000000000000c0700c0c60600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(3,7),(0,4),none⟩,some (position 0xc0700c0460600006000006000000000005410000 .black)⟩]) (by decide) (.cons h3213 .nil)

theorem step3215 (h38 : Safe .white (position 0x7000c000000460600406000006000000000005010000 .black)) : Safe .white (position 0x7000c000000460600c06000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(2,3),none⟩,some (position 0x7000c000000460600406000006000000000005010000 .black)⟩]) (by decide) (.cons h38 .nil)

theorem step3216 (h431 : Safe .white (position 0xc0007c0460600006000006000000000005410000 .white)) (h3016 : Safe .white (position 0x700c0000c0460600006000006000000000005410000 .white)) (h3022 : Safe .white (position 0x70000c0000c0460600006000006000000000005410000 .white)) (h691 : Safe .white (position 0x700000000000c0000c0460600006000006000000000005410000 .white)) (h699 : Safe .white (position 0x7000000000000c0000c0460600006000006000000000005410000 .white)) (h3215 : Safe .white (position 0x7000c000000460600c06000006000000000005410000 .white)) : Safe .white (position 0x7000c0000c0460600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0xc0007c0460600006000006000000000005410000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x700c0000c0460600006000006000000000005410000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x70000c0000c0460600006000006000000000005410000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x700000000000c0000c0460600006000006000000000005410000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x7000000000000c0000c0460600006000006000000000005410000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7000c000000460600c06000006000000000005410000 .white)⟩]) (by decide) (.cons h431 (.cons h3016 (.cons h3022 (.cons h691 (.cons h699 (.cons h3215 .nil))))))

theorem step3217 (h3216 : Safe .white (position 0x7000c0000c0460600006000006000000000005410000 .black)) : Safe .white (position 0x40000000000000007000c0000c0c60600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(3,7),(0,4),none⟩,some (position 0x7000c0000c0460600006000006000000000005410000 .black)⟩]) (by decide) (.cons h3216 .nil)

theorem step3218 (h3022 : Safe .white (position 0x70000c0000c0460600006000006000000000005410000 .white)) (h651 : Safe .white (position 0x700000c0000c0460600006000006000000000005410000 .white)) (h758 : Safe .white (position 0x7000000c0000c0460600006000006000000000005410000 .white)) (h699 : Safe .white (position 0x7000000000000c0000c0460600006000006000000000005410000 .white)) (h743 : Safe .white (position 0x700000000000000c0000c0460600006000006000000000005410000 .white)) (h788 : Safe .white (position 0x700000000000000000000c0000c0460600006000006000000000005410000 .white)) (h762 : Safe .white (position 0x7000000000000000000000c0000c0460600006000006000000000005410000 .white)) (h768 : Safe .white (position 0x70000000000000000000000c0000c0460600006000006000000000005410000 .white)) (h244 : Safe .white (position 0x70000000000000c000000460600c06000006000000000005410000 .white)) : Safe .white (position 0x70000000000000c0000c0460600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(5,6),(4,5),none⟩,some (position 0x70000c0000c0460600006000006000000000005410000 .white)⟩, ⟨⟨(5,6),(5,5),none⟩,some (position 0x700000c0000c0460600006000006000000000005410000 .white)⟩, ⟨⟨(5,6),(6,5),none⟩,some (position 0x7000000c0000c0460600006000006000000000005410000 .white)⟩, ⟨⟨(5,6),(4,6),none⟩,some (position 0x7000000000000c0000c0460600006000006000000000005410000 .white)⟩, ⟨⟨(5,6),(6,6),none⟩,some (position 0x700000000000000c0000c0460600006000006000000000005410000 .white)⟩, ⟨⟨(5,6),(4,7),none⟩,some (position 0x700000000000000000000c0000c0460600006000006000000000005410000 .white)⟩, ⟨⟨(5,6),(5,7),none⟩,some (position 0x7000000000000000000000c0000c0460600006000006000000000005410000 .white)⟩, ⟨⟨(5,6),(6,7),none⟩,some (position 0x70000000000000000000000c0000c0460600006000006000000000005410000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000000000000c000000460600c06000006000000000005410000 .white)⟩]) (by decide) (.cons h3022 (.cons h651 (.cons h758 (.cons h699 (.cons h743 (.cons h788 (.cons h762 (.cons h768 (.cons h244 .nil)))))))))

theorem step3219 (h3218 : Safe .white (position 0x70000000000000c0000c0460600006000006000000000005410000 .black)) : Safe .white (position 0x40000070000000000000c0000c0c60600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(3,7),(0,4),none⟩,some (position 0x70000000000000c0000c0460600006000006000000000005410000 .black)⟩]) (by decide) (.cons h3218 .nil)

theorem step3220 (h3048 : Safe .white (position 0x40000000000000000000c0007c0c60600006000006000000000005410000 .white)) (h3214 : Safe .white (position 0x40000000000000000000c0700c0c60600006000006000000000005410000 .white)) (h3217 : Safe .white (position 0x40000000000000007000c0000c0c60600006000006000000000005410000 .white)) (h3083 : Safe .white (position 0x40000000700000000000c0000c0c60600006000006000000000005410000 .white)) (h3219 : Safe .white (position 0x40000070000000000000c0000c0c60600006000006000000000005410000 .white)) (h208 : Safe .white (position 0x40000000000000070000c000000c60600c06000006000000000005410000 .white)) : Safe .white (position 0x40000000000000070000c0000c0c60600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0x40000000000000000000c0007c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x40000000000000000000c0700c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x40000000000000007000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x40000000700000000000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x40000070000000000000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x40000000000000070000c000000c60600c06000006000000000005410000 .white)⟩]) (by decide) (.cons h3048 (.cons h3214 (.cons h3217 (.cons h3083 (.cons h3219 (.cons h208 .nil))))))

theorem step3221 (h3220 : Safe .white (position 0x40000000000000070000c0000c0c60600006000006000000000005410000 .black)) : Safe .white (position 0x470000c0000c0c60600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,7),none⟩,some (position 0x40000000000000070000c0000c0c60600006000006000000000005410000 .black)⟩]) (by decide) (.cons h3220 .nil)

theorem step3222 (h2982 : Safe .white (position 0x400700c0000c0c60600006000006000000000005410000 .white)) (h3086 : Safe .white (position 0x407000c0000c0c60600006000006000000000005410000 .white)) (h3221 : Safe .white (position 0x470000c0000c0c60600006000006000000000005410000 .white)) (h2461 : Safe .white (position 0x70000400000c0000c0c60600006000006000000000005410000 .white)) (h2749 : Safe .white (position 0x7000000000000400000c0000c0c60600006000006000000000005410000 .white)) (h2050 : Safe .white (position 0x700000000000000400000c0000c0c60600006000006000000000005410000 .white)) (h178 : Safe .white (position 0x700000400000c000000c60600c06000006000000000005410000 .white)) : Safe .white (position 0x700000400000c0000c0c60600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,5),none⟩,some (position 0x400700c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(3,6),(3,5),none⟩,some (position 0x407000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x470000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x70000400000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(3,6),(2,7),none⟩,some (position 0x7000000000000400000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(3,6),(4,7),none⟩,some (position 0x700000000000000400000c0000c0c60600006000006000000000005410000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700000400000c000000c60600c06000006000000000005410000 .white)⟩]) (by decide) (.cons h2982 (.cons h3086 (.cons h3221 (.cons h2461 (.cons h2749 (.cons h2050 (.cons h178 .nil)))))))

theorem step3223 (h3222 : Safe .white (position 0x700000400000c0000c0c60600006000006000000000005410000 .black)) : Safe .white (position 0x700000c00000c4000c0c60600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(6,4),(5,5),none⟩,some (position 0x700000400000c0000c0c60600006000006000000000005410000 .black)⟩]) (by decide) (.cons h3222 .nil)

end ChessBareStrategy
