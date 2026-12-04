import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step117  : Safe .white (position 0x40000c0060604000000006070000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step118  : Safe .white (position 0x40000c0060604000000006760000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step119  : Safe .white (position 0x40000c0760604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step120  : Safe .white (position 0x40000c7060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step121  : Safe .white (position 0x400000006060c007000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step122  : Safe .white (position 0x60604c00000006070004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step123  : Safe .white (position 0x60604c00000006760004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step124  : Safe .white (position 0x760604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step125  : Safe .white (position 0x7060604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step126 (h122 : Safe .white (position 0x60604c00000006070004000005010000 .white)) (h123 : Safe .white (position 0x60604c00000006760004000005010000 .white)) (h124 : Safe .white (position 0x760604c00000006060004000005010000 .white)) (h125 : Safe .white (position 0x7060604c00000006060004000005010000 .white)) : Safe .white (position 0x60604c07000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0x60604c00000006070004000005010000 .white)⟩, ⟨⟨(0,3),(1,2),none⟩,some (position 0x60604c00000006760004000005010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0x760604c00000006060004000005010000 .white)⟩, ⟨⟨(0,3),(1,4),none⟩,some (position 0x7060604c00000006060004000005010000 .white)⟩]) (by decide) (.cons h122 (.cons h123 (.cons h124 (.cons h125 .nil))))

theorem step127 (h126 : Safe .white (position 0x60604c07000006060004000005010000 .black)) : Safe .white (position 0x4000000060604c07000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x60604c07000006060004000005010000 .black)⟩]) (by decide) (.cons h126 .nil)

theorem step128 (h117 : Safe .white (position 0x40000c0060604000000006070000000005010000 .white)) (h118 : Safe .white (position 0x40000c0060604000000006760000000005010000 .white)) (h119 : Safe .white (position 0x40000c0760604000000006060000000005010000 .white)) (h120 : Safe .white (position 0x40000c7060604000000006060000000005010000 .white)) (h121 : Safe .white (position 0x400000006060c007000006060000000005010000 .white)) (h127 : Safe .white (position 0x4000000060604c07000006060000000005010000 .white)) : Safe .white (position 0x40000c0060604007000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0x40000c0060604000000006070000000005010000 .white)⟩, ⟨⟨(0,3),(1,2),none⟩,some (position 0x40000c0060604000000006760000000005010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0x40000c0760604000000006060000000005010000 .white)⟩, ⟨⟨(0,3),(1,4),none⟩,some (position 0x40000c7060604000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x400000006060c007000006060000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060604c07000006060000000005010000 .white)⟩]) (by decide) (.cons h117 (.cons h118 (.cons h119 (.cons h120 (.cons h121 (.cons h127 .nil))))))

theorem step129 (h128 : Safe .white (position 0x40000c0060604007000006060000000005010000 .black)) : Safe .white (position 0x40000040000c0060600007000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x40000c0060604007000006060000000005010000 .black)⟩]) (by decide) (.cons h128 .nil)

theorem step130  : Safe .white (position 0x40000c0060604007000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step131  : Safe .white (position 0x40000c0060604700000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step132  : Safe .white (position 0x740000c0060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step133  : Safe .white (position 0x7040000c0060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step134  : Safe .white (position 0x70040000c0060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step135  : Safe .white (position 0x400000706060c000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step136  : Safe .white (position 0x60604c07000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step137  : Safe .white (position 0x70000000060604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step138  : Safe .white (position 0x7000000000060604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step139 (h136 : Safe .white (position 0x60604c07000006060004000005010000 .white)) (h124 : Safe .white (position 0x760604c00000006060004000005010000 .white)) (h137 : Safe .white (position 0x70000000060604c00000006060004000005010000 .white)) (h138 : Safe .white (position 0x7000000000060604c00000006060004000005010000 .white)) : Safe .white (position 0x7060604c00000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(1,4),(0,3),none⟩,some (position 0x60604c07000006060004000005010000 .white)⟩, ⟨⟨(1,4),(0,4),none⟩,some (position 0x760604c00000006060004000005010000 .white)⟩, ⟨⟨(1,4),(0,5),none⟩,some (position 0x70000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(1,4),(2,5),none⟩,some (position 0x7000000000060604c00000006060004000005010000 .white)⟩]) (by decide) (.cons h136 (.cons h124 (.cons h137 (.cons h138 .nil))))

theorem step140 (h139 : Safe .white (position 0x7060604c00000006060004000005010000 .black)) : Safe .white (position 0x4000007060604c00000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x7060604c00000006060004000005010000 .black)⟩]) (by decide) (.cons h139 .nil)

theorem step141 (h130 : Safe .white (position 0x40000c0060604007000006060000000005010000 .white)) (h131 : Safe .white (position 0x40000c0060604700000006060000000005010000 .white)) (h119 : Safe .white (position 0x40000c0760604000000006060000000005010000 .white)) (h132 : Safe .white (position 0x740000c0060604000000006060000000005010000 .white)) (h133 : Safe .white (position 0x7040000c0060604000000006060000000005010000 .white)) (h134 : Safe .white (position 0x70040000c0060604000000006060000000005010000 .white)) (h135 : Safe .white (position 0x400000706060c000000006060000000005010000 .white)) (h140 : Safe .white (position 0x4000007060604c00000006060000000005010000 .white)) : Safe .white (position 0x40000c7060604000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(1,4),(0,3),none⟩,some (position 0x40000c0060604007000006060000000005010000 .white)⟩, ⟨⟨(1,4),(2,3),none⟩,some (position 0x40000c0060604700000006060000000005010000 .white)⟩, ⟨⟨(1,4),(0,4),none⟩,some (position 0x40000c0760604000000006060000000005010000 .white)⟩, ⟨⟨(1,4),(0,5),none⟩,some (position 0x740000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(1,4),(1,5),none⟩,some (position 0x7040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(1,4),(2,5),none⟩,some (position 0x70040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x400000706060c000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000007060604c00000006060000000005010000 .white)⟩]) (by decide) (.cons h130 (.cons h131 (.cons h119 (.cons h132 (.cons h133 (.cons h134 (.cons h135 (.cons h140 .nil))))))))

theorem step142 (h141 : Safe .white (position 0x40000c7060604000000006060000000005010000 .black)) : Safe .white (position 0x40000040000c7060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x40000c7060604000000006060000000005010000 .black)⟩]) (by decide) (.cons h141 .nil)

theorem step143  : Safe .white (position 0x70000000040000c0060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step144  : Safe .white (position 0x700000000040000c0060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step145  : Safe .white (position 0x7400000006060c000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step146  : Safe .white (position 0x70000000000000000060604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step147 (h124 : Safe .white (position 0x760604c00000006060004000005010000 .white)) (h125 : Safe .white (position 0x7060604c00000006060004000005010000 .white)) (h146 : Safe .white (position 0x70000000000000000060604c00000006060004000005010000 .white)) : Safe .white (position 0x70000000060604c00000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(0,5),(0,4),none⟩,some (position 0x760604c00000006060004000005010000 .white)⟩, ⟨⟨(0,5),(1,4),none⟩,some (position 0x7060604c00000006060004000005010000 .white)⟩, ⟨⟨(0,5),(1,6),none⟩,some (position 0x70000000000000000060604c00000006060004000005010000 .white)⟩]) (by decide) (.cons h124 (.cons h125 (.cons h146 .nil)))

theorem step148 (h147 : Safe .white (position 0x70000000060604c00000006060004000005010000 .black)) : Safe .white (position 0x74000000060604c00000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x70000000060604c00000006060004000005010000 .black)⟩]) (by decide) (.cons h147 .nil)

theorem step149 (h119 : Safe .white (position 0x40000c0760604000000006060000000005010000 .white)) (h120 : Safe .white (position 0x40000c7060604000000006060000000005010000 .white)) (h133 : Safe .white (position 0x7040000c0060604000000006060000000005010000 .white)) (h143 : Safe .white (position 0x70000000040000c0060604000000006060000000005010000 .white)) (h144 : Safe .white (position 0x700000000040000c0060604000000006060000000005010000 .white)) (h145 : Safe .white (position 0x7400000006060c000000006060000000005010000 .white)) (h148 : Safe .white (position 0x74000000060604c00000006060000000005010000 .white)) : Safe .white (position 0x740000c0060604000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,5),(0,4),none⟩,some (position 0x40000c0760604000000006060000000005010000 .white)⟩, ⟨⟨(0,5),(1,4),none⟩,some (position 0x40000c7060604000000006060000000005010000 .white)⟩, ⟨⟨(0,5),(1,5),none⟩,some (position 0x7040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(0,5),(0,6),none⟩,some (position 0x70000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(0,5),(1,6),none⟩,some (position 0x700000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x7400000006060c000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x74000000060604c00000006060000000005010000 .white)⟩]) (by decide) (.cons h119 (.cons h120 (.cons h133 (.cons h143 (.cons h144 (.cons h145 (.cons h148 .nil)))))))

theorem step150 (h149 : Safe .white (position 0x740000c0060604000000006060000000005010000 .black)) : Safe .white (position 0x40000740000c0060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x740000c0060604000000006060000000005010000 .black)⟩]) (by decide) (.cons h149 .nil)

theorem step151  : Safe .white (position 0x7000000000040000c0060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step152  : Safe .white (position 0x70400000006060c000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step153 (h119 : Safe .white (position 0x40000c0760604000000006060000000005010000 .white)) (h120 : Safe .white (position 0x40000c7060604000000006060000000005010000 .white)) (h132 : Safe .white (position 0x740000c0060604000000006060000000005010000 .white)) (h134 : Safe .white (position 0x70040000c0060604000000006060000000005010000 .white)) (h143 : Safe .white (position 0x70000000040000c0060604000000006060000000005010000 .white)) (h144 : Safe .white (position 0x700000000040000c0060604000000006060000000005010000 .white)) (h151 : Safe .white (position 0x7000000000040000c0060604000000006060000000005010000 .white)) (h152 : Safe .white (position 0x70400000006060c000000006060000000005010000 .white)) : Safe .white (position 0x7040000c0060604000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,some (position 0x40000c0760604000000006060000000005010000 .white)⟩, ⟨⟨(1,5),(1,4),none⟩,some (position 0x40000c7060604000000006060000000005010000 .white)⟩, ⟨⟨(1,5),(0,5),none⟩,some (position 0x740000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x70040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x70000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(1,5),(1,6),none⟩,some (position 0x700000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x7000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x70400000006060c000000006060000000005010000 .white)⟩]) (by decide) (.cons h119 (.cons h120 (.cons h132 (.cons h134 (.cons h143 (.cons h144 (.cons h151 (.cons h152 .nil))))))))

theorem step154 (h153 : Safe .white (position 0x7040000c0060604000000006060000000005010000 .black)) : Safe .white (position 0x40007040000c0060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x7040000c0060604000000006060000000005010000 .black)⟩]) (by decide) (.cons h153 .nil)

theorem step155  : Safe .white (position 0x4000000000000060600c07000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step156  : Safe .white (position 0x4000000000007060600c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step157  : Safe .white (position 0x4000070000000060600c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step158  : Safe .white (position 0x4000700000000060600c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step159 (h155 : Safe .white (position 0x4000000000000060600c07000006060004000005010000 .white)) (h156 : Safe .white (position 0x4000000000007060600c00000006060004000005010000 .white)) (h157 : Safe .white (position 0x4000070000000060600c00000006060004000005010000 .white)) (h158 : Safe .white (position 0x4000700000000060600c00000006060004000005010000 .white)) : Safe .white (position 0x4000000000000760600c00000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(0,4),(0,3),none⟩,some (position 0x4000000000000060600c07000006060004000005010000 .white)⟩, ⟨⟨(0,4),(1,4),none⟩,some (position 0x4000000000007060600c00000006060004000005010000 .white)⟩, ⟨⟨(0,4),(0,5),none⟩,some (position 0x4000070000000060600c00000006060004000005010000 .white)⟩, ⟨⟨(0,4),(1,5),none⟩,some (position 0x4000700000000060600c00000006060004000005010000 .white)⟩]) (by decide) (.cons h155 (.cons h156 (.cons h157 (.cons h158 .nil))))

theorem step160 (h159 : Safe .white (position 0x4000000000000760600c00000006060004000005010000 .black)) : Safe .white (position 0x4000004000000760600c00000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x4000000000000760600c00000006060004000005010000 .black)⟩]) (by decide) (.cons h159 .nil)

theorem step161 (h129 : Safe .white (position 0x40000040000c0060600007000006060000000005010000 .white)) (h142 : Safe .white (position 0x40000040000c7060600000000006060000000005010000 .white)) (h150 : Safe .white (position 0x40000740000c0060600000000006060000000005010000 .white)) (h154 : Safe .white (position 0x40007040000c0060600000000006060000000005010000 .white)) (h160 : Safe .white (position 0x4000004000000760600c00000006060000000005010000 .white)) : Safe .white (position 0x40000040000c0760600000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,4),(0,3),none⟩,some (position 0x40000040000c0060600007000006060000000005010000 .white)⟩, ⟨⟨(0,4),(1,4),none⟩,some (position 0x40000040000c7060600000000006060000000005010000 .white)⟩, ⟨⟨(0,4),(0,5),none⟩,some (position 0x40000740000c0060600000000006060000000005010000 .white)⟩, ⟨⟨(0,4),(1,5),none⟩,some (position 0x40007040000c0060600000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000004000000760600c00000006060000000005010000 .white)⟩]) (by decide) (.cons h129 (.cons h142 (.cons h150 (.cons h154 (.cons h160 .nil)))))

theorem step162 (h161 : Safe .white (position 0x40000040000c0760600000000006060000000005010000 .black)) : Safe .white (position 0x400000c0000c0760600000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x40000040000c0760600000000006060000000005010000 .black)⟩]) (by decide) (.cons h161 .nil)

theorem step163  : Safe .white (position 0x40000c0060674000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step164  : Safe .white (position 0x700040000c0060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step165  : Safe .white (position 0x7000040000c0060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step166  : Safe .white (position 0x400070006060c000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step167  : Safe .white (position 0x60674c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step168  : Safe .white (position 0x70000000000060604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step169  : Safe .white (position 0x700000000000060604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step170 (h167 : Safe .white (position 0x60674c00000006060004000005010000 .white)) (h138 : Safe .white (position 0x7000000000060604c00000006060004000005010000 .white)) (h168 : Safe .white (position 0x70000000000060604c00000006060004000005010000 .white)) (h169 : Safe .white (position 0x700000000000060604c00000006060004000005010000 .white)) : Safe .white (position 0x700060604c00000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0x60674c00000006060004000005010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x7000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x70000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x700000000000060604c00000006060004000005010000 .white)⟩]) (by decide) (.cons h167 (.cons h138 (.cons h168 (.cons h169 .nil))))

theorem step171 (h170 : Safe .white (position 0x700060604c00000006060004000005010000 .black)) : Safe .white (position 0x4000700060604c00000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x700060604c00000006060004000005010000 .black)⟩]) (by decide) (.cons h170 .nil)

theorem step172 (h131 : Safe .white (position 0x40000c0060604700000006060000000005010000 .white)) (h163 : Safe .white (position 0x40000c0060674000000006060000000005010000 .white)) (h134 : Safe .white (position 0x70040000c0060604000000006060000000005010000 .white)) (h164 : Safe .white (position 0x700040000c0060604000000006060000000005010000 .white)) (h165 : Safe .white (position 0x7000040000c0060604000000006060000000005010000 .white)) (h166 : Safe .white (position 0x400070006060c000000006060000000005010000 .white)) (h171 : Safe .white (position 0x4000700060604c00000006060000000005010000 .white)) : Safe .white (position 0x40007c0060604000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x40000c0060604700000006060000000005010000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0x40000c0060674000000006060000000005010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x70040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x7000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x400070006060c000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000700060604c00000006060000000005010000 .white)⟩]) (by decide) (.cons h131 (.cons h163 (.cons h134 (.cons h164 (.cons h165 (.cons h166 (.cons h171 .nil)))))))

theorem step173 (h172 : Safe .white (position 0x40007c0060604000000006060000000005010000 .black)) : Safe .white (position 0x40000040007c0060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x40007c0060604000000006060000000005010000 .black)⟩]) (by decide) (.cons h172 .nil)

theorem step174  : Safe .white (position 0x40007c0060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step175  : Safe .white (position 0x70000000000040000c0060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step176  : Safe .white (position 0x700000000000040000c0060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step177  : Safe .white (position 0x7000400000006060c000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step178  : Safe .white (position 0x700060604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step179  : Safe .white (position 0x700000000000000000060604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step180  : Safe .white (position 0x7000000000000000000060604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step181  : Safe .white (position 0x70000000000000000000060604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step182 (h178 : Safe .white (position 0x700060604c00000006060004000005010000 .white)) (h138 : Safe .white (position 0x7000000000060604c00000006060004000005010000 .white)) (h169 : Safe .white (position 0x700000000000060604c00000006060004000005010000 .white)) (h179 : Safe .white (position 0x700000000000000000060604c00000006060004000005010000 .white)) (h180 : Safe .white (position 0x7000000000000000000060604c00000006060004000005010000 .white)) (h181 : Safe .white (position 0x70000000000000000000060604c00000006060004000005010000 .white)) : Safe .white (position 0x70000000000060604c00000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0x700060604c00000006060004000005010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x7000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x700000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x700000000000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x7000000000000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x70000000000000000000060604c00000006060004000005010000 .white)⟩]) (by decide) (.cons h178 (.cons h138 (.cons h169 (.cons h179 (.cons h180 (.cons h181 .nil))))))

theorem step183 (h182 : Safe .white (position 0x70000000000060604c00000006060004000005010000 .black)) : Safe .white (position 0x70004000000060604c00000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x70000000000060604c00000006060004000005010000 .black)⟩]) (by decide) (.cons h182 .nil)

theorem step184 (h174 : Safe .white (position 0x40007c0060604000000006060000000005010000 .white)) (h134 : Safe .white (position 0x70040000c0060604000000006060000000005010000 .white)) (h165 : Safe .white (position 0x7000040000c0060604000000006060000000005010000 .white)) (h151 : Safe .white (position 0x7000000000040000c0060604000000006060000000005010000 .white)) (h175 : Safe .white (position 0x70000000000040000c0060604000000006060000000005010000 .white)) (h176 : Safe .white (position 0x700000000000040000c0060604000000006060000000005010000 .white)) (h177 : Safe .white (position 0x7000400000006060c000000006060000000005010000 .white)) (h183 : Safe .white (position 0x70004000000060604c00000006060000000005010000 .white)) : Safe .white (position 0x700040000c0060604000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0x40007c0060604000000006060000000005010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x70040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x7000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x7000400000006060c000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70004000000060604c00000006060000000005010000 .white)⟩]) (by decide) (.cons h174 (.cons h134 (.cons h165 (.cons h151 (.cons h175 (.cons h176 (.cons h177 (.cons h183 .nil))))))))

theorem step185 (h184 : Safe .white (position 0x700040000c0060604000000006060000000005010000 .black)) : Safe .white (position 0x40700040000c0060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x700040000c0060604000000006060000000005010000 .black)⟩]) (by decide) (.cons h184 .nil)

theorem step186  : Safe .white (position 0x7000000000000000040000c0060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step187  : Safe .white (position 0x70000000000000000040000c0060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step188  : Safe .white (position 0x700000000000000000040000c0060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step189  : Safe .white (position 0x7000000000400000006060c000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step190  : Safe .white (position 0x700000000000000000000000060604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step191  : Safe .white (position 0x7000000000000000000000000060604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step192  : Safe .white (position 0x70000000000000000000000000060604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step193 (h137 : Safe .white (position 0x70000000060604c00000006060004000005010000 .white)) (h138 : Safe .white (position 0x7000000000060604c00000006060004000005010000 .white)) (h179 : Safe .white (position 0x700000000000000000060604c00000006060004000005010000 .white)) (h190 : Safe .white (position 0x700000000000000000000000060604c00000006060004000005010000 .white)) (h191 : Safe .white (position 0x7000000000000000000000000060604c00000006060004000005010000 .white)) (h192 : Safe .white (position 0x70000000000000000000000000060604c00000006060004000005010000 .white)) : Safe .white (position 0x70000000000000000060604c00000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(1,6),(0,5),none⟩,some (position 0x70000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(1,6),(2,5),none⟩,some (position 0x7000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(1,6),(2,6),none⟩,some (position 0x700000000000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(1,6),(0,7),none⟩,some (position 0x700000000000000000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(1,6),(1,7),none⟩,some (position 0x7000000000000000000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(1,6),(2,7),none⟩,some (position 0x70000000000000000000000000060604c00000006060004000005010000 .white)⟩]) (by decide) (.cons h137 (.cons h138 (.cons h179 (.cons h190 (.cons h191 (.cons h192 .nil))))))

theorem step194 (h193 : Safe .white (position 0x70000000000000000060604c00000006060004000005010000 .black)) : Safe .white (position 0x70000000004000000060604c00000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x70000000000000000060604c00000006060004000005010000 .black)⟩]) (by decide) (.cons h193 .nil)

theorem step195 (h132 : Safe .white (position 0x740000c0060604000000006060000000005010000 .white)) (h133 : Safe .white (position 0x7040000c0060604000000006060000000005010000 .white)) (h134 : Safe .white (position 0x70040000c0060604000000006060000000005010000 .white)) (h143 : Safe .white (position 0x70000000040000c0060604000000006060000000005010000 .white)) (h151 : Safe .white (position 0x7000000000040000c0060604000000006060000000005010000 .white)) (h186 : Safe .white (position 0x7000000000000000040000c0060604000000006060000000005010000 .white)) (h187 : Safe .white (position 0x70000000000000000040000c0060604000000006060000000005010000 .white)) (h188 : Safe .white (position 0x700000000000000000040000c0060604000000006060000000005010000 .white)) (h189 : Safe .white (position 0x7000000000400000006060c000000006060000000005010000 .white)) (h194 : Safe .white (position 0x70000000004000000060604c00000006060000000005010000 .white)) : Safe .white (position 0x700000000040000c0060604000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(1,6),(0,5),none⟩,some (position 0x740000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(1,6),(1,5),none⟩,some (position 0x7040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(1,6),(2,5),none⟩,some (position 0x70040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(1,6),(0,6),none⟩,some (position 0x70000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(1,6),(2,6),none⟩,some (position 0x7000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(1,6),(0,7),none⟩,some (position 0x7000000000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(1,6),(1,7),none⟩,some (position 0x70000000000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(1,6),(2,7),none⟩,some (position 0x700000000000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x7000000000400000006060c000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000000004000000060604c00000006060000000005010000 .white)⟩]) (by decide) (.cons h132 (.cons h133 (.cons h134 (.cons h143 (.cons h151 (.cons h186 (.cons h187 (.cons h188 (.cons h189 (.cons h194 .nil))))))))))

theorem step196 (h195 : Safe .white (position 0x700000000040000c0060604000000006060000000005010000 .black)) : Safe .white (position 0x700040000040000c0060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x700000000040000c0060604000000006060000000005010000 .black)⟩]) (by decide) (.cons h195 .nil)

theorem step197  : Safe .white (position 0x7000000000000000000040000c0060604000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step198  : Safe .white (position 0x70000000000400000006060c000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step199  : Safe .white (position 0x700000000000000000000000000060604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step200 (h138 : Safe .white (position 0x7000000000060604c00000006060004000005010000 .white)) (h168 : Safe .white (position 0x70000000000060604c00000006060004000005010000 .white)) (h146 : Safe .white (position 0x70000000000000000060604c00000006060004000005010000 .white)) (h180 : Safe .white (position 0x7000000000000000000060604c00000006060004000005010000 .white)) (h191 : Safe .white (position 0x7000000000000000000000000060604c00000006060004000005010000 .white)) (h192 : Safe .white (position 0x70000000000000000000000000060604c00000006060004000005010000 .white)) (h199 : Safe .white (position 0x700000000000000000000000000060604c00000006060004000005010000 .white)) : Safe .white (position 0x700000000000000000060604c00000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(2,5),none⟩,some (position 0x7000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(2,6),(3,5),none⟩,some (position 0x70000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(2,6),(1,6),none⟩,some (position 0x70000000000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x7000000000000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x7000000000000000000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(2,6),(2,7),none⟩,some (position 0x70000000000000000000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x700000000000000000000000000060604c00000006060004000005010000 .white)⟩]) (by decide) (.cons h138 (.cons h168 (.cons h146 (.cons h180 (.cons h191 (.cons h192 (.cons h199 .nil)))))))

theorem step201 (h200 : Safe .white (position 0x700000000000000000060604c00000006060004000005010000 .black)) : Safe .white (position 0x700000000004000000060604c00000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x700000000000000000060604c00000006060004000005010000 .black)⟩]) (by decide) (.cons h200 .nil)

theorem step202 (h133 : Safe .white (position 0x7040000c0060604000000006060000000005010000 .white)) (h134 : Safe .white (position 0x70040000c0060604000000006060000000005010000 .white)) (h164 : Safe .white (position 0x700040000c0060604000000006060000000005010000 .white)) (h144 : Safe .white (position 0x700000000040000c0060604000000006060000000005010000 .white)) (h175 : Safe .white (position 0x70000000000040000c0060604000000006060000000005010000 .white)) (h187 : Safe .white (position 0x70000000000000000040000c0060604000000006060000000005010000 .white)) (h188 : Safe .white (position 0x700000000000000000040000c0060604000000006060000000005010000 .white)) (h197 : Safe .white (position 0x7000000000000000000040000c0060604000000006060000000005010000 .white)) (h198 : Safe .white (position 0x70000000000400000006060c000000006060000000005010000 .white)) (h201 : Safe .white (position 0x700000000004000000060604c00000006060000000005010000 .white)) : Safe .white (position 0x7000000000040000c0060604000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(1,5),none⟩,some (position 0x7040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,6),(2,5),none⟩,some (position 0x70040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,6),(3,5),none⟩,some (position 0x700040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,6),(1,6),none⟩,some (position 0x700000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x70000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x70000000000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,6),(2,7),none⟩,some (position 0x700000000000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x7000000000000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x70000000000400000006060c000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700000000004000000060604c00000006060000000005010000 .white)⟩]) (by decide) (.cons h133 (.cons h134 (.cons h164 (.cons h144 (.cons h175 (.cons h187 (.cons h188 (.cons h197 (.cons h198 (.cons h201 .nil))))))))))

theorem step203 (h202 : Safe .white (position 0x7000000000040000c0060604000000006060000000005010000 .black)) : Safe .white (position 0x7000040000040000c0060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x7000000000040000c0060604000000006060000000005010000 .black)⟩]) (by decide) (.cons h202 .nil)

theorem step204  : Safe .white (position 0x700000000000400000006060c000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step205  : Safe .white (position 0x7000000000000000000000000000060604c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step206 (h138 : Safe .white (position 0x7000000000060604c00000006060004000005010000 .white)) (h168 : Safe .white (position 0x70000000000060604c00000006060004000005010000 .white)) (h169 : Safe .white (position 0x700000000000060604c00000006060004000005010000 .white)) (h179 : Safe .white (position 0x700000000000000000060604c00000006060004000005010000 .white)) (h181 : Safe .white (position 0x70000000000000000000060604c00000006060004000005010000 .white)) (h192 : Safe .white (position 0x70000000000000000000000000060604c00000006060004000005010000 .white)) (h199 : Safe .white (position 0x700000000000000000000000000060604c00000006060004000005010000 .white)) (h205 : Safe .white (position 0x7000000000000000000000000000060604c00000006060004000005010000 .white)) : Safe .white (position 0x7000000000000000000060604c00000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,5),none⟩,some (position 0x7000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(3,6),(3,5),none⟩,some (position 0x70000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x700000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x700000000000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(3,6),(4,6),none⟩,some (position 0x70000000000000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(3,6),(2,7),none⟩,some (position 0x70000000000000000000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x700000000000000000000000000060604c00000006060004000005010000 .white)⟩, ⟨⟨(3,6),(4,7),none⟩,some (position 0x7000000000000000000000000000060604c00000006060004000005010000 .white)⟩]) (by decide) (.cons h138 (.cons h168 (.cons h169 (.cons h179 (.cons h181 (.cons h192 (.cons h199 (.cons h205 .nil))))))))

theorem step207 (h206 : Safe .white (position 0x7000000000000000000060604c00000006060004000005010000 .black)) : Safe .white (position 0x7000000000004000000060604c00000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x7000000000000000000060604c00000006060004000005010000 .black)⟩]) (by decide) (.cons h206 .nil)

theorem step208 (h134 : Safe .white (position 0x70040000c0060604000000006060000000005010000 .white)) (h164 : Safe .white (position 0x700040000c0060604000000006060000000005010000 .white)) (h165 : Safe .white (position 0x7000040000c0060604000000006060000000005010000 .white)) (h151 : Safe .white (position 0x7000000000040000c0060604000000006060000000005010000 .white)) (h176 : Safe .white (position 0x700000000000040000c0060604000000006060000000005010000 .white)) (h188 : Safe .white (position 0x700000000000000000040000c0060604000000006060000000005010000 .white)) (h197 : Safe .white (position 0x7000000000000000000040000c0060604000000006060000000005010000 .white)) (h204 : Safe .white (position 0x700000000000400000006060c000000006060000000005010000 .white)) (h207 : Safe .white (position 0x7000000000004000000060604c00000006060000000005010000 .white)) : Safe .white (position 0x70000000000040000c0060604000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,5),none⟩,some (position 0x70040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(3,6),(3,5),none⟩,some (position 0x700040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x7000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x7000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(3,6),(4,6),none⟩,some (position 0x700000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(3,6),(2,7),none⟩,some (position 0x700000000000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x7000000000000000000040000c0060604000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x700000000000400000006060c000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7000000000004000000060604c00000006060000000005010000 .white)⟩]) (by decide) (.cons h134 (.cons h164 (.cons h165 (.cons h151 (.cons h176 (.cons h188 (.cons h197 (.cons h204 (.cons h207 .nil)))))))))

theorem step209 (h208 : Safe .white (position 0x70000000000040000c0060604000000006060000000005010000 .black)) : Safe .white (position 0x70000040000040000c0060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x70000000000040000c0060604000000006060000000005010000 .black)⟩]) (by decide) (.cons h208 .nil)

theorem step210  : Safe .white (position 0x4000000000070060600c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step211  : Safe .white (position 0x4000000000700060600c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step212  : Safe .white (position 0x4070000000000060600c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step213  : Safe .white (position 0x70004000000000000060600c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step214  : Safe .white (position 0x700004000000000000060600c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step215  : Safe .white (position 0x7000004000000000000060600c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step216 (h156 : Safe .white (position 0x4000000000007060600c00000006060004000005010000 .white)) (h210 : Safe .white (position 0x4000000000070060600c00000006060004000005010000 .white)) (h211 : Safe .white (position 0x4000000000700060600c00000006060004000005010000 .white)) (h158 : Safe .white (position 0x4000700000000060600c00000006060004000005010000 .white)) (h212 : Safe .white (position 0x4070000000000060600c00000006060004000005010000 .white)) (h213 : Safe .white (position 0x70004000000000000060600c00000006060004000005010000 .white)) (h214 : Safe .white (position 0x700004000000000000060600c00000006060004000005010000 .white)) (h215 : Safe .white (position 0x7000004000000000000060600c00000006060004000005010000 .white)) : Safe .white (position 0x4007000000000060600c00000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(1,4),none⟩,some (position 0x4000000000007060600c00000006060004000005010000 .white)⟩, ⟨⟨(2,5),(2,4),none⟩,some (position 0x4000000000070060600c00000006060004000005010000 .white)⟩, ⟨⟨(2,5),(3,4),none⟩,some (position 0x4000000000700060600c00000006060004000005010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x4000700000000060600c00000006060004000005010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x4070000000000060600c00000006060004000005010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x70004000000000000060600c00000006060004000005010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x700004000000000000060600c00000006060004000005010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x7000004000000000000060600c00000006060004000005010000 .white)⟩]) (by decide) (.cons h156 (.cons h210 (.cons h211 (.cons h158 (.cons h212 (.cons h213 (.cons h214 (.cons h215 .nil))))))))

end ChessEarlierStrategy
