import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step4111  : Safe .white (position 0x46000c0060000600000007560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4112  : Safe .white (position 0x46000c0060000600000700560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4113  : Safe .white (position 0x46000c0060000700000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4114  : Safe .white (position 0x46000c0060070600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4115 (h4110 : Safe .white (position 0x46000c0060000600000000560000070000010000 .white)) (h4111 : Safe .white (position 0x46000c0060000600000007560000000000010000 .white)) (h4112 : Safe .white (position 0x46000c0060000600000700560000000000010000 .white)) (h4113 : Safe .white (position 0x46000c0060000700000000560000000000010000 .white)) (h4114 : Safe .white (position 0x46000c0060070600000000560000000000010000 .white)) : Safe .white (position 0x46000c0060000600000070560000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x46000c0060000600000000560000070000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x46000c0060000600000007560000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x46000c0060000600000700560000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x46000c0060000700000000560000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x46000c0060070600000000560000000000010000 .white)⟩]) (by decide) (.cons h4110 (.cons h4111 (.cons h4112 (.cons h4113 (.cons h4114 .nil)))))

theorem step4116 (h4115 : Safe .white (position 0x46000c0060000600000070560000000000010000 .black)) : Safe .white (position 0x46000c0060000600000070060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x46000c0060000600000070560000000000010000 .black)⟩]) (by decide) (.cons h4115 .nil)

theorem step4117  : Safe .white (position 0x46000c0060000600000070560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4118  : Safe .white (position 0x46070c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4119 (h4111 : Safe .white (position 0x46000c0060000600000007560000000000010000 .white)) (h4117 : Safe .white (position 0x46000c0060000600000070560000000000010000 .white)) (h4112 : Safe .white (position 0x46000c0060000600000700560000000000010000 .white)) (h4113 : Safe .white (position 0x46000c0060000700000000560000000000010000 .white)) (h4114 : Safe .white (position 0x46000c0060070600000000560000000000010000 .white)) (h4118 : Safe .white (position 0x46070c0060000600000000560000000000010000 .white)) : Safe .white (position 0x46000c0060007600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(2,2),none⟩,some (position 0x46000c0060000600000007560000000000010000 .white)⟩, ⟨⟨(3,3),(3,2),none⟩,some (position 0x46000c0060000600000070560000000000010000 .white)⟩, ⟨⟨(3,3),(4,2),none⟩,some (position 0x46000c0060000600000700560000000000010000 .white)⟩, ⟨⟨(3,3),(2,3),none⟩,some (position 0x46000c0060000700000000560000000000010000 .white)⟩, ⟨⟨(3,3),(4,3),none⟩,some (position 0x46000c0060070600000000560000000000010000 .white)⟩, ⟨⟨(3,3),(4,4),none⟩,some (position 0x46070c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h4111 (.cons h4117 (.cons h4112 (.cons h4113 (.cons h4114 (.cons h4118 .nil))))))

theorem step4120 (h4119 : Safe .white (position 0x46000c0060007600000000560000000000010000 .black)) : Safe .white (position 0x46000c0060007600000000060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x46000c0060007600000000560000000000010000 .black)⟩]) (by decide) (.cons h4119 .nil)

theorem step4121  : Safe .white (position 0x46000c0060000600070000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4122  : Safe .white (position 0x46700c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4123 (h4112 : Safe .white (position 0x46000c0060000600000700560000000000010000 .white)) (h4121 : Safe .white (position 0x46000c0060000600070000560000000000010000 .white)) (h4114 : Safe .white (position 0x46000c0060070600000000560000000000010000 .white)) (h4118 : Safe .white (position 0x46070c0060000600000000560000000000010000 .white)) (h4122 : Safe .white (position 0x46700c0060000600000000560000000000010000 .white)) : Safe .white (position 0x46000c0060700600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x46000c0060000600000700560000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x46000c0060000600070000560000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x46000c0060070600000000560000000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x46070c0060000600000000560000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x46700c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h4112 (.cons h4121 (.cons h4114 (.cons h4118 (.cons h4122 .nil)))))

theorem step4124 (h4123 : Safe .white (position 0x46000c0060700600000000560000000000010000 .black)) : Safe .white (position 0x46000c0060700600000000060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x46000c0060700600000000560000000000010000 .black)⟩]) (by decide) (.cons h4123 .nil)

theorem step4125 (h4116 : Safe .white (position 0x46000c0060000600000070060000500000010000 .white)) (h4120 : Safe .white (position 0x46000c0060007600000000060000500000010000 .white)) (h4124 : Safe .white (position 0x46000c0060700600000000060000500000010000 .white)) : Safe .white (position 0x46000c0060000600000700060000500000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x46000c0060000600000070060000500000010000 .white)⟩, ⟨⟨(4,2),(3,3),none⟩,some (position 0x46000c0060007600000000060000500000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x46000c0060700600000000060000500000010000 .white)⟩]) (by decide) (.cons h4116 (.cons h4120 (.cons h4124 .nil)))

theorem step4126 (h4125 : Safe .white (position 0x46000c0060000600000700060000500000010000 .black)) : Safe .white (position 0x46000c0060000600005700060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x46000c0060000600000700060000500000010000 .black)⟩]) (by decide) (.cons h4125 .nil)

theorem step4127  : Safe .white (position 0x46000c0060000600000000560000000007010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4128  : Safe .white (position 0x46000c0060000600000000560000000070010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4129  : Safe .white (position 0x46000c0060000600000000567000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4130  : Safe .white (position 0x46000c0060000600700000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4131 (h4127 : Safe .white (position 0x46000c0060000600000000560000000007010000 .white)) (h4128 : Safe .white (position 0x46000c0060000600000000560000000070010000 .white)) (h4129 : Safe .white (position 0x46000c0060000600000000567000000000010000 .white)) (h4121 : Safe .white (position 0x46000c0060000600070000560000000000010000 .white)) (h4130 : Safe .white (position 0x46000c0060000600700000560000000000010000 .white)) : Safe .white (position 0x46000c0060000600000000560700000000010000 .black) :=
  node_sound (es := [⟨⟨(6,1),(6,0),none⟩,some (position 0x46000c0060000600000000560000000007010000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x46000c0060000600000000560000000070010000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x46000c0060000600000000567000000000010000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x46000c0060000600070000560000000000010000 .white)⟩, ⟨⟨(6,1),(7,2),none⟩,some (position 0x46000c0060000600700000560000000000010000 .white)⟩]) (by decide) (.cons h4127 (.cons h4128 (.cons h4129 (.cons h4121 (.cons h4130 .nil)))))

theorem step4132 (h4131 : Safe .white (position 0x46000c0060000600000000560700000000010000 .black)) : Safe .white (position 0x46000c0060000600000000060700500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x46000c0060000600000000560700000000010000 .black)⟩]) (by decide) (.cons h4131 .nil)

theorem step4133  : Safe .white (position 0x46000c0060000600000000560700000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4134 (h4127 : Safe .white (position 0x46000c0060000600000000560000000007010000 .white)) (h4128 : Safe .white (position 0x46000c0060000600000000560000000070010000 .white)) (h4133 : Safe .white (position 0x46000c0060000600000000560700000000010000 .white)) (h4121 : Safe .white (position 0x46000c0060000600070000560000000000010000 .white)) (h4130 : Safe .white (position 0x46000c0060000600700000560000000000010000 .white)) : Safe .white (position 0x46000c0060000600000000567000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x46000c0060000600000000560000000007010000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x46000c0060000600000000560000000070010000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x46000c0060000600000000560700000000010000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x46000c0060000600070000560000000000010000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x46000c0060000600700000560000000000010000 .white)⟩]) (by decide) (.cons h4127 (.cons h4128 (.cons h4133 (.cons h4121 (.cons h4130 .nil)))))

theorem step4135 (h4134 : Safe .white (position 0x46000c0060000600000000567000000000010000 .black)) : Safe .white (position 0x46000c0060000600000000067000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x46000c0060000600000000567000000000010000 .black)⟩]) (by decide) (.cons h4134 .nil)

theorem step4136  : Safe .white (position 0x46000c0070000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4137 (h4133 : Safe .white (position 0x46000c0060000600000000560700000000010000 .white)) (h4129 : Safe .white (position 0x46000c0060000600000000567000000000010000 .white)) (h4121 : Safe .white (position 0x46000c0060000600070000560000000000010000 .white)) (h4136 : Safe .white (position 0x46000c0070000600000000560000000000010000 .white)) : Safe .white (position 0x46000c0060000600700000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x46000c0060000600000000560700000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x46000c0060000600000000567000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0x46000c0060000600070000560000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x46000c0070000600000000560000000000010000 .white)⟩]) (by decide) (.cons h4133 (.cons h4129 (.cons h4121 (.cons h4136 .nil))))

theorem step4138 (h4137 : Safe .white (position 0x46000c0060000600700000560000000000010000 .black)) : Safe .white (position 0x46000c0060000600700000060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x46000c0060000600700000560000000000010000 .black)⟩]) (by decide) (.cons h4137 .nil)

theorem step4139  : Safe .white (position 0x46000c0000000600070000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4140  : Safe .white (position 0x46000c0000000600700000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4141  : Safe .white (position 0x47000c0000000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4142  : Safe .white (position 0x76000c0000000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4143 (h4139 : Safe .white (position 0x46000c0000000600070000560000000000010000 .white)) (h4140 : Safe .white (position 0x46000c0000000600700000560000000000010000 .white)) (h4141 : Safe .white (position 0x47000c0000000600000000560000000000010000 .white)) (h4142 : Safe .white (position 0x76000c0000000600000000560000000000010000 .white)) : Safe .white (position 0x46000c0070000600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x46000c0000000600070000560000000000010000 .white)⟩, ⟨⟨(7,3),(7,2),none⟩,some (position 0x46000c0000000600700000560000000000010000 .white)⟩, ⟨⟨(7,3),(6,4),none⟩,some (position 0x47000c0000000600000000560000000000010000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x76000c0000000600000000560000000000010000 .white)⟩]) (by decide) (.cons h4139 (.cons h4140 (.cons h4141 (.cons h4142 .nil))))

theorem step4144 (h4143 : Safe .white (position 0x46000c0070000600000000560000000000010000 .black)) : Safe .white (position 0x46000c0070000600000000060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x46000c0070000600000000560000000000010000 .black)⟩]) (by decide) (.cons h4143 .nil)

theorem step4145 (h4132 : Safe .white (position 0x46000c0060000600000000060700500000010000 .white)) (h4135 : Safe .white (position 0x46000c0060000600000000067000500000010000 .white)) (h4138 : Safe .white (position 0x46000c0060000600700000060000500000010000 .white)) (h4124 : Safe .white (position 0x46000c0060700600000000060000500000010000 .white)) (h4144 : Safe .white (position 0x46000c0070000600000000060000500000010000 .white)) : Safe .white (position 0x46000c0060000600070000060000500000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x46000c0060000600000000060700500000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x46000c0060000600000000067000500000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x46000c0060000600700000060000500000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x46000c0060700600000000060000500000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x46000c0070000600000000060000500000010000 .white)⟩]) (by decide) (.cons h4132 (.cons h4135 (.cons h4138 (.cons h4124 (.cons h4144 .nil)))))

theorem step4146 (h4145 : Safe .white (position 0x46000c0060000600070000060000500000010000 .black)) : Safe .white (position 0x46000c0060000600075000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x46000c0060000600070000060000500000010000 .black)⟩]) (by decide) (.cons h4145 .nil)

theorem step4147  : Safe .white (position 0x46000c0060700600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4148 (h4117 : Safe .white (position 0x46000c0060000600000070560000000000010000 .white)) (h4114 : Safe .white (position 0x46000c0060070600000000560000000000010000 .white)) (h4147 : Safe .white (position 0x46000c0060700600000000560000000000010000 .white)) : Safe .white (position 0x46000c0060000600000700560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x46000c0060000600000070560000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x46000c0060070600000000560000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x46000c0060700600000000560000000000010000 .white)⟩]) (by decide) (.cons h4117 (.cons h4114 (.cons h4147 .nil)))

theorem step4149 (h4148 : Safe .white (position 0x46000c0060000600000700560000000000010000 .black)) : Safe .white (position 0x46000c0060000600000700060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x46000c0060000600000700560000000000010000 .black)⟩]) (by decide) (.cons h4148 .nil)

theorem step4150  : Safe .white (position 0x700046000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4151  : Safe .white (position 0x7000046000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4152 (h4114 : Safe .white (position 0x46000c0060070600000000560000000000010000 .white)) (h4147 : Safe .white (position 0x46000c0060700600000000560000000000010000 .white)) (h4122 : Safe .white (position 0x46700c0060000600000000560000000000010000 .white)) (h4150 : Safe .white (position 0x700046000c0060000600000000560000000000010000 .white)) (h4151 : Safe .white (position 0x7000046000c0060000600000000560000000000010000 .white)) : Safe .white (position 0x46070c0060000600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x46000c0060070600000000560000000000010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x46000c0060700600000000560000000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x46700c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x700046000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x7000046000c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h4114 (.cons h4147 (.cons h4122 (.cons h4150 (.cons h4151 .nil)))))

theorem step4153 (h4152 : Safe .white (position 0x46070c0060000600000000560000000000010000 .black)) : Safe .white (position 0x46070c0060000600000000060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x46070c0060000600000000560000000000010000 .black)⟩]) (by decide) (.cons h4152 .nil)

theorem step4154 (h4114 : Safe .white (position 0x46000c0060070600000000560000000000010000 .white)) (h4147 : Safe .white (position 0x46000c0060700600000000560000000000010000 .white)) (h4118 : Safe .white (position 0x46070c0060000600000000560000000000010000 .white)) (h4151 : Safe .white (position 0x7000046000c0060000600000000560000000000010000 .white)) : Safe .white (position 0x46700c0060000600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x46000c0060070600000000560000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x46000c0060700600000000560000000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x46070c0060000600000000560000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000046000c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h4114 (.cons h4147 (.cons h4118 (.cons h4151 .nil))))

theorem step4155 (h4154 : Safe .white (position 0x46700c0060000600000000560000000000010000 .black)) : Safe .white (position 0x46700c0060000600000000060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x46700c0060000600000000560000000000010000 .black)⟩]) (by decide) (.cons h4154 .nil)

theorem step4156 (h4116 : Safe .white (position 0x46000c0060000600000070060000500000010000 .white)) (h4149 : Safe .white (position 0x46000c0060000600000700060000500000010000 .white)) (h4120 : Safe .white (position 0x46000c0060007600000000060000500000010000 .white)) (h4124 : Safe .white (position 0x46000c0060700600000000060000500000010000 .white)) (h4153 : Safe .white (position 0x46070c0060000600000000060000500000010000 .white)) (h4155 : Safe .white (position 0x46700c0060000600000000060000500000010000 .white)) : Safe .white (position 0x46000c0060070600000000060000500000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x46000c0060000600000070060000500000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x46000c0060000600000700060000500000010000 .white)⟩, ⟨⟨(4,3),(3,3),none⟩,some (position 0x46000c0060007600000000060000500000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x46000c0060700600000000060000500000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x46070c0060000600000000060000500000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x46700c0060000600000000060000500000010000 .white)⟩]) (by decide) (.cons h4116 (.cons h4149 (.cons h4120 (.cons h4124 (.cons h4153 (.cons h4155 .nil))))))

theorem step4157 (h4156 : Safe .white (position 0x46000c0060070600000000060000500000010000 .black)) : Safe .white (position 0x46000c0060070600005000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x46000c0060070600000000060000500000010000 .black)⟩]) (by decide) (.cons h4156 .nil)

theorem step4158  : Safe .white (position 0x70000000000046000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4159  : Safe .white (position 0x700000000000046000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4160 (h4118 : Safe .white (position 0x46070c0060000600000000560000000000010000 .white)) (h4122 : Safe .white (position 0x46700c0060000600000000560000000000010000 .white)) (h4150 : Safe .white (position 0x700046000c0060000600000000560000000000010000 .white)) (h4158 : Safe .white (position 0x70000000000046000c0060000600000000560000000000010000 .white)) (h4159 : Safe .white (position 0x700000000000046000c0060000600000000560000000000010000 .white)) : Safe .white (position 0x7000046000c0060000600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(4,4),none⟩,some (position 0x46070c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x46700c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x700046000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x70000000000046000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x700000000000046000c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h4118 (.cons h4122 (.cons h4150 (.cons h4158 (.cons h4159 .nil)))))

theorem step4161 (h4160 : Safe .white (position 0x7000046000c0060000600000000560000000000010000 .black)) : Safe .white (position 0x7000046000c0060000600000000060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x7000046000c0060000600000000560000000000010000 .black)⟩]) (by decide) (.cons h4160 .nil)

theorem step4162 (h4124 : Safe .white (position 0x46000c0060700600000000060000500000010000 .white)) (h4153 : Safe .white (position 0x46070c0060000600000000060000500000010000 .white)) (h4161 : Safe .white (position 0x7000046000c0060000600000000060000500000010000 .white)) : Safe .white (position 0x46700c0060000600000000060000500000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(5,3),none⟩,some (position 0x46000c0060700600000000060000500000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x46070c0060000600000000060000500000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000046000c0060000600000000060000500000010000 .white)⟩]) (by decide) (.cons h4124 (.cons h4153 (.cons h4161 .nil)))

theorem step4163 (h4162 : Safe .white (position 0x46700c0060000600000000060000500000010000 .black)) : Safe .white (position 0x46700c0060000600005000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x46700c0060000600000000060000500000010000 .black)⟩]) (by decide) (.cons h4162 .nil)

theorem step4164 (h4126 : Safe .white (position 0x46000c0060000600005700060000000000010000 .white)) (h4146 : Safe .white (position 0x46000c0060000600075000060000000000010000 .white)) (h4157 : Safe .white (position 0x46000c0060070600005000060000000000010000 .white)) (h4163 : Safe .white (position 0x46700c0060000600005000060000000000010000 .white)) : Safe .white (position 0x46000c0060700600005000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x46000c0060000600005700060000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x46000c0060000600075000060000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x46000c0060070600005000060000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x46700c0060000600005000060000000000010000 .white)⟩]) (by decide) (.cons h4126 (.cons h4146 (.cons h4157 (.cons h4163 .nil))))

theorem step4165 (h4164 : Safe .white (position 0x46000c0060700600005000060000000000010000 .black)) : Safe .white (position 0x46000c0060700000005006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(2,3),none⟩,some (position 0x46000c0060700600005000060000000000010000 .black)⟩]) (by decide) (.cons h4164 .nil)

theorem step4166  : Safe .white (position 0x4000000000000006000c0060000000000006560000070000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4167  : Safe .white (position 0x4000000000000006000c0060000000000007560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4168  : Safe .white (position 0x4000000000000006000c0060000000000706560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4169  : Safe .white (position 0x4000000000000006000c0060070000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4170  : Safe .white (position 0x400000000000000600000060000c00000076560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4171 (h4166 : Safe .white (position 0x4000000000000006000c0060000000000006560000070000010000 .white)) (h4167 : Safe .white (position 0x4000000000000006000c0060000000000007560000000000010000 .white)) (h4168 : Safe .white (position 0x4000000000000006000c0060000000000706560000000000010000 .white)) (h4169 : Safe .white (position 0x4000000000000006000c0060070000000006560000000000010000 .white)) (h4170 : Safe .white (position 0x400000000000000600000060000c00000076560000000000010000 .white)) : Safe .white (position 0x4000000000000006000c0060000000000076560000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x4000000000000006000c0060000000000006560000070000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x4000000000000006000c0060000000000007560000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x4000000000000006000c0060000000000706560000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x4000000000000006000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000000600000060000c00000076560000000000010000 .white)⟩]) (by decide) (.cons h4166 (.cons h4167 (.cons h4168 (.cons h4169 (.cons h4170 .nil)))))

theorem step4172 (h4171 : Safe .white (position 0x4000000000000006000c0060000000000076560000000000010000 .black)) : Safe .white (position 0x4000000000000006000c0060000000000076060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x4000000000000006000c0060000000000076560000000000010000 .black)⟩]) (by decide) (.cons h4171 .nil)

theorem step4173  : Safe .white (position 0x4000000000000006000c0060000000000076560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4174  : Safe .white (position 0x4000000000000006000c0060000000007006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4175  : Safe .white (position 0x4000000000000006000c0060700000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4176  : Safe .white (position 0x400000000000000600000060000c00000706560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4177 (h4173 : Safe .white (position 0x4000000000000006000c0060000000000076560000000000010000 .white)) (h4174 : Safe .white (position 0x4000000000000006000c0060000000007006560000000000010000 .white)) (h4169 : Safe .white (position 0x4000000000000006000c0060070000000006560000000000010000 .white)) (h4175 : Safe .white (position 0x4000000000000006000c0060700000000006560000000000010000 .white)) (h4176 : Safe .white (position 0x400000000000000600000060000c00000706560000000000010000 .white)) : Safe .white (position 0x4000000000000006000c0060000000000706560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x4000000000000006000c0060000000000076560000000000010000 .white)⟩, ⟨⟨(4,2),(5,2),none⟩,some (position 0x4000000000000006000c0060000000007006560000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x4000000000000006000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x4000000000000006000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000000600000060000c00000706560000000000010000 .white)⟩]) (by decide) (.cons h4173 (.cons h4174 (.cons h4169 (.cons h4175 (.cons h4176 .nil)))))

theorem step4178 (h4177 : Safe .white (position 0x4000000000000006000c0060000000000706560000000000010000 .black)) : Safe .white (position 0x4000000000000006000c0060000000000706060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x4000000000000006000c0060000000000706560000000000010000 .black)⟩]) (by decide) (.cons h4177 .nil)

theorem step4179  : Safe .white (position 0x4000000000000006000c0060000000070006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4180  : Safe .white (position 0x4000000000000006000c0067000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4181  : Safe .white (position 0x4000000000000006070c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4182  : Safe .white (position 0x4000000000000006700c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4183  : Safe .white (position 0x400000000000000600000060700c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4184 (h4168 : Safe .white (position 0x4000000000000006000c0060000000000706560000000000010000 .white)) (h4174 : Safe .white (position 0x4000000000000006000c0060000000007006560000000000010000 .white)) (h4179 : Safe .white (position 0x4000000000000006000c0060000000070006560000000000010000 .white)) (h4169 : Safe .white (position 0x4000000000000006000c0060070000000006560000000000010000 .white)) (h4180 : Safe .white (position 0x4000000000000006000c0067000000000006560000000000010000 .white)) (h4181 : Safe .white (position 0x4000000000000006070c0060000000000006560000000000010000 .white)) (h4182 : Safe .white (position 0x4000000000000006700c0060000000000006560000000000010000 .white)) (h4183 : Safe .white (position 0x400000000000000600000060700c00000006560000000000010000 .white)) : Safe .white (position 0x4000000000000006000c0060700000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x4000000000000006000c0060000000000706560000000000010000 .white)⟩, ⟨⟨(5,3),(5,2),none⟩,some (position 0x4000000000000006000c0060000000007006560000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x4000000000000006000c0060000000070006560000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x4000000000000006000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0x4000000000000006000c0067000000000006560000000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x4000000000000006070c0060000000000006560000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x4000000000000006700c0060000000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000000600000060700c00000006560000000000010000 .white)⟩]) (by decide) (.cons h4168 (.cons h4174 (.cons h4179 (.cons h4169 (.cons h4180 (.cons h4181 (.cons h4182 (.cons h4183 .nil))))))))

theorem step4185 (h4184 : Safe .white (position 0x4000000000000006000c0060700000000006560000000000010000 .black)) : Safe .white (position 0x4000000000000006000c0060700000000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x4000000000000006000c0060700000000006560000000000010000 .black)⟩]) (by decide) (.cons h4184 .nil)

theorem step4186  : Safe .white (position 0x4000000000700006000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4187  : Safe .white (position 0x400000000000000607000060000c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4188 (h4169 : Safe .white (position 0x4000000000000006000c0060070000000006560000000000010000 .white)) (h4175 : Safe .white (position 0x4000000000000006000c0060700000000006560000000000010000 .white)) (h4182 : Safe .white (position 0x4000000000000006700c0060000000000006560000000000010000 .white)) (h4186 : Safe .white (position 0x4000000000700006000c0060000000000006560000000000010000 .white)) (h4187 : Safe .white (position 0x400000000000000607000060000c00000006560000000000010000 .white)) : Safe .white (position 0x4000000000000006070c0060000000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x4000000000000006000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x4000000000000006000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x4000000000000006700c0060000000000006560000000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x4000000000700006000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000000607000060000c00000006560000000000010000 .white)⟩]) (by decide) (.cons h4169 (.cons h4175 (.cons h4182 (.cons h4186 (.cons h4187 .nil)))))

theorem step4189 (h4188 : Safe .white (position 0x4000000000000006070c0060000000000006560000000000010000 .black)) : Safe .white (position 0x4000000000000006070c0060000000000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x4000000000000006070c0060000000000006560000000000010000 .black)⟩]) (by decide) (.cons h4188 .nil)

theorem step4190  : Safe .white (position 0x400000000000000670000060000c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4191 (h4169 : Safe .white (position 0x4000000000000006000c0060070000000006560000000000010000 .white)) (h4175 : Safe .white (position 0x4000000000000006000c0060700000000006560000000000010000 .white)) (h4180 : Safe .white (position 0x4000000000000006000c0067000000000006560000000000010000 .white)) (h4181 : Safe .white (position 0x4000000000000006070c0060000000000006560000000000010000 .white)) (h4190 : Safe .white (position 0x400000000000000670000060000c00000006560000000000010000 .white)) : Safe .white (position 0x4000000000000006700c0060000000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x4000000000000006000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x4000000000000006000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x4000000000000006000c0067000000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x4000000000000006070c0060000000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000000670000060000c00000006560000000000010000 .white)⟩]) (by decide) (.cons h4169 (.cons h4175 (.cons h4180 (.cons h4181 (.cons h4190 .nil)))))

theorem step4192 (h4191 : Safe .white (position 0x4000000000000006700c0060000000000006560000000000010000 .black)) : Safe .white (position 0x4000000000000006700c0060000000000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x4000000000000006700c0060000000000006560000000000010000 .black)⟩]) (by decide) (.cons h4191 .nil)

theorem step4193 (h4172 : Safe .white (position 0x4000000000000006000c0060000000000076060000500000010000 .white)) (h4178 : Safe .white (position 0x4000000000000006000c0060000000000706060000500000010000 .white)) (h4185 : Safe .white (position 0x4000000000000006000c0060700000000006060000500000010000 .white)) (h4189 : Safe .white (position 0x4000000000000006070c0060000000000006060000500000010000 .white)) (h4192 : Safe .white (position 0x4000000000000006700c0060000000000006060000500000010000 .white)) : Safe .white (position 0x4000000000000006000c0060070000000006060000500000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x4000000000000006000c0060000000000076060000500000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x4000000000000006000c0060000000000706060000500000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x4000000000000006000c0060700000000006060000500000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x4000000000000006070c0060000000000006060000500000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x4000000000000006700c0060000000000006060000500000010000 .white)⟩]) (by decide) (.cons h4172 (.cons h4178 (.cons h4185 (.cons h4189 (.cons h4192 .nil)))))

theorem step4194 (h4193 : Safe .white (position 0x4000000000000006000c0060070000000006060000500000010000 .black)) : Safe .white (position 0x4000000000000006000c0060070000005006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x4000000000000006000c0060070000000006060000500000010000 .black)⟩]) (by decide) (.cons h4193 .nil)

theorem step4195  : Safe .white (position 0x4000000000000006000c7060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4196  : Safe .white (position 0x4000000000000706000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4197  : Safe .white (position 0x4000000000070006000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4198  : Safe .white (position 0x4000070000000006000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4199  : Safe .white (position 0x4000700000000006000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4200  : Safe .white (position 0x4007000000000006000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4201  : Safe .white (position 0x400000000000700600000060000c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4202 (h4195 : Safe .white (position 0x4000000000000006000c7060000000000006560000000000010000 .white)) (h4196 : Safe .white (position 0x4000000000000706000c0060000000000006560000000000010000 .white)) (h4197 : Safe .white (position 0x4000000000070006000c0060000000000006560000000000010000 .white)) (h4198 : Safe .white (position 0x4000070000000006000c0060000000000006560000000000010000 .white)) (h4199 : Safe .white (position 0x4000700000000006000c0060000000000006560000000000010000 .white)) (h4200 : Safe .white (position 0x4007000000000006000c0060000000000006560000000000010000 .white)) (h4201 : Safe .white (position 0x400000000000700600000060000c00000006560000000000010000 .white)) : Safe .white (position 0x4000000000007006000c0060000000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(1,4),none⟩,some (position 0x4000000000000006000c7060000000000006560000000000010000 .white)⟩, ⟨⟨(1,5),(0,5),none⟩,some (position 0x4000000000000706000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x4000000000070006000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x4000070000000006000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(1,5),(1,6),none⟩,some (position 0x4000700000000006000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x4007000000000006000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000000700600000060000c00000006560000000000010000 .white)⟩]) (by decide) (.cons h4195 (.cons h4196 (.cons h4197 (.cons h4198 (.cons h4199 (.cons h4200 (.cons h4201 .nil)))))))

theorem step4203 (h4202 : Safe .white (position 0x4000000000007006000c0060000000000006560000000000010000 .black)) : Safe .white (position 0x4000000000007006000c0060005000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x4000000000007006000c0060000000000006560000000000010000 .black)⟩]) (by decide) (.cons h4202 .nil)

theorem step4204  : Safe .white (position 0x4070000000000006000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4205  : Safe .white (position 0x4700000000000006000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4206  : Safe .white (position 0x400000000070000600000060000c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4207 (h4181 : Safe .white (position 0x4000000000000006070c0060000000000006560000000000010000 .white)) (h4197 : Safe .white (position 0x4000000000070006000c0060000000000006560000000000010000 .white)) (h4200 : Safe .white (position 0x4007000000000006000c0060000000000006560000000000010000 .white)) (h4204 : Safe .white (position 0x4070000000000006000c0060000000000006560000000000010000 .white)) (h4205 : Safe .white (position 0x4700000000000006000c0060000000000006560000000000010000 .white)) (h4206 : Safe .white (position 0x400000000070000600000060000c00000006560000000000010000 .white)) : Safe .white (position 0x4000000000700006000c0060000000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(4,4),none⟩,some (position 0x4000000000000006070c0060000000000006560000000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x4000000000070006000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x4007000000000006000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x4070000000000006000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x4700000000000006000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400000000070000600000060000c00000006560000000000010000 .white)⟩]) (by decide) (.cons h4181 (.cons h4197 (.cons h4200 (.cons h4204 (.cons h4205 (.cons h4206 .nil))))))

theorem step4208 (h4207 : Safe .white (position 0x4000000000700006000c0060000000000006560000000000010000 .black)) : Safe .white (position 0x4000000000700006000c0060005000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x4000000000700006000c0060000000000006560000000000010000 .black)⟩]) (by decide) (.cons h4207 .nil)

theorem step4209  : Safe .white (position 0x4000000000007006000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4210  : Safe .white (position 0x7004000000000000006000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessEarlierStrategy
