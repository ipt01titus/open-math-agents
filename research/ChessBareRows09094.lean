import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step9094 (h9089 : Safe .white (position 0x1c60600006000006000000000000700000 .white)) (h9090 : Safe .white (position 0x1c60600006000006000000000070000000 .white)) (h9091 : Safe .white (position 0x1c60600006000006000070000000000000 .white)) (h9092 : Safe .white (position 0x1c60600006000006000700000000000000 .white)) (h9093 : Safe .white (position 0x1c60600006000006007000000000000000 .white)) : Safe .white (position 0x1c60600006000006000000000007000000 .black) :=
  node_sound (es := [⟨⟨(6,0),(5,0),none⟩,some (position 0x1c60600006000006000000000000700000 .white)⟩, ⟨⟨(6,0),(7,0),none⟩,some (position 0x1c60600006000006000000000070000000 .white)⟩, ⟨⟨(6,0),(5,1),none⟩,some (position 0x1c60600006000006000070000000000000 .white)⟩, ⟨⟨(6,0),(6,1),none⟩,some (position 0x1c60600006000006000700000000000000 .white)⟩, ⟨⟨(6,0),(7,1),none⟩,some (position 0x1c60600006000006007000000000000000 .white)⟩]) (by decide) (.cons h9089 (.cons h9090 (.cons h9091 (.cons h9092 (.cons h9093 .nil)))))

theorem step9095 (h9094 : Safe .white (position 0x1c60600006000006000000000007000000 .black)) : Safe .white (position 0x10c60600006000006000000000007000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60600006000006000000000007000000 .black)⟩]) (by decide) (.cons h9094 .nil)

theorem step9096  : Safe .white (position 0x1c60600006000006000000000075000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9097  : Safe .white (position 0x1c60600006000006007000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9098  : Safe .white (position 0x1c60600006070006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9099 (h9079 : Safe .white (position 0x1c60600006000006000000000005700000 .white)) (h9085 : Safe .white (position 0x1c60600006000006000000000007000000 .white)) (h9096 : Safe .white (position 0x1c60600006000006000000000075000000 .white)) (h9081 : Safe .white (position 0x1c60600006000006000070000005000000 .white)) (h9097 : Safe .white (position 0x1c60600006000006007000000005000000 .white)) (h9098 : Safe .white (position 0x1c60600006070006000000000005000000 .white)) : Safe .white (position 0x1c60600006000006000700000005000000 .black) :=
  node_sound (es := [⟨⟨(6,1),(5,0),none⟩,some (position 0x1c60600006000006000000000005700000 .white)⟩, ⟨⟨(6,1),(6,0),none⟩,some (position 0x1c60600006000006000000000007000000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x1c60600006000006000000000075000000 .white)⟩, ⟨⟨(6,1),(5,1),none⟩,some (position 0x1c60600006000006000070000005000000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x1c60600006000006007000000005000000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x1c60600006070006000000000005000000 .white)⟩]) (by decide) (.cons h9079 (.cons h9085 (.cons h9096 (.cons h9081 (.cons h9097 (.cons h9098 .nil))))))

theorem step9100 (h9099 : Safe .white (position 0x1c60600006000006000700000005000000 .black)) : Safe .white (position 0x10c60600006000006000700000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60600006000006000700000005000000 .black)⟩]) (by decide) (.cons h9099 .nil)

theorem step9101  : Safe .white (position 0x1c60600006000076000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9102  : Safe .white (position 0x1c60670006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9103  : Safe .white (position 0x1c60700006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9104 (h9080 : Safe .white (position 0x1c60600006000006000000700005000000 .white)) (h9081 : Safe .white (position 0x1c60600006000006000070000005000000 .white)) (h9101 : Safe .white (position 0x1c60600006000076000000000005000000 .white)) (h9102 : Safe .white (position 0x1c60670006000006000000000005000000 .white)) (h9103 : Safe .white (position 0x1c60700006000006000000000005000000 .white)) : Safe .white (position 0x1c60600006000706000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,1),none⟩,some (position 0x1c60600006000006000000700005000000 .white)⟩, ⟨⟨(4,2),(5,1),none⟩,some (position 0x1c60600006000006000070000005000000 .white)⟩, ⟨⟨(4,2),(3,2),none⟩,some (position 0x1c60600006000076000000000005000000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x1c60670006000006000000000005000000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x1c60700006000006000000000005000000 .white)⟩]) (by decide) (.cons h9080 (.cons h9081 (.cons h9101 (.cons h9102 (.cons h9103 .nil)))))

theorem step9105 (h9104 : Safe .white (position 0x1c60600006000706000000000005000000 .black)) : Safe .white (position 0x10c60600006000706000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60600006000706000000000005000000 .black)⟩]) (by decide) (.cons h9104 .nil)

theorem step9106  : Safe .white (position 0x1c67600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9107  : Safe .white (position 0x1c70600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9108 (h9081 : Safe .white (position 0x1c60600006000006000070000005000000 .white)) (h9086 : Safe .white (position 0x1c60600006000006000700000005000000 .white)) (h9097 : Safe .white (position 0x1c60600006000006007000000005000000 .white)) (h9103 : Safe .white (position 0x1c60700006000006000000000005000000 .white)) (h9106 : Safe .white (position 0x1c67600006000006000000000005000000 .white)) (h9107 : Safe .white (position 0x1c70600006000006000000000005000000 .white)) : Safe .white (position 0x1c60600006070006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,2),(5,1),none⟩,some (position 0x1c60600006000006000070000005000000 .white)⟩, ⟨⟨(6,2),(6,1),none⟩,some (position 0x1c60600006000006000700000005000000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x1c60600006000006007000000005000000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x1c60700006000006000000000005000000 .white)⟩, ⟨⟨(6,2),(6,3),none⟩,some (position 0x1c67600006000006000000000005000000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x1c70600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9081 (.cons h9086 (.cons h9097 (.cons h9103 (.cons h9106 (.cons h9107 .nil))))))

theorem step9109 (h9108 : Safe .white (position 0x1c60600006070006000000000005000000 .black)) : Safe .white (position 0x10c60600006070006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60600006070006000000000005000000 .black)⟩]) (by decide) (.cons h9108 .nil)

theorem step9110 (h9083 : Safe .white (position 0x10c60600006000006000000000005070000 .white)) (h9088 : Safe .white (position 0x10c60600006000006000000000005700000 .white)) (h9095 : Safe .white (position 0x10c60600006000006000000000007000000 .white)) (h9100 : Safe .white (position 0x10c60600006000006000700000005000000 .white)) (h9105 : Safe .white (position 0x10c60600006000706000000000005000000 .white)) (h9109 : Safe .white (position 0x10c60600006070006000000000005000000 .white)) : Safe .white (position 0x10c60600006000006000070000005000000 .black) :=
  node_sound (es := [⟨⟨(5,1),(4,0),none⟩,some (position 0x10c60600006000006000000000005070000 .white)⟩, ⟨⟨(5,1),(5,0),none⟩,some (position 0x10c60600006000006000000000005700000 .white)⟩, ⟨⟨(5,1),(6,0),none⟩,some (position 0x10c60600006000006000000000007000000 .white)⟩, ⟨⟨(5,1),(6,1),none⟩,some (position 0x10c60600006000006000700000005000000 .white)⟩, ⟨⟨(5,1),(4,2),none⟩,some (position 0x10c60600006000706000000000005000000 .white)⟩, ⟨⟨(5,1),(6,2),none⟩,some (position 0x10c60600006070006000000000005000000 .white)⟩]) (by decide) (.cons h9083 (.cons h9088 (.cons h9095 (.cons h9100 (.cons h9105 (.cons h9109 .nil))))))

theorem step9111 (h9110 : Safe .white (position 0x10c60600006000006000070000005000000 .black)) : Safe .white (position 0xc0c60600106000006000070000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x10c60600006000006000070000005000000 .black)⟩]) (by decide) (.cons h9110 .nil)

theorem step9112 (h9085 : Safe .white (position 0x1c60600006000006000000000007000000 .white)) (h9086 : Safe .white (position 0x1c60600006000006000700000005000000 .white)) (h9097 : Safe .white (position 0x1c60600006000006007000000005000000 .white)) : Safe .white (position 0x1c60600006000006000000000075000000 .black) :=
  node_sound (es := [⟨⟨(7,0),(6,0),none⟩,some (position 0x1c60600006000006000000000007000000 .white)⟩, ⟨⟨(7,0),(6,1),none⟩,some (position 0x1c60600006000006000700000005000000 .white)⟩, ⟨⟨(7,0),(7,1),none⟩,some (position 0x1c60600006000006007000000005000000 .white)⟩]) (by decide) (.cons h9085 (.cons h9086 (.cons h9097 .nil)))

theorem step9113 (h9112 : Safe .white (position 0x1c60600006000006000000000075000000 .black)) : Safe .white (position 0x10c60600006000006000000000075000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60600006000006000000000075000000 .black)⟩]) (by decide) (.cons h9112 .nil)

theorem step9114  : Safe .white (position 0x1c60600006000706000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9115 (h9084 : Safe .white (position 0x1c60600006000006000000000005070000 .white)) (h9079 : Safe .white (position 0x1c60600006000006000000000005700000 .white)) (h9085 : Safe .white (position 0x1c60600006000006000000000007000000 .white)) (h9086 : Safe .white (position 0x1c60600006000006000700000005000000 .white)) (h9114 : Safe .white (position 0x1c60600006000706000000000005000000 .white)) (h9098 : Safe .white (position 0x1c60600006070006000000000005000000 .white)) : Safe .white (position 0x1c60600006000006000070000005000000 .black) :=
  node_sound (es := [⟨⟨(5,1),(4,0),none⟩,some (position 0x1c60600006000006000000000005070000 .white)⟩, ⟨⟨(5,1),(5,0),none⟩,some (position 0x1c60600006000006000000000005700000 .white)⟩, ⟨⟨(5,1),(6,0),none⟩,some (position 0x1c60600006000006000000000007000000 .white)⟩, ⟨⟨(5,1),(6,1),none⟩,some (position 0x1c60600006000006000700000005000000 .white)⟩, ⟨⟨(5,1),(4,2),none⟩,some (position 0x1c60600006000706000000000005000000 .white)⟩, ⟨⟨(5,1),(6,2),none⟩,some (position 0x1c60600006070006000000000005000000 .white)⟩]) (by decide) (.cons h9084 (.cons h9079 (.cons h9085 (.cons h9086 (.cons h9114 (.cons h9098 .nil))))))

theorem step9116 (h9115 : Safe .white (position 0x1c60600006000006000070000005000000 .black)) : Safe .white (position 0x10c60600006000006000070000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60600006000006000070000005000000 .black)⟩]) (by decide) (.cons h9115 .nil)

theorem step9117 (h9085 : Safe .white (position 0x1c60600006000006000000000007000000 .white)) (h9096 : Safe .white (position 0x1c60600006000006000000000075000000 .white)) (h9086 : Safe .white (position 0x1c60600006000006000700000005000000 .white)) (h9098 : Safe .white (position 0x1c60600006070006000000000005000000 .white)) : Safe .white (position 0x1c60600006000006007000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x1c60600006000006000000000007000000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x1c60600006000006000000000075000000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x1c60600006000006000700000005000000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x1c60600006070006000000000005000000 .white)⟩]) (by decide) (.cons h9085 (.cons h9096 (.cons h9086 (.cons h9098 .nil))))

theorem step9118 (h9117 : Safe .white (position 0x1c60600006000006007000000005000000 .black)) : Safe .white (position 0x10c60600006000006007000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60600006000006007000000005000000 .black)⟩]) (by decide) (.cons h9117 .nil)

theorem step9119 (h9088 : Safe .white (position 0x10c60600006000006000000000005700000 .white)) (h9095 : Safe .white (position 0x10c60600006000006000000000007000000 .white)) (h9113 : Safe .white (position 0x10c60600006000006000000000075000000 .white)) (h9116 : Safe .white (position 0x10c60600006000006000070000005000000 .white)) (h9118 : Safe .white (position 0x10c60600006000006007000000005000000 .white)) (h9109 : Safe .white (position 0x10c60600006070006000000000005000000 .white)) : Safe .white (position 0x10c60600006000006000700000005000000 .black) :=
  node_sound (es := [⟨⟨(6,1),(5,0),none⟩,some (position 0x10c60600006000006000000000005700000 .white)⟩, ⟨⟨(6,1),(6,0),none⟩,some (position 0x10c60600006000006000000000007000000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x10c60600006000006000000000075000000 .white)⟩, ⟨⟨(6,1),(5,1),none⟩,some (position 0x10c60600006000006000070000005000000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x10c60600006000006007000000005000000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x10c60600006070006000000000005000000 .white)⟩]) (by decide) (.cons h9088 (.cons h9095 (.cons h9113 (.cons h9116 (.cons h9118 (.cons h9109 .nil))))))

theorem step9120 (h9119 : Safe .white (position 0x10c60600006000006000700000005000000 .black)) : Safe .white (position 0xc0c60600106000006000700000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x10c60600006000006000700000005000000 .black)⟩]) (by decide) (.cons h9119 .nil)

theorem step9121 (h9095 : Safe .white (position 0x10c60600006000006000000000007000000 .white)) (h9113 : Safe .white (position 0x10c60600006000006000000000075000000 .white)) (h9100 : Safe .white (position 0x10c60600006000006000700000005000000 .white)) (h9109 : Safe .white (position 0x10c60600006070006000000000005000000 .white)) : Safe .white (position 0x10c60600006000006007000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x10c60600006000006000000000007000000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x10c60600006000006000000000075000000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x10c60600006000006000700000005000000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x10c60600006070006000000000005000000 .white)⟩]) (by decide) (.cons h9095 (.cons h9113 (.cons h9100 (.cons h9109 .nil))))

theorem step9122 (h9121 : Safe .white (position 0x10c60600006000006007000000005000000 .black)) : Safe .white (position 0xc0c60600106000006007000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x10c60600006000006007000000005000000 .black)⟩]) (by decide) (.cons h9121 .nil)

theorem step9123  : Safe .white (position 0x1c60000006000006000000700005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9124  : Safe .white (position 0x1c60000006000006000070000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9125  : Safe .white (position 0x1c60000006000076000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9126  : Safe .white (position 0x1c60070006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9127 (h9123 : Safe .white (position 0x1c60000006000006000000700005000000 .white)) (h9124 : Safe .white (position 0x1c60000006000006000070000005000000 .white)) (h9125 : Safe .white (position 0x1c60000006000076000000000005000000 .white)) (h9126 : Safe .white (position 0x1c60070006000006000000000005000000 .white)) (h9103 : Safe .white (position 0x1c60700006000006000000000005000000 .white)) : Safe .white (position 0x1c60000006000706000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,1),none⟩,some (position 0x1c60000006000006000000700005000000 .white)⟩, ⟨⟨(4,2),(5,1),none⟩,some (position 0x1c60000006000006000070000005000000 .white)⟩, ⟨⟨(4,2),(3,2),none⟩,some (position 0x1c60000006000076000000000005000000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x1c60070006000006000000000005000000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x1c60700006000006000000000005000000 .white)⟩]) (by decide) (.cons h9123 (.cons h9124 (.cons h9125 (.cons h9126 (.cons h9103 .nil)))))

theorem step9128 (h9127 : Safe .white (position 0x1c60000006000706000000000005000000 .black)) : Safe .white (position 0x10c60000006000706000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60000006000706000000000005000000 .black)⟩]) (by decide) (.cons h9127 .nil)

theorem step9129  : Safe .white (position 0x1c60000006000006000700000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9130  : Safe .white (position 0x1c60000006000006007000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9131  : Safe .white (position 0x1c67000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9132 (h9124 : Safe .white (position 0x1c60000006000006000070000005000000 .white)) (h9129 : Safe .white (position 0x1c60000006000006000700000005000000 .white)) (h9130 : Safe .white (position 0x1c60000006000006007000000005000000 .white)) (h9103 : Safe .white (position 0x1c60700006000006000000000005000000 .white)) (h9131 : Safe .white (position 0x1c67000006000006000000000005000000 .white)) (h6205 : Safe .white (position 0x1c70000006000006000000000005000000 .white)) : Safe .white (position 0x1c60000006070006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,2),(5,1),none⟩,some (position 0x1c60000006000006000070000005000000 .white)⟩, ⟨⟨(6,2),(6,1),none⟩,some (position 0x1c60000006000006000700000005000000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x1c60000006000006007000000005000000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x1c60700006000006000000000005000000 .white)⟩, ⟨⟨(6,2),(6,3),none⟩,some (position 0x1c67000006000006000000000005000000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x1c70000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9124 (.cons h9129 (.cons h9130 (.cons h9103 (.cons h9131 (.cons h6205 .nil))))))

theorem step9133 (h9132 : Safe .white (position 0x1c60000006070006000000000005000000 .black)) : Safe .white (position 0x10c60000006070006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60000006070006000000000005000000 .black)⟩]) (by decide) (.cons h9132 .nil)

theorem step9134  : Safe .white (position 0x1c60000006000706000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9135  : Safe .white (position 0x701c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9136  : Safe .white (position 0x7001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9137  : Safe .white (position 0x70001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9138 (h9125 : Safe .white (position 0x1c60000006000076000000000005000000 .white)) (h9134 : Safe .white (position 0x1c60000006000706000000000005000000 .white)) (h9103 : Safe .white (position 0x1c60700006000006000000000005000000 .white)) (h9135 : Safe .white (position 0x701c60000006000006000000000005000000 .white)) (h9136 : Safe .white (position 0x7001c60000006000006000000000005000000 .white)) (h9137 : Safe .white (position 0x70001c60000006000006000000000005000000 .white)) : Safe .white (position 0x1c60070006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x1c60000006000076000000000005000000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x1c60000006000706000000000005000000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x1c60700006000006000000000005000000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x701c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x7001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x70001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9125 (.cons h9134 (.cons h9103 (.cons h9135 (.cons h9136 (.cons h9137 .nil))))))

theorem step9139 (h9138 : Safe .white (position 0x1c60070006000006000000000005000000 .black)) : Safe .white (position 0x10c60070006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60070006000006000000000005000000 .black)⟩]) (by decide) (.cons h9138 .nil)

theorem step9140  : Safe .white (position 0x1c60000006070006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9141  : Safe .white (position 0x7000001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9142 (h9140 : Safe .white (position 0x1c60000006070006000000000005000000 .white)) (h9103 : Safe .white (position 0x1c60700006000006000000000005000000 .white)) (h6205 : Safe .white (position 0x1c70000006000006000000000005000000 .white)) (h9137 : Safe .white (position 0x70001c60000006000006000000000005000000 .white)) (h9141 : Safe .white (position 0x7000001c60000006000006000000000005000000 .white)) : Safe .white (position 0x1c67000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x1c60000006070006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x1c60700006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x1c70000006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x70001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x7000001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9140 (.cons h9103 (.cons h6205 (.cons h9137 (.cons h9141 .nil)))))

theorem step9143 (h9142 : Safe .white (position 0x1c67000006000006000000000005000000 .black)) : Safe .white (position 0x10c67000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c67000006000006000000000005000000 .black)⟩]) (by decide) (.cons h9142 .nil)

theorem step9144  : Safe .white (position 0x70000000001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9145  : Safe .white (position 0x700000000001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9146  : Safe .white (position 0x7000000000001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9147 (h9126 : Safe .white (position 0x1c60070006000006000000000005000000 .white)) (h9103 : Safe .white (position 0x1c60700006000006000000000005000000 .white)) (h9135 : Safe .white (position 0x701c60000006000006000000000005000000 .white)) (h9137 : Safe .white (position 0x70001c60000006000006000000000005000000 .white)) (h9144 : Safe .white (position 0x70000000001c60000006000006000000000005000000 .white)) (h9145 : Safe .white (position 0x700000000001c60000006000006000000000005000000 .white)) (h9146 : Safe .white (position 0x7000000000001c60000006000006000000000005000000 .white)) : Safe .white (position 0x7001c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x1c60070006000006000000000005000000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x1c60700006000006000000000005000000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0x701c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x70001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x70000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x700000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x7000000000001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9126 (.cons h9103 (.cons h9135 (.cons h9137 (.cons h9144 (.cons h9145 (.cons h9146 .nil)))))))

theorem step9148 (h9147 : Safe .white (position 0x7001c60000006000006000000000005000000 .black)) : Safe .white (position 0x7010c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x7001c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h9147 .nil)

theorem step9149  : Safe .white (position 0x70000000000001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9150 (h9126 : Safe .white (position 0x1c60070006000006000000000005000000 .white)) (h9103 : Safe .white (position 0x1c60700006000006000000000005000000 .white)) (h9131 : Safe .white (position 0x1c67000006000006000000000005000000 .white)) (h9136 : Safe .white (position 0x7001c60000006000006000000000005000000 .white)) (h9145 : Safe .white (position 0x700000000001c60000006000006000000000005000000 .white)) (h9146 : Safe .white (position 0x7000000000001c60000006000006000000000005000000 .white)) (h9149 : Safe .white (position 0x70000000000001c60000006000006000000000005000000 .white)) : Safe .white (position 0x70001c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x1c60070006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x1c60700006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x1c67000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x7001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x70000000000001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9126 (.cons h9103 (.cons h9131 (.cons h9136 (.cons h9145 (.cons h9146 (.cons h9149 .nil)))))))

theorem step9151 (h9150 : Safe .white (position 0x70001c60000006000006000000000005000000 .black)) : Safe .white (position 0x70010c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x70001c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h9150 .nil)

theorem step9152 (h9128 : Safe .white (position 0x10c60000006000706000000000005000000 .white)) (h9133 : Safe .white (position 0x10c60000006070006000000000005000000 .white)) (h9139 : Safe .white (position 0x10c60070006000006000000000005000000 .white)) (h9143 : Safe .white (position 0x10c67000006000006000000000005000000 .white)) (h9148 : Safe .white (position 0x7010c60000006000006000000000005000000 .white)) (h9151 : Safe .white (position 0x70010c60000006000006000000000005000000 .white)) : Safe .white (position 0x10c60700006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x10c60000006000706000000000005000000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x10c60000006070006000000000005000000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x10c60070006000006000000000005000000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0x10c67000006000006000000000005000000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x7010c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x70010c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9128 (.cons h9133 (.cons h9139 (.cons h9143 (.cons h9148 (.cons h9151 .nil))))))

theorem step9153 (h9152 : Safe .white (position 0x10c60700006000006000000000005000000 .black)) : Safe .white (position 0xc0c60700106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x10c60700006000006000000000005000000 .black)⟩]) (by decide) (.cons h9152 .nil)

theorem step9154 (h9134 : Safe .white (position 0x1c60000006000706000000000005000000 .white)) (h9140 : Safe .white (position 0x1c60000006070006000000000005000000 .white)) (h9126 : Safe .white (position 0x1c60070006000006000000000005000000 .white)) (h9131 : Safe .white (position 0x1c67000006000006000000000005000000 .white)) (h9136 : Safe .white (position 0x7001c60000006000006000000000005000000 .white)) (h9137 : Safe .white (position 0x70001c60000006000006000000000005000000 .white)) : Safe .white (position 0x1c60700006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x1c60000006000706000000000005000000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x1c60000006070006000000000005000000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x1c60070006000006000000000005000000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0x1c67000006000006000000000005000000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x7001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x70001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9134 (.cons h9140 (.cons h9126 (.cons h9131 (.cons h9136 (.cons h9137 .nil))))))

theorem step9155 (h9154 : Safe .white (position 0x1c60700006000006000000000005000000 .black)) : Safe .white (position 0x10c60700006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60700006000006000000000005000000 .black)⟩]) (by decide) (.cons h9154 .nil)

theorem step9156  : Safe .white (position 0x1c00600006070006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9157  : Safe .white (position 0x1c07600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9158  : Safe .white (position 0x7000001c00600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9159 (h9156 : Safe .white (position 0x1c00600006070006000000000005000000 .white)) (h9157 : Safe .white (position 0x1c07600006000006000000000005000000 .white)) (h9158 : Safe .white (position 0x7000001c00600006000006000000000005000000 .white)) : Safe .white (position 0x1c70600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x1c00600006070006000000000005000000 .white)⟩, ⟨⟨(7,3),(6,3),none⟩,some (position 0x1c07600006000006000000000005000000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x7000001c00600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9156 (.cons h9157 (.cons h9158 .nil)))

theorem step9160 (h9159 : Safe .white (position 0x1c70600006000006000000000005000000 .black)) : Safe .white (position 0x10c70600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c70600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9159 .nil)

theorem step9161  : Safe .white (position 0x700000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9162  : Safe .white (position 0x7000000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9163  : Safe .white (position 0x70000000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9164 (h9102 : Safe .white (position 0x1c60670006000006000000000005000000 .white)) (h9103 : Safe .white (position 0x1c60700006000006000000000005000000 .white)) (h9106 : Safe .white (position 0x1c67600006000006000000000005000000 .white)) (h9161 : Safe .white (position 0x700000000001c60600006000006000000000005000000 .white)) (h9162 : Safe .white (position 0x7000000000001c60600006000006000000000005000000 .white)) (h9163 : Safe .white (position 0x70000000000001c60600006000006000000000005000000 .white)) : Safe .white (position 0x70001c60600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x1c60670006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x1c60700006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x1c67600006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x70000000000001c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9102 (.cons h9103 (.cons h9106 (.cons h9161 (.cons h9162 (.cons h9163 .nil))))))

theorem step9165 (h9164 : Safe .white (position 0x70001c60600006000006000000000005000000 .black)) : Safe .white (position 0x70010c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x70001c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9164 .nil)

theorem step9166  : Safe .white (position 0x700000000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9167 (h9106 : Safe .white (position 0x1c67600006000006000000000005000000 .white)) (h9107 : Safe .white (position 0x1c70600006000006000000000005000000 .white)) (h9163 : Safe .white (position 0x70000000000001c60600006000006000000000005000000 .white)) (h9166 : Safe .white (position 0x700000000000001c60600006000006000000000005000000 .white)) : Safe .white (position 0x7000001c60600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0x1c67600006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0x1c70600006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x70000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x700000000000001c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9106 (.cons h9107 (.cons h9163 (.cons h9166 .nil))))

theorem step9168 (h9167 : Safe .white (position 0x7000001c60600006000006000000000005000000 .black)) : Safe .white (position 0x7000010c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x7000001c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9167 .nil)

theorem step9169 (h9109 : Safe .white (position 0x10c60600006070006000000000005000000 .white)) (h9155 : Safe .white (position 0x10c60700006000006000000000005000000 .white)) (h9160 : Safe .white (position 0x10c70600006000006000000000005000000 .white)) (h9165 : Safe .white (position 0x70010c60600006000006000000000005000000 .white)) (h9168 : Safe .white (position 0x7000010c60600006000006000000000005000000 .white)) : Safe .white (position 0x10c67600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x10c60600006070006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x10c60700006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x10c70600006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x70010c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x7000010c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9109 (.cons h9155 (.cons h9160 (.cons h9165 (.cons h9168 .nil)))))

theorem step9170 (h9169 : Safe .white (position 0x10c67600006000006000000000005000000 .black)) : Safe .white (position 0xc0c67600106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x10c67600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9169 .nil)

theorem step9171  : Safe .white (position 0x1c00600006000006000070000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9172  : Safe .white (position 0x1c00600006000006000700000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9173  : Safe .white (position 0x1c00600006000006007000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9174 (h9171 : Safe .white (position 0x1c00600006000006000070000005000000 .white)) (h9172 : Safe .white (position 0x1c00600006000006000700000005000000 .white)) (h9173 : Safe .white (position 0x1c00600006000006007000000005000000 .white)) (h6203 : Safe .white (position 0x1c00700006000006000000000005000000 .white)) (h9157 : Safe .white (position 0x1c07600006000006000000000005000000 .white)) (h9107 : Safe .white (position 0x1c70600006000006000000000005000000 .white)) : Safe .white (position 0x1c00600006070006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,2),(5,1),none⟩,some (position 0x1c00600006000006000070000005000000 .white)⟩, ⟨⟨(6,2),(6,1),none⟩,some (position 0x1c00600006000006000700000005000000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x1c00600006000006007000000005000000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x1c00700006000006000000000005000000 .white)⟩, ⟨⟨(6,2),(6,3),none⟩,some (position 0x1c07600006000006000000000005000000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x1c70600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9171 (.cons h9172 (.cons h9173 (.cons h6203 (.cons h9157 (.cons h9107 .nil))))))

theorem step9175 (h9174 : Safe .white (position 0x1c00600006070006000000000005000000 .black)) : Safe .white (position 0x10c00600006070006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c00600006070006000000000005000000 .black)⟩]) (by decide) (.cons h9174 .nil)

theorem step9176  : Safe .white (position 0x70001c00600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9177 (h9156 : Safe .white (position 0x1c00600006070006000000000005000000 .white)) (h6203 : Safe .white (position 0x1c00700006000006000000000005000000 .white)) (h9107 : Safe .white (position 0x1c70600006000006000000000005000000 .white)) (h9176 : Safe .white (position 0x70001c00600006000006000000000005000000 .white)) (h9158 : Safe .white (position 0x7000001c00600006000006000000000005000000 .white)) : Safe .white (position 0x1c07600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x1c00600006070006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x1c00700006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x1c70600006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x70001c00600006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x7000001c00600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9156 (.cons h6203 (.cons h9107 (.cons h9176 (.cons h9158 .nil)))))

theorem step9178 (h9177 : Safe .white (position 0x1c07600006000006000000000005000000 .black)) : Safe .white (position 0x10c07600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c07600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9177 .nil)

theorem step9179  : Safe .white (position 0x70000000000001c00600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9180  : Safe .white (position 0x700000000000001c00600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9181 (h9157 : Safe .white (position 0x1c07600006000006000000000005000000 .white)) (h9107 : Safe .white (position 0x1c70600006000006000000000005000000 .white)) (h9179 : Safe .white (position 0x70000000000001c00600006000006000000000005000000 .white)) (h9180 : Safe .white (position 0x700000000000001c00600006000006000000000005000000 .white)) : Safe .white (position 0x7000001c00600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0x1c07600006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0x1c70600006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x70000000000001c00600006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x700000000000001c00600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9157 (.cons h9107 (.cons h9179 (.cons h9180 .nil))))

theorem step9182 (h9181 : Safe .white (position 0x7000001c00600006000006000000000005000000 .black)) : Safe .white (position 0x7000010c00600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x7000001c00600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9181 .nil)

theorem step9183 (h9175 : Safe .white (position 0x10c00600006070006000000000005000000 .white)) (h9178 : Safe .white (position 0x10c07600006000006000000000005000000 .white)) (h9182 : Safe .white (position 0x7000010c00600006000006000000000005000000 .white)) : Safe .white (position 0x10c70600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x10c00600006070006000000000005000000 .white)⟩, ⟨⟨(7,3),(6,3),none⟩,some (position 0x10c07600006000006000000000005000000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x7000010c00600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9175 (.cons h9178 (.cons h9182 .nil)))

theorem step9184 (h9183 : Safe .white (position 0x10c70600006000006000000000005000000 .black)) : Safe .white (position 0xc0c70600106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x10c70600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9183 .nil)

theorem step9185 (h9111 : Safe .white (position 0xc0c60600106000006000070000005000000 .white)) (h9120 : Safe .white (position 0xc0c60600106000006000700000005000000 .white)) (h9122 : Safe .white (position 0xc0c60600106000006007000000005000000 .white)) (h9153 : Safe .white (position 0xc0c60700106000006000000000005000000 .white)) (h9170 : Safe .white (position 0xc0c67600106000006000000000005000000 .white)) (h9184 : Safe .white (position 0xc0c70600106000006000000000005000000 .white)) : Safe .white (position 0xc0c60600106070006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,2),(5,1),none⟩,some (position 0xc0c60600106000006000070000005000000 .white)⟩, ⟨⟨(6,2),(6,1),none⟩,some (position 0xc0c60600106000006000700000005000000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0xc0c60600106000006007000000005000000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc0c60700106000006000000000005000000 .white)⟩, ⟨⟨(6,2),(6,3),none⟩,some (position 0xc0c67600106000006000000000005000000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc0c70600106000006000000000005000000 .white)⟩]) (by decide) (.cons h9111 (.cons h9120 (.cons h9122 (.cons h9153 (.cons h9170 (.cons h9184 .nil))))))

theorem step9186 (h9185 : Safe .white (position 0xc0c60600106070006000000000005000000 .black)) : Safe .white (position 0xc0c60600006070016000000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0xc0c60600106070006000000000005000000 .black)⟩]) (by decide) (.cons h9185 .nil)

theorem step9187  : Safe .white (position 0x1c60000006000006000000000005000700 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9188  : Safe .white (position 0x1c60000006000006000000000005007000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9189  : Safe .white (position 0x1c60000006000006000000000005070000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9190  : Safe .white (position 0x1c60000006000006000000070005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9191  : Safe .white (position 0x1c60000006000007000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9192 (h9187 : Safe .white (position 0x1c60000006000006000000000005000700 .white)) (h9188 : Safe .white (position 0x1c60000006000006000000000005007000 .white)) (h9189 : Safe .white (position 0x1c60000006000006000000000005070000 .white)) (h9190 : Safe .white (position 0x1c60000006000006000000070005000000 .white)) (h9191 : Safe .white (position 0x1c60000006000007000000000005000000 .white)) (h9125 : Safe .white (position 0x1c60000006000076000000000005000000 .white)) (h9134 : Safe .white (position 0x1c60000006000706000000000005000000 .white)) : Safe .white (position 0x1c60000006000006000000700005000000 .black) :=
  node_sound (es := [⟨⟨(3,1),(2,0),none⟩,some (position 0x1c60000006000006000000000005000700 .white)⟩, ⟨⟨(3,1),(3,0),none⟩,some (position 0x1c60000006000006000000000005007000 .white)⟩, ⟨⟨(3,1),(4,0),none⟩,some (position 0x1c60000006000006000000000005070000 .white)⟩, ⟨⟨(3,1),(2,1),none⟩,some (position 0x1c60000006000006000000070005000000 .white)⟩, ⟨⟨(3,1),(2,2),none⟩,some (position 0x1c60000006000007000000000005000000 .white)⟩, ⟨⟨(3,1),(3,2),none⟩,some (position 0x1c60000006000076000000000005000000 .white)⟩, ⟨⟨(3,1),(4,2),none⟩,some (position 0x1c60000006000706000000000005000000 .white)⟩]) (by decide) (.cons h9187 (.cons h9188 (.cons h9189 (.cons h9190 (.cons h9191 (.cons h9125 (.cons h9134 .nil)))))))

theorem step9193 (h9192 : Safe .white (position 0x1c60000006000006000000700005000000 .black)) : Safe .white (position 0x10c60000006000006000000700005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60000006000006000000700005000000 .black)⟩]) (by decide) (.cons h9192 .nil)

theorem step9194  : Safe .white (position 0x1c60000006000006000000000005700000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9195  : Safe .white (position 0x1c60000006000006000000000007000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9196 (h9189 : Safe .white (position 0x1c60000006000006000000000005070000 .white)) (h9194 : Safe .white (position 0x1c60000006000006000000000005700000 .white)) (h9195 : Safe .white (position 0x1c60000006000006000000000007000000 .white)) (h9129 : Safe .white (position 0x1c60000006000006000700000005000000 .white)) (h9134 : Safe .white (position 0x1c60000006000706000000000005000000 .white)) (h9140 : Safe .white (position 0x1c60000006070006000000000005000000 .white)) : Safe .white (position 0x1c60000006000006000070000005000000 .black) :=
  node_sound (es := [⟨⟨(5,1),(4,0),none⟩,some (position 0x1c60000006000006000000000005070000 .white)⟩, ⟨⟨(5,1),(5,0),none⟩,some (position 0x1c60000006000006000000000005700000 .white)⟩, ⟨⟨(5,1),(6,0),none⟩,some (position 0x1c60000006000006000000000007000000 .white)⟩, ⟨⟨(5,1),(6,1),none⟩,some (position 0x1c60000006000006000700000005000000 .white)⟩, ⟨⟨(5,1),(4,2),none⟩,some (position 0x1c60000006000706000000000005000000 .white)⟩, ⟨⟨(5,1),(6,2),none⟩,some (position 0x1c60000006070006000000000005000000 .white)⟩]) (by decide) (.cons h9189 (.cons h9194 (.cons h9195 (.cons h9129 (.cons h9134 (.cons h9140 .nil))))))

theorem step9197 (h9196 : Safe .white (position 0x1c60000006000006000070000005000000 .black)) : Safe .white (position 0x10c60000006000006000070000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60000006000006000070000005000000 .black)⟩]) (by decide) (.cons h9196 .nil)

theorem step9198 (h9190 : Safe .white (position 0x1c60000006000006000000070005000000 .white)) (h9123 : Safe .white (position 0x1c60000006000006000000700005000000 .white)) (h9191 : Safe .white (position 0x1c60000006000007000000000005000000 .white)) (h9134 : Safe .white (position 0x1c60000006000706000000000005000000 .white)) (h9126 : Safe .white (position 0x1c60070006000006000000000005000000 .white)) : Safe .white (position 0x1c60000006000076000000000005000000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x1c60000006000006000000070005000000 .white)⟩, ⟨⟨(3,2),(3,1),none⟩,some (position 0x1c60000006000006000000700005000000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x1c60000006000007000000000005000000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x1c60000006000706000000000005000000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x1c60070006000006000000000005000000 .white)⟩]) (by decide) (.cons h9190 (.cons h9123 (.cons h9191 (.cons h9134 (.cons h9126 .nil)))))

theorem step9199 (h9198 : Safe .white (position 0x1c60000006000076000000000005000000 .black)) : Safe .white (position 0x10c60000006000076000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60000006000076000000000005000000 .black)⟩]) (by decide) (.cons h9198 .nil)

theorem step9200 (h9193 : Safe .white (position 0x10c60000006000006000000700005000000 .white)) (h9197 : Safe .white (position 0x10c60000006000006000070000005000000 .white)) (h9199 : Safe .white (position 0x10c60000006000076000000000005000000 .white)) (h9139 : Safe .white (position 0x10c60070006000006000000000005000000 .white)) (h9155 : Safe .white (position 0x10c60700006000006000000000005000000 .white)) : Safe .white (position 0x10c60000006000706000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,1),none⟩,some (position 0x10c60000006000006000000700005000000 .white)⟩, ⟨⟨(4,2),(5,1),none⟩,some (position 0x10c60000006000006000070000005000000 .white)⟩, ⟨⟨(4,2),(3,2),none⟩,some (position 0x10c60000006000076000000000005000000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x10c60070006000006000000000005000000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x10c60700006000006000000000005000000 .white)⟩]) (by decide) (.cons h9193 (.cons h9197 (.cons h9199 (.cons h9139 (.cons h9155 .nil)))))

theorem step9201 (h9200 : Safe .white (position 0x10c60000006000706000000000005000000 .black)) : Safe .white (position 0xc0c60000106000706000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x10c60000006000706000000000005000000 .black)⟩]) (by decide) (.cons h9200 .nil)

theorem step9202  : Safe .white (position 0x1c60000006000006000000000075000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9203 (h9194 : Safe .white (position 0x1c60000006000006000000000005700000 .white)) (h9195 : Safe .white (position 0x1c60000006000006000000000007000000 .white)) (h9202 : Safe .white (position 0x1c60000006000006000000000075000000 .white)) (h9124 : Safe .white (position 0x1c60000006000006000070000005000000 .white)) (h9130 : Safe .white (position 0x1c60000006000006007000000005000000 .white)) (h9140 : Safe .white (position 0x1c60000006070006000000000005000000 .white)) : Safe .white (position 0x1c60000006000006000700000005000000 .black) :=
  node_sound (es := [⟨⟨(6,1),(5,0),none⟩,some (position 0x1c60000006000006000000000005700000 .white)⟩, ⟨⟨(6,1),(6,0),none⟩,some (position 0x1c60000006000006000000000007000000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x1c60000006000006000000000075000000 .white)⟩, ⟨⟨(6,1),(5,1),none⟩,some (position 0x1c60000006000006000070000005000000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x1c60000006000006007000000005000000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x1c60000006070006000000000005000000 .white)⟩]) (by decide) (.cons h9194 (.cons h9195 (.cons h9202 (.cons h9124 (.cons h9130 (.cons h9140 .nil))))))

theorem step9204 (h9203 : Safe .white (position 0x1c60000006000006000700000005000000 .black)) : Safe .white (position 0x10c60000006000006000700000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60000006000006000700000005000000 .black)⟩]) (by decide) (.cons h9203 .nil)

theorem step9205 (h9195 : Safe .white (position 0x1c60000006000006000000000007000000 .white)) (h9202 : Safe .white (position 0x1c60000006000006000000000075000000 .white)) (h9129 : Safe .white (position 0x1c60000006000006000700000005000000 .white)) (h9140 : Safe .white (position 0x1c60000006070006000000000005000000 .white)) : Safe .white (position 0x1c60000006000006007000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x1c60000006000006000000000007000000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x1c60000006000006000000000075000000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x1c60000006000006000700000005000000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x1c60000006070006000000000005000000 .white)⟩]) (by decide) (.cons h9195 (.cons h9202 (.cons h9129 (.cons h9140 .nil))))

theorem step9206 (h9205 : Safe .white (position 0x1c60000006000006007000000005000000 .black)) : Safe .white (position 0x10c60000006000006007000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60000006000006007000000005000000 .black)⟩]) (by decide) (.cons h9205 .nil)

theorem step9207 (h9197 : Safe .white (position 0x10c60000006000006000070000005000000 .white)) (h9204 : Safe .white (position 0x10c60000006000006000700000005000000 .white)) (h9206 : Safe .white (position 0x10c60000006000006007000000005000000 .white)) (h9155 : Safe .white (position 0x10c60700006000006000000000005000000 .white)) (h9143 : Safe .white (position 0x10c67000006000006000000000005000000 .white)) (h6279 : Safe .white (position 0x10c70000006000006000000000005000000 .white)) : Safe .white (position 0x10c60000006070006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,2),(5,1),none⟩,some (position 0x10c60000006000006000070000005000000 .white)⟩, ⟨⟨(6,2),(6,1),none⟩,some (position 0x10c60000006000006000700000005000000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x10c60000006000006007000000005000000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x10c60700006000006000000000005000000 .white)⟩, ⟨⟨(6,2),(6,3),none⟩,some (position 0x10c67000006000006000000000005000000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x10c70000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9197 (.cons h9204 (.cons h9206 (.cons h9155 (.cons h9143 (.cons h6279 .nil))))))

theorem step9208 (h9207 : Safe .white (position 0x10c60000006070006000000000005000000 .black)) : Safe .white (position 0xc0c60000106070006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x10c60000006070006000000000005000000 .black)⟩]) (by decide) (.cons h9207 .nil)

theorem step9209 (h9199 : Safe .white (position 0x10c60000006000076000000000005000000 .white)) (h9128 : Safe .white (position 0x10c60000006000706000000000005000000 .white)) (h9155 : Safe .white (position 0x10c60700006000006000000000005000000 .white)) (h9148 : Safe .white (position 0x7010c60000006000006000000000005000000 .white)) (h9151 : Safe .white (position 0x70010c60000006000006000000000005000000 .white)) : Safe .white (position 0x10c60070006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x10c60000006000076000000000005000000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x10c60000006000706000000000005000000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x10c60700006000006000000000005000000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x7010c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x70010c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9199 (.cons h9128 (.cons h9155 (.cons h9148 (.cons h9151 .nil)))))

theorem step9210 (h9209 : Safe .white (position 0x10c60070006000006000000000005000000 .black)) : Safe .white (position 0xc0c60070106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x10c60070006000006000000000005000000 .black)⟩]) (by decide) (.cons h9209 .nil)

theorem step9211  : Safe .white (position 0x700000000000001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9212 (h9131 : Safe .white (position 0x1c67000006000006000000000005000000 .white)) (h6205 : Safe .white (position 0x1c70000006000006000000000005000000 .white)) (h9149 : Safe .white (position 0x70000000000001c60000006000006000000000005000000 .white)) (h9211 : Safe .white (position 0x700000000000001c60000006000006000000000005000000 .white)) : Safe .white (position 0x7000001c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0x1c67000006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0x1c70000006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x70000000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x700000000000001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9131 (.cons h6205 (.cons h9149 (.cons h9211 .nil))))

theorem step9213 (h9212 : Safe .white (position 0x7000001c60000006000006000000000005000000 .black)) : Safe .white (position 0x7000010c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x7000001c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h9212 .nil)

end ChessBareStrategy
