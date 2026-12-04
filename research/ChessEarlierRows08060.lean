import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step8060  : Safe .white (position 0x40000c0060000000000056060000000070010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8061  : Safe .white (position 0x40000c0060000000000056060700000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8062  : Safe .white (position 0x40000c0060000000000056067000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8063  : Safe .white (position 0x4000000060000c00000006060000005070010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8064  : Safe .white (position 0x4000000060000c00000006060700005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8065  : Safe .white (position 0x4000000060000c00000006067000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8066 (h8063 : Safe .white (position 0x4000000060000c00000006060000005070010000 .white)) (h8064 : Safe .white (position 0x4000000060000c00000006060700005000010000 .white)) (h8065 : Safe .white (position 0x4000000060000c00000006067000005000010000 .white)) : Safe .white (position 0x4000000060000c00000006060000005007010000 .black) :=
  node_sound (es := [⟨⟨(6,0),(7,0),none⟩,some (position 0x4000000060000c00000006060000005070010000 .white)⟩, ⟨⟨(6,0),(6,1),none⟩,some (position 0x4000000060000c00000006060700005000010000 .white)⟩, ⟨⟨(6,0),(7,1),none⟩,some (position 0x4000000060000c00000006067000005000010000 .white)⟩]) (by decide) (.cons h8063 (.cons h8064 (.cons h8065 .nil)))

theorem step8067 (h8066 : Safe .white (position 0x4000000060000c00000006060000005007010000 .black)) : Safe .white (position 0x4000000060000c00000056060000000007010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(1,1),none⟩,some (position 0x4000000060000c00000006060000005007010000 .black)⟩]) (by decide) (.cons h8066 .nil)

theorem step8068 (h8060 : Safe .white (position 0x40000c0060000000000056060000000070010000 .white)) (h8061 : Safe .white (position 0x40000c0060000000000056060700000000010000 .white)) (h8062 : Safe .white (position 0x40000c0060000000000056067000000000010000 .white)) (h8067 : Safe .white (position 0x4000000060000c00000056060000000007010000 .white)) : Safe .white (position 0x40000c0060000000000056060000000007010000 .black) :=
  node_sound (es := [⟨⟨(6,0),(7,0),none⟩,some (position 0x40000c0060000000000056060000000070010000 .white)⟩, ⟨⟨(6,0),(6,1),none⟩,some (position 0x40000c0060000000000056060700000000010000 .white)⟩, ⟨⟨(6,0),(7,1),none⟩,some (position 0x40000c0060000000000056067000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060000c00000056060000000007010000 .white)⟩]) (by decide) (.cons h8060 (.cons h8061 (.cons h8062 (.cons h8067 .nil))))

theorem step8069 (h8068 : Safe .white (position 0x40000c0060000000000056060000000007010000 .black)) : Safe .white (position 0x40000c0060500000000006060000000007010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x40000c0060000000000056060000000007010000 .black)⟩]) (by decide) (.cons h8068 .nil)

theorem step8070  : Safe .white (position 0x40000c0060000000000056060000000007010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8071  : Safe .white (position 0x4000000060000c00000006060000005007010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8072 (h8071 : Safe .white (position 0x4000000060000c00000006060000005007010000 .white)) (h8064 : Safe .white (position 0x4000000060000c00000006060700005000010000 .white)) (h8065 : Safe .white (position 0x4000000060000c00000006067000005000010000 .white)) : Safe .white (position 0x4000000060000c00000006060000005070010000 .black) :=
  node_sound (es := [⟨⟨(7,0),(6,0),none⟩,some (position 0x4000000060000c00000006060000005007010000 .white)⟩, ⟨⟨(7,0),(6,1),none⟩,some (position 0x4000000060000c00000006060700005000010000 .white)⟩, ⟨⟨(7,0),(7,1),none⟩,some (position 0x4000000060000c00000006067000005000010000 .white)⟩]) (by decide) (.cons h8071 (.cons h8064 (.cons h8065 .nil)))

theorem step8073 (h8072 : Safe .white (position 0x4000000060000c00000006060000005070010000 .black)) : Safe .white (position 0x4000000060000c00000056060000000070010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(1,1),none⟩,some (position 0x4000000060000c00000006060000005070010000 .black)⟩]) (by decide) (.cons h8072 .nil)

theorem step8074 (h8070 : Safe .white (position 0x40000c0060000000000056060000000007010000 .white)) (h8061 : Safe .white (position 0x40000c0060000000000056060700000000010000 .white)) (h8062 : Safe .white (position 0x40000c0060000000000056067000000000010000 .white)) (h8073 : Safe .white (position 0x4000000060000c00000056060000000070010000 .white)) : Safe .white (position 0x40000c0060000000000056060000000070010000 .black) :=
  node_sound (es := [⟨⟨(7,0),(6,0),none⟩,some (position 0x40000c0060000000000056060000000007010000 .white)⟩, ⟨⟨(7,0),(6,1),none⟩,some (position 0x40000c0060000000000056060700000000010000 .white)⟩, ⟨⟨(7,0),(7,1),none⟩,some (position 0x40000c0060000000000056067000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060000c00000056060000000070010000 .white)⟩]) (by decide) (.cons h8070 (.cons h8061 (.cons h8062 (.cons h8073 .nil))))

theorem step8075 (h8074 : Safe .white (position 0x40000c0060000000000056060000000070010000 .black)) : Safe .white (position 0x40000c0060500000000006060000000070010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x40000c0060000000000056060000000070010000 .black)⟩]) (by decide) (.cons h8074 .nil)

theorem step8076  : Safe .white (position 0x40000c0060000000700056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8077  : Safe .white (position 0x4000000060000c00070006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8078  : Safe .white (position 0x4000000060000c00700006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8079 (h8071 : Safe .white (position 0x4000000060000c00000006060000005007010000 .white)) (h8063 : Safe .white (position 0x4000000060000c00000006060000005070010000 .white)) (h8064 : Safe .white (position 0x4000000060000c00000006060700005000010000 .white)) (h8077 : Safe .white (position 0x4000000060000c00070006060000005000010000 .white)) (h8078 : Safe .white (position 0x4000000060000c00700006060000005000010000 .white)) : Safe .white (position 0x4000000060000c00000006067000005000010000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x4000000060000c00000006060000005007010000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x4000000060000c00000006060000005070010000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x4000000060000c00000006060700005000010000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x4000000060000c00070006060000005000010000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x4000000060000c00700006060000005000010000 .white)⟩]) (by decide) (.cons h8071 (.cons h8063 (.cons h8064 (.cons h8077 (.cons h8078 .nil)))))

theorem step8080 (h8079 : Safe .white (position 0x4000000060000c00000006067000005000010000 .black)) : Safe .white (position 0x4000000060000c00000056067000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(1,1),none⟩,some (position 0x4000000060000c00000006067000005000010000 .black)⟩]) (by decide) (.cons h8079 .nil)

theorem step8081 (h8070 : Safe .white (position 0x40000c0060000000000056060000000007010000 .white)) (h8060 : Safe .white (position 0x40000c0060000000000056060000000070010000 .white)) (h8061 : Safe .white (position 0x40000c0060000000000056060700000000010000 .white)) (h5692 : Safe .white (position 0x40000c0060000000070056060000000000010000 .white)) (h8076 : Safe .white (position 0x40000c0060000000700056060000000000010000 .white)) (h8080 : Safe .white (position 0x4000000060000c00000056067000000000010000 .white)) : Safe .white (position 0x40000c0060000000000056067000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x40000c0060000000000056060000000007010000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x40000c0060000000000056060000000070010000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x40000c0060000000000056060700000000010000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x40000c0060000000070056060000000000010000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x40000c0060000000700056060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060000c00000056067000000000010000 .white)⟩]) (by decide) (.cons h8070 (.cons h8060 (.cons h8061 (.cons h5692 (.cons h8076 (.cons h8080 .nil))))))

theorem step8082 (h8081 : Safe .white (position 0x40000c0060000000000056067000000000010000 .black)) : Safe .white (position 0x40000c0060500000000006067000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x40000c0060000000000056067000000000010000 .black)⟩]) (by decide) (.cons h8081 .nil)

theorem step8083  : Safe .white (position 0x40000c0070000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8084  : Safe .white (position 0x4000000060700c00000006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8085  : Safe .white (position 0x4000000070000c00000006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8086 (h8064 : Safe .white (position 0x4000000060000c00000006060700005000010000 .white)) (h8065 : Safe .white (position 0x4000000060000c00000006067000005000010000 .white)) (h8078 : Safe .white (position 0x4000000060000c00700006060000005000010000 .white)) (h8084 : Safe .white (position 0x4000000060700c00000006060000005000010000 .white)) (h8085 : Safe .white (position 0x4000000070000c00000006060000005000010000 .white)) : Safe .white (position 0x4000000060000c00070006060000005000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x4000000060000c00000006060700005000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x4000000060000c00000006067000005000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x4000000060000c00700006060000005000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x4000000060700c00000006060000005000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x4000000070000c00000006060000005000010000 .white)⟩]) (by decide) (.cons h8064 (.cons h8065 (.cons h8078 (.cons h8084 (.cons h8085 .nil)))))

theorem step8087 (h8086 : Safe .white (position 0x4000000060000c00070006060000005000010000 .black)) : Safe .white (position 0x4000000060000c00070056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(1,1),none⟩,some (position 0x4000000060000c00070006060000005000010000 .black)⟩]) (by decide) (.cons h8086 .nil)

theorem step8088 (h8061 : Safe .white (position 0x40000c0060000000000056060700000000010000 .white)) (h8062 : Safe .white (position 0x40000c0060000000000056067000000000010000 .white)) (h8076 : Safe .white (position 0x40000c0060000000700056060000000000010000 .white)) (h8083 : Safe .white (position 0x40000c0070000000000056060000000000010000 .white)) (h8087 : Safe .white (position 0x4000000060000c00070056060000000000010000 .white)) : Safe .white (position 0x40000c0060000000070056060000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x40000c0060000000000056060700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x40000c0060000000000056067000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x40000c0060000000700056060000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x40000c0070000000000056060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060000c00070056060000000000010000 .white)⟩]) (by decide) (.cons h8061 (.cons h8062 (.cons h8076 (.cons h8083 (.cons h8087 .nil)))))

theorem step8089 (h8088 : Safe .white (position 0x40000c0060000000070056060000000000010000 .black)) : Safe .white (position 0x40000c0060500000070006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x40000c0060000000070056060000000000010000 .black)⟩]) (by decide) (.cons h8088 .nil)

theorem step8090 (h8069 : Safe .white (position 0x40000c0060500000000006060000000007010000 .white)) (h8075 : Safe .white (position 0x40000c0060500000000006060000000070010000 .white)) (h8082 : Safe .white (position 0x40000c0060500000000006067000000000010000 .white)) (h8089 : Safe .white (position 0x40000c0060500000070006060000000000010000 .white)) : Safe .white (position 0x40000c0060500000000006060700000000010000 .black) :=
  node_sound (es := [⟨⟨(6,1),(6,0),none⟩,some (position 0x40000c0060500000000006060000000007010000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x40000c0060500000000006060000000070010000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x40000c0060500000000006067000000000010000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x40000c0060500000070006060000000000010000 .white)⟩]) (by decide) (.cons h8069 (.cons h8075 (.cons h8082 (.cons h8089 .nil))))

theorem step8091 (h8090 : Safe .white (position 0x40000c0060500000000006060700000000010000 .black)) : Safe .white (position 0x40000c0060000000000006060705000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(5,3),none⟩,some (position 0x40000c0060500000000006060700000000010000 .black)⟩]) (by decide) (.cons h8090 .nil)

theorem step8092  : Safe .white (position 0x40000c0060000100000006060005000000700000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8093  : Safe .white (position 0x40000c0060000100000006060005000070000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8094  : Safe .white (position 0x40000c0060000100000006060075000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8095  : Safe .white (position 0x40000c0060000100000006067005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8096  : Safe .white (position 0x40000c0060000100700006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8097 (h8092 : Safe .white (position 0x40000c0060000100000006060005000000700000 .white)) (h8093 : Safe .white (position 0x40000c0060000100000006060005000070000000 .white)) (h8094 : Safe .white (position 0x40000c0060000100000006060075000000000000 .white)) (h8095 : Safe .white (position 0x40000c0060000100000006067005000000000000 .white)) (h8096 : Safe .white (position 0x40000c0060000100700006060005000000000000 .white)) : Safe .white (position 0x40000c0060000100000006060705000000000000 .black) :=
  node_sound (es := [⟨⟨(6,1),(5,0),none⟩,some (position 0x40000c0060000100000006060005000000700000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x40000c0060000100000006060005000070000000 .white)⟩, ⟨⟨(6,1),(5,1),none⟩,some (position 0x40000c0060000100000006060075000000000000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x40000c0060000100000006067005000000000000 .white)⟩, ⟨⟨(6,1),(7,2),none⟩,some (position 0x40000c0060000100700006060005000000000000 .white)⟩]) (by decide) (.cons h8092 (.cons h8093 (.cons h8094 (.cons h8095 (.cons h8096 .nil)))))

theorem step8098 (h8097 : Safe .white (position 0x40000c0060000100000006060705000000000000 .black)) : Safe .white (position 0x40000c0060000000000016060705000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060000100000006060705000000000000 .black)⟩]) (by decide) (.cons h8097 .nil)

theorem step8099  : Safe .white (position 0x40000c0060000100000006060705000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8100 (h8093 : Safe .white (position 0x40000c0060000100000006060005000070000000 .white)) (h8099 : Safe .white (position 0x40000c0060000100000006060705000000000000 .white)) (h8096 : Safe .white (position 0x40000c0060000100700006060005000000000000 .white)) : Safe .white (position 0x40000c0060000100000006067005000000000000 .black) :=
  node_sound (es := [⟨⟨(7,1),(7,0),none⟩,some (position 0x40000c0060000100000006060005000070000000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x40000c0060000100000006060705000000000000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x40000c0060000100700006060005000000000000 .white)⟩]) (by decide) (.cons h8093 (.cons h8099 (.cons h8096 .nil)))

theorem step8101 (h8100 : Safe .white (position 0x40000c0060000100000006067005000000000000 .black)) : Safe .white (position 0x40000c0060000000000016067005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060000100000006067005000000000000 .black)⟩]) (by decide) (.cons h8100 .nil)

theorem step8102  : Safe .white (position 0x4000000060000c00000016060005000070000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8103 (h8098 : Safe .white (position 0x40000c0060000000000016060705000000000000 .white)) (h8101 : Safe .white (position 0x40000c0060000000000016067005000000000000 .white)) (h8102 : Safe .white (position 0x4000000060000c00000016060005000070000000 .white)) : Safe .white (position 0x40000c0060000000000016060005000070000000 .black) :=
  node_sound (es := [⟨⟨(7,0),(6,1),none⟩,some (position 0x40000c0060000000000016060705000000000000 .white)⟩, ⟨⟨(7,0),(7,1),none⟩,some (position 0x40000c0060000000000016067005000000000000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060000c00000016060005000070000000 .white)⟩]) (by decide) (.cons h8098 (.cons h8101 (.cons h8102 .nil)))

theorem step8104 (h8103 : Safe .white (position 0x40000c0060000000000016060005000070000000 .black)) : Safe .white (position 0x40000c0060000000000006060005100070000000 .white) :=
  node_sound (es := [⟨⟨(3,1),(3,2),none⟩,some (position 0x40000c0060000000000016060005000070000000 .black)⟩]) (by decide) (.cons h8103 .nil)

theorem step8105  : Safe .white (position 0x40000c0060000100000006060005000000070000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8106 (h8105 : Safe .white (position 0x40000c0060000100000006060005000000070000 .white)) (h8094 : Safe .white (position 0x40000c0060000100000006060075000000000000 .white)) (h8099 : Safe .white (position 0x40000c0060000100000006060705000000000000 .white)) : Safe .white (position 0x40000c0060000100000006060005000000700000 .black) :=
  node_sound (es := [⟨⟨(5,0),(4,0),none⟩,some (position 0x40000c0060000100000006060005000000070000 .white)⟩, ⟨⟨(5,0),(5,1),none⟩,some (position 0x40000c0060000100000006060075000000000000 .white)⟩, ⟨⟨(5,0),(6,1),none⟩,some (position 0x40000c0060000100000006060705000000000000 .white)⟩]) (by decide) (.cons h8105 (.cons h8094 (.cons h8099 .nil)))

theorem step8107 (h8106 : Safe .white (position 0x40000c0060000100000006060005000000700000 .black)) : Safe .white (position 0x40000c0060000000000016060005000000700000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060000100000006060005000000700000 .black)⟩]) (by decide) (.cons h8106 .nil)

theorem step8108 (h8099 : Safe .white (position 0x40000c0060000100000006060705000000000000 .white)) (h8095 : Safe .white (position 0x40000c0060000100000006067005000000000000 .white)) : Safe .white (position 0x40000c0060000100000006060005000070000000 .black) :=
  node_sound (es := [⟨⟨(7,0),(6,1),none⟩,some (position 0x40000c0060000100000006060705000000000000 .white)⟩, ⟨⟨(7,0),(7,1),none⟩,some (position 0x40000c0060000100000006067005000000000000 .white)⟩]) (by decide) (.cons h8099 (.cons h8095 .nil))

theorem step8109 (h8108 : Safe .white (position 0x40000c0060000100000006060005000070000000 .black)) : Safe .white (position 0x40000c0060000000000016060005000070000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060000100000006060005000070000000 .black)⟩]) (by decide) (.cons h8108 .nil)

theorem step8110  : Safe .white (position 0x40000c0060000100000706060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8111 (h8105 : Safe .white (position 0x40000c0060000100000006060005000000070000 .white)) (h8092 : Safe .white (position 0x40000c0060000100000006060005000000700000 .white)) (h8099 : Safe .white (position 0x40000c0060000100000006060705000000000000 .white)) (h8110 : Safe .white (position 0x40000c0060000100000706060005000000000000 .white)) : Safe .white (position 0x40000c0060000100000006060075000000000000 .black) :=
  node_sound (es := [⟨⟨(5,1),(4,0),none⟩,some (position 0x40000c0060000100000006060005000000070000 .white)⟩, ⟨⟨(5,1),(5,0),none⟩,some (position 0x40000c0060000100000006060005000000700000 .white)⟩, ⟨⟨(5,1),(6,1),none⟩,some (position 0x40000c0060000100000006060705000000000000 .white)⟩, ⟨⟨(5,1),(4,2),none⟩,some (position 0x40000c0060000100000706060005000000000000 .white)⟩]) (by decide) (.cons h8105 (.cons h8092 (.cons h8099 (.cons h8110 .nil))))

theorem step8112 (h8111 : Safe .white (position 0x40000c0060000100000006060075000000000000 .black)) : Safe .white (position 0x40000c0060000000000016060075000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060000100000006060075000000000000 .black)⟩]) (by decide) (.cons h8111 .nil)

theorem step8113  : Safe .white (position 0x40000c0070000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8114 (h8099 : Safe .white (position 0x40000c0060000100000006060705000000000000 .white)) (h8095 : Safe .white (position 0x40000c0060000100000006067005000000000000 .white)) (h8113 : Safe .white (position 0x40000c0070000100000006060005000000000000 .white)) : Safe .white (position 0x40000c0060000100700006060005000000000000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x40000c0060000100000006060705000000000000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x40000c0060000100000006067005000000000000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x40000c0070000100000006060005000000000000 .white)⟩]) (by decide) (.cons h8099 (.cons h8095 (.cons h8113 .nil)))

theorem step8115 (h8114 : Safe .white (position 0x40000c0060000100700006060005000000000000 .black)) : Safe .white (position 0x40000c0060000000700016060005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060000100700006060005000000000000 .black)⟩]) (by decide) (.cons h8114 .nil)

theorem step8116  : Safe .white (position 0x4000000060000c00000016060705000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8117 (h8107 : Safe .white (position 0x40000c0060000000000016060005000000700000 .white)) (h8109 : Safe .white (position 0x40000c0060000000000016060005000070000000 .white)) (h8112 : Safe .white (position 0x40000c0060000000000016060075000000000000 .white)) (h8101 : Safe .white (position 0x40000c0060000000000016067005000000000000 .white)) (h8115 : Safe .white (position 0x40000c0060000000700016060005000000000000 .white)) (h8116 : Safe .white (position 0x4000000060000c00000016060705000000000000 .white)) : Safe .white (position 0x40000c0060000000000016060705000000000000 .black) :=
  node_sound (es := [⟨⟨(6,1),(5,0),none⟩,some (position 0x40000c0060000000000016060005000000700000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x40000c0060000000000016060005000070000000 .white)⟩, ⟨⟨(6,1),(5,1),none⟩,some (position 0x40000c0060000000000016060075000000000000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x40000c0060000000000016067005000000000000 .white)⟩, ⟨⟨(6,1),(7,2),none⟩,some (position 0x40000c0060000000700016060005000000000000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060000c00000016060705000000000000 .white)⟩]) (by decide) (.cons h8107 (.cons h8109 (.cons h8112 (.cons h8101 (.cons h8115 (.cons h8116 .nil))))))

theorem step8118 (h8117 : Safe .white (position 0x40000c0060000000000016060705000000000000 .black)) : Safe .white (position 0x40000c0060000000000006060705100000000000 .white) :=
  node_sound (es := [⟨⟨(3,1),(3,2),none⟩,some (position 0x40000c0060000000000016060705000000000000 .black)⟩]) (by decide) (.cons h8117 .nil)

theorem step8119  : Safe .white (position 0x40000c0000000100700006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8120  : Safe .white (position 0x47000c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8121  : Safe .white (position 0x70000c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8122 (h8119 : Safe .white (position 0x40000c0000000100700006060005000000000000 .white)) (h8120 : Safe .white (position 0x47000c0000000100000006060005000000000000 .white)) (h8121 : Safe .white (position 0x70000c0000000100000006060005000000000000 .white)) : Safe .white (position 0x40000c0070000100000006060005000000000000 .black) :=
  node_sound (es := [⟨⟨(7,3),(7,2),none⟩,some (position 0x40000c0000000100700006060005000000000000 .white)⟩, ⟨⟨(7,3),(6,4),none⟩,some (position 0x47000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x70000c0000000100000006060005000000000000 .white)⟩]) (by decide) (.cons h8119 (.cons h8120 (.cons h8121 .nil)))

theorem step8123 (h8122 : Safe .white (position 0x40000c0070000100000006060005000000000000 .black)) : Safe .white (position 0x40000c0070000000000016060005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0070000100000006060005000000000000 .black)⟩]) (by decide) (.cons h8122 .nil)

theorem step8124  : Safe .white (position 0x4000000060000c00700016060005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8125 (h8098 : Safe .white (position 0x40000c0060000000000016060705000000000000 .white)) (h8101 : Safe .white (position 0x40000c0060000000000016067005000000000000 .white)) (h8123 : Safe .white (position 0x40000c0070000000000016060005000000000000 .white)) (h8124 : Safe .white (position 0x4000000060000c00700016060005000000000000 .white)) : Safe .white (position 0x40000c0060000000700016060005000000000000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x40000c0060000000000016060705000000000000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x40000c0060000000000016067005000000000000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x40000c0070000000000016060005000000000000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060000c00700016060005000000000000 .white)⟩]) (by decide) (.cons h8098 (.cons h8101 (.cons h8123 (.cons h8124 .nil))))

theorem step8126 (h8125 : Safe .white (position 0x40000c0060000000700016060005000000000000 .black)) : Safe .white (position 0x40000c0060000000700006060005100000000000 .white) :=
  node_sound (es := [⟨⟨(3,1),(3,2),none⟩,some (position 0x40000c0060000000700016060005000000000000 .black)⟩]) (by decide) (.cons h8125 .nil)

theorem step8127  : Safe .white (position 0x400000000000000000000060000c00000006060005100070000000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8128  : Safe .white (position 0x400000000000000000000060000c00000006060705100000000000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8129  : Safe .white (position 0x400000000000000000000060000c00700006060005100000000000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8130 (h8127 : Safe .white (position 0x400000000000000000000060000c00000006060005100070000000 .white)) (h8128 : Safe .white (position 0x400000000000000000000060000c00000006060705100000000000 .white)) (h8129 : Safe .white (position 0x400000000000000000000060000c00700006060005100000000000 .white)) : Safe .white (position 0x400000000000000000000060000c00000006067005100000000000 .black) :=
  node_sound (es := [⟨⟨(7,1),(7,0),none⟩,some (position 0x400000000000000000000060000c00000006060005100070000000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x400000000000000000000060000c00000006060705100000000000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x400000000000000000000060000c00700006060005100000000000 .white)⟩]) (by decide) (.cons h8127 (.cons h8128 (.cons h8129 .nil)))

theorem step8131 (h8130 : Safe .white (position 0x400000000000000000000060000c00000006067005100000000000 .black)) : Safe .white (position 0x4000000060000c00000006067005100000000000 .white) :=
  node_sound (es := [⟨⟨(7,4),(5,6),none⟩,some (position 0x400000000000000000000060000c00000006067005100000000000 .black)⟩]) (by decide) (.cons h8130 .nil)

theorem step8132 (h8104 : Safe .white (position 0x40000c0060000000000006060005100070000000 .white)) (h8118 : Safe .white (position 0x40000c0060000000000006060705100000000000 .white)) (h8126 : Safe .white (position 0x40000c0060000000700006060005100000000000 .white)) (h8131 : Safe .white (position 0x4000000060000c00000006067005100000000000 .white)) : Safe .white (position 0x40000c0060000000000006067005100000000000 .black) :=
  node_sound (es := [⟨⟨(7,1),(7,0),none⟩,some (position 0x40000c0060000000000006060005100070000000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x40000c0060000000000006060705100000000000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x40000c0060000000700006060005100000000000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060000c00000006067005100000000000 .white)⟩]) (by decide) (.cons h8104 (.cons h8118 (.cons h8126 (.cons h8131 .nil))))

theorem step8133 (h8132 : Safe .white (position 0x40000c0060000000000006067005100000000000 .black)) : Safe .white (position 0x40000c0060000000000006067005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,0),(3,1),none⟩,some (position 0x40000c0060000000000006067005100000000000 .black)⟩]) (by decide) (.cons h8132 .nil)

theorem step8134  : Safe .white (position 0x40000c0000000000070056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8135  : Safe .white (position 0x40000c0000000000700056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8136  : Safe .white (position 0x47000c0000000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8137  : Safe .white (position 0x70000c0000000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8138  : Safe .white (position 0x4000000000000c00070006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8139  : Safe .white (position 0x4000000000000c00700006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8140  : Safe .white (position 0x4700000000000c00000006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8141  : Safe .white (position 0x7000000000000c00000006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8142 (h8138 : Safe .white (position 0x4000000000000c00070006060000005000010000 .white)) (h8139 : Safe .white (position 0x4000000000000c00700006060000005000010000 .white)) (h8140 : Safe .white (position 0x4700000000000c00000006060000005000010000 .white)) (h8141 : Safe .white (position 0x7000000000000c00000006060000005000010000 .white)) : Safe .white (position 0x4000000070000c00000006060000005000010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x4000000000000c00070006060000005000010000 .white)⟩, ⟨⟨(7,3),(7,2),none⟩,some (position 0x4000000000000c00700006060000005000010000 .white)⟩, ⟨⟨(7,3),(6,4),none⟩,some (position 0x4700000000000c00000006060000005000010000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x7000000000000c00000006060000005000010000 .white)⟩]) (by decide) (.cons h8138 (.cons h8139 (.cons h8140 (.cons h8141 .nil))))

theorem step8143 (h8142 : Safe .white (position 0x4000000070000c00000006060000005000010000 .black)) : Safe .white (position 0x4000000070000c00000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(1,1),none⟩,some (position 0x4000000070000c00000006060000005000010000 .black)⟩]) (by decide) (.cons h8142 .nil)

theorem step8144 (h8134 : Safe .white (position 0x40000c0000000000070056060000000000010000 .white)) (h8135 : Safe .white (position 0x40000c0000000000700056060000000000010000 .white)) (h8136 : Safe .white (position 0x47000c0000000000000056060000000000010000 .white)) (h8137 : Safe .white (position 0x70000c0000000000000056060000000000010000 .white)) (h8143 : Safe .white (position 0x4000000070000c00000056060000000000010000 .white)) : Safe .white (position 0x40000c0070000000000056060000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x40000c0000000000070056060000000000010000 .white)⟩, ⟨⟨(7,3),(7,2),none⟩,some (position 0x40000c0000000000700056060000000000010000 .white)⟩, ⟨⟨(7,3),(6,4),none⟩,some (position 0x47000c0000000000000056060000000000010000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x70000c0000000000000056060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000070000c00000056060000000000010000 .white)⟩]) (by decide) (.cons h8134 (.cons h8135 (.cons h8136 (.cons h8137 (.cons h8143 .nil)))))

theorem step8145 (h8144 : Safe .white (position 0x40000c0070000000000056060000000000010000 .black)) : Safe .white (position 0x40000c0070500000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x40000c0070000000000056060000000000010000 .black)⟩]) (by decide) (.cons h8144 .nil)

theorem step8146 (h8082 : Safe .white (position 0x40000c0060500000000006067000000000010000 .white)) (h8089 : Safe .white (position 0x40000c0060500000070006060000000000010000 .white)) (h8145 : Safe .white (position 0x40000c0070500000000006060000000000010000 .white)) : Safe .white (position 0x40000c0060500000700006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(7,1),none⟩,some (position 0x40000c0060500000000006067000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0x40000c0060500000070006060000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x40000c0070500000000006060000000000010000 .white)⟩]) (by decide) (.cons h8082 (.cons h8089 (.cons h8145 .nil)))

theorem step8147 (h8146 : Safe .white (position 0x40000c0060500000700006060000000000010000 .black)) : Safe .white (position 0x40000c0060000000700006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(5,3),none⟩,some (position 0x40000c0060500000700006060000000000010000 .black)⟩]) (by decide) (.cons h8146 .nil)

theorem step8148  : Safe .white (position 0x40000c0000000100000006060005000000700000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8149  : Safe .white (position 0x40000c0000000100000006060005000070000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8150  : Safe .white (position 0x40000c0000000100000006060075000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8151  : Safe .white (position 0x40000c0000000100000006067005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8152 (h8148 : Safe .white (position 0x40000c0000000100000006060005000000700000 .white)) (h8149 : Safe .white (position 0x40000c0000000100000006060005000070000000 .white)) (h8150 : Safe .white (position 0x40000c0000000100000006060075000000000000 .white)) (h8151 : Safe .white (position 0x40000c0000000100000006067005000000000000 .white)) (h8119 : Safe .white (position 0x40000c0000000100700006060005000000000000 .white)) : Safe .white (position 0x40000c0000000100000006060705000000000000 .black) :=
  node_sound (es := [⟨⟨(6,1),(5,0),none⟩,some (position 0x40000c0000000100000006060005000000700000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x40000c0000000100000006060005000070000000 .white)⟩, ⟨⟨(6,1),(5,1),none⟩,some (position 0x40000c0000000100000006060075000000000000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x40000c0000000100000006067005000000000000 .white)⟩, ⟨⟨(6,1),(7,2),none⟩,some (position 0x40000c0000000100700006060005000000000000 .white)⟩]) (by decide) (.cons h8148 (.cons h8149 (.cons h8150 (.cons h8151 (.cons h8119 .nil)))))

theorem step8153 (h8152 : Safe .white (position 0x40000c0000000100000006060705000000000000 .black)) : Safe .white (position 0x40000c0000000000000016060705000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0000000100000006060705000000000000 .black)⟩]) (by decide) (.cons h8152 .nil)

theorem step8154  : Safe .white (position 0x40000c0000000100000006060705000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8155 (h8149 : Safe .white (position 0x40000c0000000100000006060005000070000000 .white)) (h8154 : Safe .white (position 0x40000c0000000100000006060705000000000000 .white)) (h8119 : Safe .white (position 0x40000c0000000100700006060005000000000000 .white)) : Safe .white (position 0x40000c0000000100000006067005000000000000 .black) :=
  node_sound (es := [⟨⟨(7,1),(7,0),none⟩,some (position 0x40000c0000000100000006060005000070000000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x40000c0000000100000006060705000000000000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x40000c0000000100700006060005000000000000 .white)⟩]) (by decide) (.cons h8149 (.cons h8154 (.cons h8119 .nil)))

theorem step8156 (h8155 : Safe .white (position 0x40000c0000000100000006067005000000000000 .black)) : Safe .white (position 0x40000c0000000000000016067005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0000000100000006067005000000000000 .black)⟩]) (by decide) (.cons h8155 .nil)

theorem step8157  : Safe .white (position 0x4000000000000c00700016060005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8158 (h8153 : Safe .white (position 0x40000c0000000000000016060705000000000000 .white)) (h8156 : Safe .white (position 0x40000c0000000000000016067005000000000000 .white)) (h8123 : Safe .white (position 0x40000c0070000000000016060005000000000000 .white)) (h8157 : Safe .white (position 0x4000000000000c00700016060005000000000000 .white)) : Safe .white (position 0x40000c0000000000700016060005000000000000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x40000c0000000000000016060705000000000000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x40000c0000000000000016067005000000000000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x40000c0070000000000016060005000000000000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000000000c00700016060005000000000000 .white)⟩]) (by decide) (.cons h8153 (.cons h8156 (.cons h8123 (.cons h8157 .nil))))

theorem step8159 (h8158 : Safe .white (position 0x40000c0000000000700016060005000000000000 .black)) : Safe .white (position 0x40000c0000000000700006060005100000000000 .white) :=
  node_sound (es := [⟨⟨(3,1),(3,2),none⟩,some (position 0x40000c0000000000700016060005000000000000 .black)⟩]) (by decide) (.cons h8158 .nil)

end ChessEarlierStrategy
