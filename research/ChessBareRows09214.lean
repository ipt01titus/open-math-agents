import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step9214 (h9133 : Safe .white (position 0x10c60000006070006000000000005000000 .white)) (h9155 : Safe .white (position 0x10c60700006000006000000000005000000 .white)) (h6279 : Safe .white (position 0x10c70000006000006000000000005000000 .white)) (h9151 : Safe .white (position 0x70010c60000006000006000000000005000000 .white)) (h9213 : Safe .white (position 0x7000010c60000006000006000000000005000000 .white)) : Safe .white (position 0x10c67000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x10c60000006070006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x10c60700006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x10c70000006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x70010c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x7000010c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9133 (.cons h9155 (.cons h6279 (.cons h9151 (.cons h9213 .nil)))))

theorem step9215 (h9214 : Safe .white (position 0x10c67000006000006000000000005000000 .black)) : Safe .white (position 0xc0c67000106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x10c67000006000006000000000005000000 .black)⟩]) (by decide) (.cons h9214 .nil)

theorem step9216  : Safe .white (position 0x7000000000000000001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9217  : Safe .white (position 0x70000000000000000001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9218  : Safe .white (position 0x700000000000000000001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9219 (h9135 : Safe .white (position 0x701c60000006000006000000000005000000 .white)) (h9136 : Safe .white (position 0x7001c60000006000006000000000005000000 .white)) (h9137 : Safe .white (position 0x70001c60000006000006000000000005000000 .white)) (h9144 : Safe .white (position 0x70000000001c60000006000006000000000005000000 .white)) (h9146 : Safe .white (position 0x7000000000001c60000006000006000000000005000000 .white)) (h9216 : Safe .white (position 0x7000000000000000001c60000006000006000000000005000000 .white)) (h9217 : Safe .white (position 0x70000000000000000001c60000006000006000000000005000000 .white)) (h9218 : Safe .white (position 0x700000000000000000001c60000006000006000000000005000000 .white)) : Safe .white (position 0x700000000001c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0x701c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(4,4),none⟩,some (position 0x7001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x70001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x70000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x7000000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x7000000000000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x70000000000000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x700000000000000000001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9135 (.cons h9136 (.cons h9137 (.cons h9144 (.cons h9146 (.cons h9216 (.cons h9217 (.cons h9218 .nil))))))))

theorem step9220 (h9219 : Safe .white (position 0x700000000001c60000006000006000000000005000000 .black)) : Safe .white (position 0x700000000010c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x700000000001c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h9219 .nil)

theorem step9221  : Safe .white (position 0x7000000000000000000001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9222 (h9136 : Safe .white (position 0x7001c60000006000006000000000005000000 .white)) (h9137 : Safe .white (position 0x70001c60000006000006000000000005000000 .white)) (h9145 : Safe .white (position 0x700000000001c60000006000006000000000005000000 .white)) (h9149 : Safe .white (position 0x70000000000001c60000006000006000000000005000000 .white)) (h9217 : Safe .white (position 0x70000000000000000001c60000006000006000000000005000000 .white)) (h9218 : Safe .white (position 0x700000000000000000001c60000006000006000000000005000000 .white)) (h9221 : Safe .white (position 0x7000000000000000000001c60000006000006000000000005000000 .white)) : Safe .white (position 0x7000000000001c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,5),(4,4),none⟩,some (position 0x7001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(5,4),none⟩,some (position 0x70001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x700000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(6,5),none⟩,some (position 0x70000000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x70000000000000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x700000000000000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x7000000000000000000001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9136 (.cons h9137 (.cons h9145 (.cons h9149 (.cons h9217 (.cons h9218 (.cons h9221 .nil)))))))

theorem step9223 (h9222 : Safe .white (position 0x7000000000001c60000006000006000000000005000000 .black)) : Safe .white (position 0x7000000000010c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x7000000000001c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h9222 .nil)

theorem step9224 (h9139 : Safe .white (position 0x10c60070006000006000000000005000000 .white)) (h9155 : Safe .white (position 0x10c60700006000006000000000005000000 .white)) (h9151 : Safe .white (position 0x70010c60000006000006000000000005000000 .white)) (h9220 : Safe .white (position 0x700000000010c60000006000006000000000005000000 .white)) (h9223 : Safe .white (position 0x7000000000010c60000006000006000000000005000000 .white)) : Safe .white (position 0x7010c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x10c60070006000006000000000005000000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x10c60700006000006000000000005000000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x70010c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x700000000010c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x7000000000010c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9139 (.cons h9155 (.cons h9151 (.cons h9220 (.cons h9223 .nil)))))

theorem step9225 (h9224 : Safe .white (position 0x7010c60000006000006000000000005000000 .black)) : Safe .white (position 0x70c0c60000106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x7010c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h9224 .nil)

theorem step9226  : Safe .white (position 0x70000000000000000000001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9227 (h9137 : Safe .white (position 0x70001c60000006000006000000000005000000 .white)) (h9141 : Safe .white (position 0x7000001c60000006000006000000000005000000 .white)) (h9146 : Safe .white (position 0x7000000000001c60000006000006000000000005000000 .white)) (h9211 : Safe .white (position 0x700000000000001c60000006000006000000000005000000 .white)) (h9218 : Safe .white (position 0x700000000000000000001c60000006000006000000000005000000 .white)) (h9221 : Safe .white (position 0x7000000000000000000001c60000006000006000000000005000000 .white)) (h9226 : Safe .white (position 0x70000000000000000000001c60000006000006000000000005000000 .white)) : Safe .white (position 0x70000000000001c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x70001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x7000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x7000000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x700000000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x700000000000000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x7000000000000000000001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x70000000000000000000001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9137 (.cons h9141 (.cons h9146 (.cons h9211 (.cons h9218 (.cons h9221 (.cons h9226 .nil)))))))

theorem step9228 (h9227 : Safe .white (position 0x70000000000001c60000006000006000000000005000000 .black)) : Safe .white (position 0x70000000000010c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x70000000000001c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h9227 .nil)

theorem step9229 (h9139 : Safe .white (position 0x10c60070006000006000000000005000000 .white)) (h9155 : Safe .white (position 0x10c60700006000006000000000005000000 .white)) (h9143 : Safe .white (position 0x10c67000006000006000000000005000000 .white)) (h9148 : Safe .white (position 0x7010c60000006000006000000000005000000 .white)) (h9220 : Safe .white (position 0x700000000010c60000006000006000000000005000000 .white)) (h9223 : Safe .white (position 0x7000000000010c60000006000006000000000005000000 .white)) (h9228 : Safe .white (position 0x70000000000010c60000006000006000000000005000000 .white)) : Safe .white (position 0x70010c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x10c60070006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x10c60700006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x10c67000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x7010c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700000000010c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000000000010c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x70000000000010c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h9139 (.cons h9155 (.cons h9143 (.cons h9148 (.cons h9220 (.cons h9223 (.cons h9228 .nil)))))))

theorem step9230 (h9229 : Safe .white (position 0x70010c60000006000006000000000005000000 .black)) : Safe .white (position 0x700c0c60000106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x70010c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h9229 .nil)

theorem step9231 (h9201 : Safe .white (position 0xc0c60000106000706000000000005000000 .white)) (h9208 : Safe .white (position 0xc0c60000106070006000000000005000000 .white)) (h9210 : Safe .white (position 0xc0c60070106000006000000000005000000 .white)) (h9215 : Safe .white (position 0xc0c67000106000006000000000005000000 .white)) (h9225 : Safe .white (position 0x70c0c60000106000006000000000005000000 .white)) (h9230 : Safe .white (position 0x700c0c60000106000006000000000005000000 .white)) : Safe .white (position 0xc0c60700106000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc0c60000106000706000000000005000000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc0c60000106070006000000000005000000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc0c60070106000006000000000005000000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0xc0c67000106000006000000000005000000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x70c0c60000106000006000000000005000000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x700c0c60000106000006000000000005000000 .white)⟩]) (by decide) (.cons h9201 (.cons h9208 (.cons h9210 (.cons h9215 (.cons h9225 (.cons h9230 .nil))))))

theorem step9232 (h9231 : Safe .white (position 0xc0c60700106000006000000000005000000 .black)) : Safe .white (position 0xc0c60700006000016000000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0xc0c60700106000006000000000005000000 .black)⟩]) (by decide) (.cons h9231 .nil)

theorem step9233  : Safe .white (position 0x1c00600006000006000000000005070000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9234  : Safe .white (position 0x1c00600006000006000000000005700000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9235  : Safe .white (position 0x1c00600006000006000000000007000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9236  : Safe .white (position 0x1c00600006000706000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9237 (h9233 : Safe .white (position 0x1c00600006000006000000000005070000 .white)) (h9234 : Safe .white (position 0x1c00600006000006000000000005700000 .white)) (h9235 : Safe .white (position 0x1c00600006000006000000000007000000 .white)) (h9172 : Safe .white (position 0x1c00600006000006000700000005000000 .white)) (h9236 : Safe .white (position 0x1c00600006000706000000000005000000 .white)) (h9156 : Safe .white (position 0x1c00600006070006000000000005000000 .white)) : Safe .white (position 0x1c00600006000006000070000005000000 .black) :=
  node_sound (es := [⟨⟨(5,1),(4,0),none⟩,some (position 0x1c00600006000006000000000005070000 .white)⟩, ⟨⟨(5,1),(5,0),none⟩,some (position 0x1c00600006000006000000000005700000 .white)⟩, ⟨⟨(5,1),(6,0),none⟩,some (position 0x1c00600006000006000000000007000000 .white)⟩, ⟨⟨(5,1),(6,1),none⟩,some (position 0x1c00600006000006000700000005000000 .white)⟩, ⟨⟨(5,1),(4,2),none⟩,some (position 0x1c00600006000706000000000005000000 .white)⟩, ⟨⟨(5,1),(6,2),none⟩,some (position 0x1c00600006070006000000000005000000 .white)⟩]) (by decide) (.cons h9233 (.cons h9234 (.cons h9235 (.cons h9172 (.cons h9236 (.cons h9156 .nil))))))

theorem step9238 (h9237 : Safe .white (position 0x1c00600006000006000070000005000000 .black)) : Safe .white (position 0x10c00600006000006000070000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c00600006000006000070000005000000 .black)⟩]) (by decide) (.cons h9237 .nil)

theorem step9239  : Safe .white (position 0x1c00600006000006000000000075000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9240 (h9234 : Safe .white (position 0x1c00600006000006000000000005700000 .white)) (h9235 : Safe .white (position 0x1c00600006000006000000000007000000 .white)) (h9239 : Safe .white (position 0x1c00600006000006000000000075000000 .white)) (h9171 : Safe .white (position 0x1c00600006000006000070000005000000 .white)) (h9173 : Safe .white (position 0x1c00600006000006007000000005000000 .white)) (h9156 : Safe .white (position 0x1c00600006070006000000000005000000 .white)) : Safe .white (position 0x1c00600006000006000700000005000000 .black) :=
  node_sound (es := [⟨⟨(6,1),(5,0),none⟩,some (position 0x1c00600006000006000000000005700000 .white)⟩, ⟨⟨(6,1),(6,0),none⟩,some (position 0x1c00600006000006000000000007000000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x1c00600006000006000000000075000000 .white)⟩, ⟨⟨(6,1),(5,1),none⟩,some (position 0x1c00600006000006000070000005000000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x1c00600006000006007000000005000000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x1c00600006070006000000000005000000 .white)⟩]) (by decide) (.cons h9234 (.cons h9235 (.cons h9239 (.cons h9171 (.cons h9173 (.cons h9156 .nil))))))

theorem step9241 (h9240 : Safe .white (position 0x1c00600006000006000700000005000000 .black)) : Safe .white (position 0x10c00600006000006000700000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c00600006000006000700000005000000 .black)⟩]) (by decide) (.cons h9240 .nil)

theorem step9242 (h9235 : Safe .white (position 0x1c00600006000006000000000007000000 .white)) (h9239 : Safe .white (position 0x1c00600006000006000000000075000000 .white)) (h9172 : Safe .white (position 0x1c00600006000006000700000005000000 .white)) (h9156 : Safe .white (position 0x1c00600006070006000000000005000000 .white)) : Safe .white (position 0x1c00600006000006007000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x1c00600006000006000000000007000000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x1c00600006000006000000000075000000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x1c00600006000006000700000005000000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x1c00600006070006000000000005000000 .white)⟩]) (by decide) (.cons h9235 (.cons h9239 (.cons h9172 (.cons h9156 .nil))))

theorem step9243 (h9242 : Safe .white (position 0x1c00600006000006007000000005000000 .black)) : Safe .white (position 0x10c00600006000006007000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c00600006000006007000000005000000 .black)⟩]) (by decide) (.cons h9242 .nil)

theorem step9244 (h9238 : Safe .white (position 0x10c00600006000006000070000005000000 .white)) (h9241 : Safe .white (position 0x10c00600006000006000700000005000000 .white)) (h9243 : Safe .white (position 0x10c00600006000006007000000005000000 .white)) (h6275 : Safe .white (position 0x10c00700006000006000000000005000000 .white)) (h9178 : Safe .white (position 0x10c07600006000006000000000005000000 .white)) (h9160 : Safe .white (position 0x10c70600006000006000000000005000000 .white)) : Safe .white (position 0x10c00600006070006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,2),(5,1),none⟩,some (position 0x10c00600006000006000070000005000000 .white)⟩, ⟨⟨(6,2),(6,1),none⟩,some (position 0x10c00600006000006000700000005000000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x10c00600006000006007000000005000000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x10c00700006000006000000000005000000 .white)⟩, ⟨⟨(6,2),(6,3),none⟩,some (position 0x10c07600006000006000000000005000000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x10c70600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9238 (.cons h9241 (.cons h9243 (.cons h6275 (.cons h9178 (.cons h9160 .nil))))))

theorem step9245 (h9244 : Safe .white (position 0x10c00600006070006000000000005000000 .black)) : Safe .white (position 0xc0c00600106070006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x10c00600006070006000000000005000000 .black)⟩]) (by decide) (.cons h9244 .nil)

theorem step9246  : Safe .white (position 0x1c00670006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9247  : Safe .white (position 0x700000000001c00600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9248  : Safe .white (position 0x7000000000001c00600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9249 (h9246 : Safe .white (position 0x1c00670006000006000000000005000000 .white)) (h6203 : Safe .white (position 0x1c00700006000006000000000005000000 .white)) (h9157 : Safe .white (position 0x1c07600006000006000000000005000000 .white)) (h9247 : Safe .white (position 0x700000000001c00600006000006000000000005000000 .white)) (h9248 : Safe .white (position 0x7000000000001c00600006000006000000000005000000 .white)) (h9179 : Safe .white (position 0x70000000000001c00600006000006000000000005000000 .white)) : Safe .white (position 0x70001c00600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x1c00670006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x1c00700006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x1c07600006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700000000001c00600006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000000000001c00600006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x70000000000001c00600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9246 (.cons h6203 (.cons h9157 (.cons h9247 (.cons h9248 (.cons h9179 .nil))))))

theorem step9250 (h9249 : Safe .white (position 0x70001c00600006000006000000000005000000 .black)) : Safe .white (position 0x70010c00600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x70001c00600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9249 .nil)

theorem step9251 (h9175 : Safe .white (position 0x10c00600006070006000000000005000000 .white)) (h6275 : Safe .white (position 0x10c00700006000006000000000005000000 .white)) (h9160 : Safe .white (position 0x10c70600006000006000000000005000000 .white)) (h9250 : Safe .white (position 0x70010c00600006000006000000000005000000 .white)) (h9182 : Safe .white (position 0x7000010c00600006000006000000000005000000 .white)) : Safe .white (position 0x10c07600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x10c00600006070006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x10c00700006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x10c70600006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x70010c00600006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x7000010c00600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9175 (.cons h6275 (.cons h9160 (.cons h9250 (.cons h9182 .nil)))))

theorem step9252 (h9251 : Safe .white (position 0x10c07600006000006000000000005000000 .black)) : Safe .white (position 0xc0c07600106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x10c07600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9251 .nil)

theorem step9253  : Safe .white (position 0x700000000000000000001c00600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9254  : Safe .white (position 0x7000000000000000000001c00600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9255  : Safe .white (position 0x70000000000000000000001c00600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9256 (h9176 : Safe .white (position 0x70001c00600006000006000000000005000000 .white)) (h9158 : Safe .white (position 0x7000001c00600006000006000000000005000000 .white)) (h9248 : Safe .white (position 0x7000000000001c00600006000006000000000005000000 .white)) (h9180 : Safe .white (position 0x700000000000001c00600006000006000000000005000000 .white)) (h9253 : Safe .white (position 0x700000000000000000001c00600006000006000000000005000000 .white)) (h9254 : Safe .white (position 0x7000000000000000000001c00600006000006000000000005000000 .white)) (h9255 : Safe .white (position 0x70000000000000000000001c00600006000006000000000005000000 .white)) : Safe .white (position 0x70000000000001c00600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x70001c00600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x7000001c00600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x7000000000001c00600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x700000000000001c00600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x700000000000000000001c00600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x7000000000000000000001c00600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x70000000000000000000001c00600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9176 (.cons h9158 (.cons h9248 (.cons h9180 (.cons h9253 (.cons h9254 (.cons h9255 .nil)))))))

theorem step9257 (h9256 : Safe .white (position 0x70000000000001c00600006000006000000000005000000 .black)) : Safe .white (position 0x70000000000010c00600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x70000000000001c00600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9256 .nil)

theorem step9258 (h9158 : Safe .white (position 0x7000001c00600006000006000000000005000000 .white)) (h9179 : Safe .white (position 0x70000000000001c00600006000006000000000005000000 .white)) (h9254 : Safe .white (position 0x7000000000000000000001c00600006000006000000000005000000 .white)) (h9255 : Safe .white (position 0x70000000000000000000001c00600006000006000000000005000000 .white)) : Safe .white (position 0x700000000000001c00600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,5),(7,4),none⟩,some (position 0x7000001c00600006000006000000000005000000 .white)⟩, ⟨⟨(7,5),(6,5),none⟩,some (position 0x70000000000001c00600006000006000000000005000000 .white)⟩, ⟨⟨(7,5),(6,6),none⟩,some (position 0x7000000000000000000001c00600006000006000000000005000000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x70000000000000000000001c00600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9158 (.cons h9179 (.cons h9254 (.cons h9255 .nil))))

theorem step9259 (h9258 : Safe .white (position 0x700000000000001c00600006000006000000000005000000 .black)) : Safe .white (position 0x700000000000010c00600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x700000000000001c00600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9258 .nil)

theorem step9260 (h9178 : Safe .white (position 0x10c07600006000006000000000005000000 .white)) (h9160 : Safe .white (position 0x10c70600006000006000000000005000000 .white)) (h9257 : Safe .white (position 0x70000000000010c00600006000006000000000005000000 .white)) (h9259 : Safe .white (position 0x700000000000010c00600006000006000000000005000000 .white)) : Safe .white (position 0x7000010c00600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0x10c07600006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0x10c70600006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x70000000000010c00600006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x700000000000010c00600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9178 (.cons h9160 (.cons h9257 (.cons h9259 .nil))))

theorem step9261 (h9260 : Safe .white (position 0x7000010c00600006000006000000000005000000 .black)) : Safe .white (position 0x70000c0c00600106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x7000010c00600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9260 .nil)

theorem step9262 (h9245 : Safe .white (position 0xc0c00600106070006000000000005000000 .white)) (h9252 : Safe .white (position 0xc0c07600106000006000000000005000000 .white)) (h9261 : Safe .white (position 0x70000c0c00600106000006000000000005000000 .white)) : Safe .white (position 0xc0c70600106000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0xc0c00600106070006000000000005000000 .white)⟩, ⟨⟨(7,3),(6,3),none⟩,some (position 0xc0c07600106000006000000000005000000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x70000c0c00600106000006000000000005000000 .white)⟩]) (by decide) (.cons h9245 (.cons h9252 (.cons h9261 .nil)))

theorem step9263 (h9262 : Safe .white (position 0xc0c70600106000006000000000005000000 .black)) : Safe .white (position 0xc0c70600006000016000000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0xc0c70600106000006000000000005000000 .black)⟩]) (by decide) (.cons h9262 .nil)

theorem step9264  : Safe .white (position 0x1c60600006000006000000070005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9265  : Safe .white (position 0x1c60600006000007000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9266 (h9264 : Safe .white (position 0x1c60600006000006000000070005000000 .white)) (h9080 : Safe .white (position 0x1c60600006000006000000700005000000 .white)) (h9265 : Safe .white (position 0x1c60600006000007000000000005000000 .white)) (h9114 : Safe .white (position 0x1c60600006000706000000000005000000 .white)) (h9102 : Safe .white (position 0x1c60670006000006000000000005000000 .white)) : Safe .white (position 0x1c60600006000076000000000005000000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x1c60600006000006000000070005000000 .white)⟩, ⟨⟨(3,2),(3,1),none⟩,some (position 0x1c60600006000006000000700005000000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x1c60600006000007000000000005000000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x1c60600006000706000000000005000000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x1c60670006000006000000000005000000 .white)⟩]) (by decide) (.cons h9264 (.cons h9080 (.cons h9265 (.cons h9114 (.cons h9102 .nil)))))

theorem step9267 (h9266 : Safe .white (position 0x1c60600006000076000000000005000000 .black)) : Safe .white (position 0x10c60600006000076000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c60600006000076000000000005000000 .black)⟩]) (by decide) (.cons h9266 .nil)

theorem step9268 (h9267 : Safe .white (position 0x10c60600006000076000000000005000000 .white)) (h9105 : Safe .white (position 0x10c60600006000706000000000005000000 .white)) (h9155 : Safe .white (position 0x10c60700006000006000000000005000000 .white)) (h9165 : Safe .white (position 0x70010c60600006000006000000000005000000 .white)) : Safe .white (position 0x10c60670006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x10c60600006000076000000000005000000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x10c60600006000706000000000005000000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x10c60700006000006000000000005000000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x70010c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9267 (.cons h9105 (.cons h9155 (.cons h9165 .nil))))

theorem step9269 (h9268 : Safe .white (position 0x10c60670006000006000000000005000000 .black)) : Safe .white (position 0xc0c60670106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x10c60670006000006000000000005000000 .black)⟩]) (by decide) (.cons h9268 .nil)

theorem step9270  : Safe .white (position 0x70001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9271  : Safe .white (position 0x70000000000000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9272  : Safe .white (position 0x700000000000000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9273  : Safe .white (position 0x7000000000000000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9274 (h9270 : Safe .white (position 0x70001c60600006000006000000000005000000 .white)) (h9161 : Safe .white (position 0x700000000001c60600006000006000000000005000000 .white)) (h9163 : Safe .white (position 0x70000000000001c60600006000006000000000005000000 .white)) (h9271 : Safe .white (position 0x70000000000000000001c60600006000006000000000005000000 .white)) (h9272 : Safe .white (position 0x700000000000000000001c60600006000006000000000005000000 .white)) (h9273 : Safe .white (position 0x7000000000000000000001c60600006000006000000000005000000 .white)) : Safe .white (position 0x7000000000001c60600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,5),(5,4),none⟩,some (position 0x70001c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x700000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(6,5),none⟩,some (position 0x70000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x70000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x700000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x7000000000000000000001c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9270 (.cons h9161 (.cons h9163 (.cons h9271 (.cons h9272 (.cons h9273 .nil))))))

theorem step9275 (h9274 : Safe .white (position 0x7000000000001c60600006000006000000000005000000 .black)) : Safe .white (position 0x7000000000010c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x7000000000001c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9274 .nil)

theorem step9276  : Safe .white (position 0x70000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9277  : Safe .white (position 0x700000000000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9278  : Safe .white (position 0x70000000000000000000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9279  : Safe .white (position 0x700000000000000000000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9280  : Safe .white (position 0x7000000000000000000000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9281 (h9276 : Safe .white (position 0x70000000001c60600006000006000000000005000000 .white)) (h9161 : Safe .white (position 0x700000000001c60600006000006000000000005000000 .white)) (h9277 : Safe .white (position 0x700000000000000001c60600006000006000000000005000000 .white)) (h9271 : Safe .white (position 0x70000000000000000001c60600006000006000000000005000000 .white)) (h9278 : Safe .white (position 0x70000000000000000000000001c60600006000006000000000005000000 .white)) (h9279 : Safe .white (position 0x700000000000000000000000001c60600006000006000000000005000000 .white)) (h9280 : Safe .white (position 0x7000000000000000000000000001c60600006000006000000000005000000 .white)) : Safe .white (position 0x7000000000000000001c60600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(3,6),(3,5),none⟩,some (position 0x70000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x700000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x700000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(3,6),(4,6),none⟩,some (position 0x70000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(3,6),(2,7),none⟩,some (position 0x70000000000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x700000000000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(3,6),(4,7),none⟩,some (position 0x7000000000000000000000000001c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9276 (.cons h9161 (.cons h9277 (.cons h9271 (.cons h9278 (.cons h9279 (.cons h9280 .nil)))))))

theorem step9282 (h9281 : Safe .white (position 0x7000000000000000001c60600006000006000000000005000000 .black)) : Safe .white (position 0x7000000000000000010c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x7000000000000000001c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9281 .nil)

theorem step9283  : Safe .white (position 0x7000000000000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9284  : Safe .white (position 0x70000000000000000000000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9285 (h9276 : Safe .white (position 0x70000000001c60600006000006000000000005000000 .white)) (h9161 : Safe .white (position 0x700000000001c60600006000006000000000005000000 .white)) (h9162 : Safe .white (position 0x7000000000001c60600006000006000000000005000000 .white)) (h9283 : Safe .white (position 0x7000000000000000001c60600006000006000000000005000000 .white)) (h9272 : Safe .white (position 0x700000000000000000001c60600006000006000000000005000000 .white)) (h9279 : Safe .white (position 0x700000000000000000000000001c60600006000006000000000005000000 .white)) (h9280 : Safe .white (position 0x7000000000000000000000000001c60600006000006000000000005000000 .white)) (h9284 : Safe .white (position 0x70000000000000000000000000001c60600006000006000000000005000000 .white)) : Safe .white (position 0x70000000000000000001c60600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,6),(3,5),none⟩,some (position 0x70000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,6),(4,5),none⟩,some (position 0x700000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,6),(5,5),none⟩,some (position 0x7000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,6),(3,6),none⟩,some (position 0x7000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,6),(5,6),none⟩,some (position 0x700000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,6),(3,7),none⟩,some (position 0x700000000000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,6),(4,7),none⟩,some (position 0x7000000000000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,6),(5,7),none⟩,some (position 0x70000000000000000000000000001c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9276 (.cons h9161 (.cons h9162 (.cons h9283 (.cons h9272 (.cons h9279 (.cons h9280 (.cons h9284 .nil))))))))

theorem step9286 (h9285 : Safe .white (position 0x70000000000000000001c60600006000006000000000005000000 .black)) : Safe .white (position 0x70000000000000000010c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x70000000000000000001c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9285 .nil)

theorem step9287  : Safe .white (position 0x700000000000000000000000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9288 (h9161 : Safe .white (position 0x700000000001c60600006000006000000000005000000 .white)) (h9162 : Safe .white (position 0x7000000000001c60600006000006000000000005000000 .white)) (h9163 : Safe .white (position 0x70000000000001c60600006000006000000000005000000 .white)) (h9271 : Safe .white (position 0x70000000000000000001c60600006000006000000000005000000 .white)) (h9273 : Safe .white (position 0x7000000000000000000001c60600006000006000000000005000000 .white)) (h9280 : Safe .white (position 0x7000000000000000000000000001c60600006000006000000000005000000 .white)) (h9284 : Safe .white (position 0x70000000000000000000000000001c60600006000006000000000005000000 .white)) (h9287 : Safe .white (position 0x700000000000000000000000000001c60600006000006000000000005000000 .white)) : Safe .white (position 0x700000000000000000001c60600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,6),(4,5),none⟩,some (position 0x700000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,6),(5,5),none⟩,some (position 0x7000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,6),(6,5),none⟩,some (position 0x70000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,6),(4,6),none⟩,some (position 0x70000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,6),(6,6),none⟩,some (position 0x7000000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,6),(4,7),none⟩,some (position 0x7000000000000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,6),(5,7),none⟩,some (position 0x70000000000000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,6),(6,7),none⟩,some (position 0x700000000000000000000000000001c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9161 (.cons h9162 (.cons h9163 (.cons h9271 (.cons h9273 (.cons h9280 (.cons h9284 (.cons h9287 .nil))))))))

theorem step9289 (h9288 : Safe .white (position 0x700000000000000000001c60600006000006000000000005000000 .black)) : Safe .white (position 0x700000000000000000010c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x700000000000000000001c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9288 .nil)

theorem step9290 (h9165 : Safe .white (position 0x70010c60600006000006000000000005000000 .white)) (h9275 : Safe .white (position 0x7000000000010c60600006000006000000000005000000 .white)) (h9282 : Safe .white (position 0x7000000000000000010c60600006000006000000000005000000 .white)) (h9286 : Safe .white (position 0x70000000000000000010c60600006000006000000000005000000 .white)) (h9289 : Safe .white (position 0x700000000000000000010c60600006000006000000000005000000 .white)) : Safe .white (position 0x700000000010c60600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,5),(5,4),none⟩,some (position 0x70010c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x7000000000010c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x7000000000000000010c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x70000000000000000010c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x700000000000000000010c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9165 (.cons h9275 (.cons h9282 (.cons h9286 (.cons h9289 .nil)))))

theorem step9291 (h9290 : Safe .white (position 0x700000000010c60600006000006000000000005000000 .black)) : Safe .white (position 0x7000000000c0c60600106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x700000000010c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9290 .nil)

theorem step9292  : Safe .white (position 0x701c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9293 (h9292 : Safe .white (position 0x701c60600006000006000000000005000000 .white)) (h9270 : Safe .white (position 0x70001c60600006000006000000000005000000 .white)) (h9276 : Safe .white (position 0x70000000001c60600006000006000000000005000000 .white)) (h9162 : Safe .white (position 0x7000000000001c60600006000006000000000005000000 .white)) (h9283 : Safe .white (position 0x7000000000000000001c60600006000006000000000005000000 .white)) (h9271 : Safe .white (position 0x70000000000000000001c60600006000006000000000005000000 .white)) (h9272 : Safe .white (position 0x700000000000000000001c60600006000006000000000005000000 .white)) : Safe .white (position 0x700000000001c60600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0x701c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x70001c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x70000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x7000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x7000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x70000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x700000000000000000001c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9292 (.cons h9270 (.cons h9276 (.cons h9162 (.cons h9283 (.cons h9271 (.cons h9272 .nil)))))))

theorem step9294 (h9293 : Safe .white (position 0x700000000001c60600006000006000000000005000000 .black)) : Safe .white (position 0x700000000010c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x700000000001c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9293 .nil)

theorem step9295  : Safe .white (position 0x7000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9296  : Safe .white (position 0x70000000000000000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9297 (h9270 : Safe .white (position 0x70001c60600006000006000000000005000000 .white)) (h9295 : Safe .white (position 0x7000001c60600006000006000000000005000000 .white)) (h9162 : Safe .white (position 0x7000000000001c60600006000006000000000005000000 .white)) (h9166 : Safe .white (position 0x700000000000001c60600006000006000000000005000000 .white)) (h9272 : Safe .white (position 0x700000000000000000001c60600006000006000000000005000000 .white)) (h9273 : Safe .white (position 0x7000000000000000000001c60600006000006000000000005000000 .white)) (h9296 : Safe .white (position 0x70000000000000000000001c60600006000006000000000005000000 .white)) : Safe .white (position 0x70000000000001c60600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x70001c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x7000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x7000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x700000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x700000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x7000000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x70000000000000000000001c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9270 (.cons h9295 (.cons h9162 (.cons h9166 (.cons h9272 (.cons h9273 (.cons h9296 .nil)))))))

theorem step9298 (h9297 : Safe .white (position 0x70000000000001c60600006000006000000000005000000 .black)) : Safe .white (position 0x70000000000010c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x70000000000001c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9297 .nil)

theorem step9299  : Safe .white (position 0x7000000000000000000000000000001c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9300 (h9162 : Safe .white (position 0x7000000000001c60600006000006000000000005000000 .white)) (h9163 : Safe .white (position 0x70000000000001c60600006000006000000000005000000 .white)) (h9166 : Safe .white (position 0x700000000000001c60600006000006000000000005000000 .white)) (h9272 : Safe .white (position 0x700000000000000000001c60600006000006000000000005000000 .white)) (h9296 : Safe .white (position 0x70000000000000000000001c60600006000006000000000005000000 .white)) (h9284 : Safe .white (position 0x70000000000000000000000000001c60600006000006000000000005000000 .white)) (h9287 : Safe .white (position 0x700000000000000000000000000001c60600006000006000000000005000000 .white)) (h9299 : Safe .white (position 0x7000000000000000000000000000001c60600006000006000000000005000000 .white)) : Safe .white (position 0x7000000000000000000001c60600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,6),(5,5),none⟩,some (position 0x7000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,6),(6,5),none⟩,some (position 0x70000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,6),(7,5),none⟩,some (position 0x700000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,6),(5,6),none⟩,some (position 0x700000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,6),(7,6),none⟩,some (position 0x70000000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,6),(5,7),none⟩,some (position 0x70000000000000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,6),(6,7),none⟩,some (position 0x700000000000000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,6),(7,7),none⟩,some (position 0x7000000000000000000000000000001c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9162 (.cons h9163 (.cons h9166 (.cons h9272 (.cons h9296 (.cons h9284 (.cons h9287 (.cons h9299 .nil))))))))

theorem step9301 (h9300 : Safe .white (position 0x7000000000000000000001c60600006000006000000000005000000 .black)) : Safe .white (position 0x7000000000000000000010c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x7000000000000000000001c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9300 .nil)

theorem step9302 (h9165 : Safe .white (position 0x70010c60600006000006000000000005000000 .white)) (h9294 : Safe .white (position 0x700000000010c60600006000006000000000005000000 .white)) (h9298 : Safe .white (position 0x70000000000010c60600006000006000000000005000000 .white)) (h9286 : Safe .white (position 0x70000000000000000010c60600006000006000000000005000000 .white)) (h9289 : Safe .white (position 0x700000000000000000010c60600006000006000000000005000000 .white)) (h9301 : Safe .white (position 0x7000000000000000000010c60600006000006000000000005000000 .white)) : Safe .white (position 0x7000000000010c60600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,5),(5,4),none⟩,some (position 0x70010c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x700000000010c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(6,5),none⟩,some (position 0x70000000000010c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x70000000000000000010c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x700000000000000000010c60600006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x7000000000000000000010c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9165 (.cons h9294 (.cons h9298 (.cons h9286 (.cons h9289 (.cons h9301 .nil))))))

theorem step9303 (h9302 : Safe .white (position 0x7000000000010c60600006000006000000000005000000 .black)) : Safe .white (position 0x70000000000c0c60600106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x7000000000010c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9302 .nil)

theorem step9304 (h9295 : Safe .white (position 0x7000001c60600006000006000000000005000000 .white)) (h9163 : Safe .white (position 0x70000000000001c60600006000006000000000005000000 .white)) (h9273 : Safe .white (position 0x7000000000000000000001c60600006000006000000000005000000 .white)) (h9296 : Safe .white (position 0x70000000000000000000001c60600006000006000000000005000000 .white)) : Safe .white (position 0x700000000000001c60600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,5),(7,4),none⟩,some (position 0x7000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(7,5),(6,5),none⟩,some (position 0x70000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(7,5),(6,6),none⟩,some (position 0x7000000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x70000000000000000000001c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9295 (.cons h9163 (.cons h9273 (.cons h9296 .nil))))

theorem step9305 (h9304 : Safe .white (position 0x700000000000001c60600006000006000000000005000000 .black)) : Safe .white (position 0x700000000000010c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x700000000000001c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9304 .nil)

theorem step9306 (h9163 : Safe .white (position 0x70000000000001c60600006000006000000000005000000 .white)) (h9166 : Safe .white (position 0x700000000000001c60600006000006000000000005000000 .white)) (h9273 : Safe .white (position 0x7000000000000000000001c60600006000006000000000005000000 .white)) (h9287 : Safe .white (position 0x700000000000000000000000000001c60600006000006000000000005000000 .white)) (h9299 : Safe .white (position 0x7000000000000000000000000000001c60600006000006000000000005000000 .white)) : Safe .white (position 0x70000000000000000000001c60600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,6),(6,5),none⟩,some (position 0x70000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(7,6),(7,5),none⟩,some (position 0x700000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(7,6),(6,6),none⟩,some (position 0x7000000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(7,6),(6,7),none⟩,some (position 0x700000000000000000000000000001c60600006000006000000000005000000 .white)⟩, ⟨⟨(7,6),(7,7),none⟩,some (position 0x7000000000000000000000000000001c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9163 (.cons h9166 (.cons h9273 (.cons h9287 (.cons h9299 .nil)))))

theorem step9307 (h9306 : Safe .white (position 0x70000000000000000000001c60600006000006000000000005000000 .black)) : Safe .white (position 0x70000000000000000000010c60600006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x70000000000000000000001c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9306 .nil)

theorem step9308 (h9165 : Safe .white (position 0x70010c60600006000006000000000005000000 .white)) (h9168 : Safe .white (position 0x7000010c60600006000006000000000005000000 .white)) (h9275 : Safe .white (position 0x7000000000010c60600006000006000000000005000000 .white)) (h9305 : Safe .white (position 0x700000000000010c60600006000006000000000005000000 .white)) (h9289 : Safe .white (position 0x700000000000000000010c60600006000006000000000005000000 .white)) (h9301 : Safe .white (position 0x7000000000000000000010c60600006000006000000000005000000 .white)) (h9307 : Safe .white (position 0x70000000000000000000010c60600006000006000000000005000000 .white)) : Safe .white (position 0x70000000000010c60600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x70010c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x7000010c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x7000000000010c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x700000000000010c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x700000000000000000010c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x7000000000000000000010c60600006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x70000000000000000000010c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9165 (.cons h9168 (.cons h9275 (.cons h9305 (.cons h9289 (.cons h9301 (.cons h9307 .nil)))))))

theorem step9309 (h9308 : Safe .white (position 0x70000000000010c60600006000006000000000005000000 .black)) : Safe .white (position 0x700000000000c0c60600106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x70000000000010c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9308 .nil)

theorem step9310 (h9269 : Safe .white (position 0xc0c60670106000006000000000005000000 .white)) (h9153 : Safe .white (position 0xc0c60700106000006000000000005000000 .white)) (h9170 : Safe .white (position 0xc0c67600106000006000000000005000000 .white)) (h9291 : Safe .white (position 0x7000000000c0c60600106000006000000000005000000 .white)) (h9303 : Safe .white (position 0x70000000000c0c60600106000006000000000005000000 .white)) (h9309 : Safe .white (position 0x700000000000c0c60600106000006000000000005000000 .white)) : Safe .white (position 0x700c0c60600106000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc0c60670106000006000000000005000000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc0c60700106000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0xc0c67600106000006000000000005000000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000000000c0c60600106000006000000000005000000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000000000c0c60600106000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x700000000000c0c60600106000006000000000005000000 .white)⟩]) (by decide) (.cons h9269 (.cons h9153 (.cons h9170 (.cons h9291 (.cons h9303 (.cons h9309 .nil))))))

theorem step9311 (h9310 : Safe .white (position 0x700c0c60600106000006000000000005000000 .black)) : Safe .white (position 0x700c0c60600006000016000000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x700c0c60600106000006000000000005000000 .black)⟩]) (by decide) (.cons h9310 .nil)

theorem step9312 (h9168 : Safe .white (position 0x7000010c60600006000006000000000005000000 .white)) (h9298 : Safe .white (position 0x70000000000010c60600006000006000000000005000000 .white)) (h9301 : Safe .white (position 0x7000000000000000000010c60600006000006000000000005000000 .white)) (h9307 : Safe .white (position 0x70000000000000000000010c60600006000006000000000005000000 .white)) : Safe .white (position 0x700000000000010c60600006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,5),(7,4),none⟩,some (position 0x7000010c60600006000006000000000005000000 .white)⟩, ⟨⟨(7,5),(6,5),none⟩,some (position 0x70000000000010c60600006000006000000000005000000 .white)⟩, ⟨⟨(7,5),(6,6),none⟩,some (position 0x7000000000000000000010c60600006000006000000000005000000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x70000000000000000000010c60600006000006000000000005000000 .white)⟩]) (by decide) (.cons h9168 (.cons h9298 (.cons h9301 (.cons h9307 .nil))))

theorem step9313 (h9312 : Safe .white (position 0x700000000000010c60600006000006000000000005000000 .black)) : Safe .white (position 0x7000000000000c0c60600106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x700000000000010c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9312 .nil)

theorem step9314 (h9170 : Safe .white (position 0xc0c67600106000006000000000005000000 .white)) (h9184 : Safe .white (position 0xc0c70600106000006000000000005000000 .white)) (h9309 : Safe .white (position 0x700000000000c0c60600106000006000000000005000000 .white)) (h9313 : Safe .white (position 0x7000000000000c0c60600106000006000000000005000000 .white)) : Safe .white (position 0x70000c0c60600106000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0xc0c67600106000006000000000005000000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0xc0c70600106000006000000000005000000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x700000000000c0c60600106000006000000000005000000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x7000000000000c0c60600106000006000000000005000000 .white)⟩]) (by decide) (.cons h9170 (.cons h9184 (.cons h9309 (.cons h9313 .nil))))

theorem step9315 (h9314 : Safe .white (position 0x70000c0c60600106000006000000000005000000 .black)) : Safe .white (position 0x70000c0c60600006000016000000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x70000c0c60600106000006000000000005000000 .black)⟩]) (by decide) (.cons h9314 .nil)

theorem step9316 (h9108 : Safe .white (position 0x1c60600006070006000000000005000000 .black)) : Safe .white (position 0xc60600106070006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,4),none⟩,some (position 0x1c60600006070006000000000005000000 .black)⟩]) (by decide) (.cons h9108 .nil)

theorem step9317 (h9154 : Safe .white (position 0x1c60700006000006000000000005000000 .black)) : Safe .white (position 0xc60700106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,4),none⟩,some (position 0x1c60700006000006000000000005000000 .black)⟩]) (by decide) (.cons h9154 .nil)

theorem step9318 (h9159 : Safe .white (position 0x1c70600006000006000000000005000000 .black)) : Safe .white (position 0xc70600106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,4),none⟩,some (position 0x1c70600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9159 .nil)

theorem step9319 (h9164 : Safe .white (position 0x70001c60600006000006000000000005000000 .black)) : Safe .white (position 0x70000c60600106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,4),none⟩,some (position 0x70001c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9164 .nil)

theorem step9320 (h9167 : Safe .white (position 0x7000001c60600006000006000000000005000000 .black)) : Safe .white (position 0x7000000c60600106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,4),none⟩,some (position 0x7000001c60600006000006000000000005000000 .black)⟩]) (by decide) (.cons h9167 .nil)

theorem step9321 (h9316 : Safe .white (position 0xc60600106070006000000000005000000 .white)) (h9317 : Safe .white (position 0xc60700106000006000000000005000000 .white)) (h9318 : Safe .white (position 0xc70600106000006000000000005000000 .white)) (h9319 : Safe .white (position 0x70000c60600106000006000000000005000000 .white)) (h9320 : Safe .white (position 0x7000000c60600106000006000000000005000000 .white)) : Safe .white (position 0xc67600106000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc60600106070006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc60700106000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc70600106000006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x70000c60600106000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x7000000c60600106000006000000000005000000 .white)⟩]) (by decide) (.cons h9316 (.cons h9317 (.cons h9318 (.cons h9319 (.cons h9320 .nil)))))

theorem step9322 (h9321 : Safe .white (position 0xc67600106000006000000000005000000 .black)) : Safe .white (position 0xc67600c06000016000000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0xc67600106000006000000000005000000 .black)⟩]) (by decide) (.cons h9321 .nil)

theorem step9323 (h9186 : Safe .white (position 0xc0c60600006070016000000000005000000 .white)) (h9232 : Safe .white (position 0xc0c60700006000016000000000005000000 .white)) (h9263 : Safe .white (position 0xc0c70600006000016000000000005000000 .white)) (h9311 : Safe .white (position 0x700c0c60600006000016000000000005000000 .white)) (h9315 : Safe .white (position 0x70000c0c60600006000016000000000005000000 .white)) (h9322 : Safe .white (position 0xc67600c06000016000000000005000000 .white)) : Safe .white (position 0xc0c67600006000016000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc0c60600006070016000000000005000000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc0c60700006000016000000000005000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc0c70600006000016000000000005000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x700c0c60600006000016000000000005000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x70000c0c60600006000016000000000005000000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0xc67600c06000016000000000005000000 .white)⟩]) (by decide) (.cons h9186 (.cons h9232 (.cons h9263 (.cons h9311 (.cons h9315 (.cons h9322 .nil))))))

theorem step9324 (h9323 : Safe .white (position 0xc0c67600006000016000000000005000000 .black)) : Safe .white (position 0xc0c67600006000006000000100005000000 .white) :=
  node_sound (es := [⟨⟨(3,1),(3,2),none⟩,some (position 0xc0c67600006000016000000000005000000 .black)⟩]) (by decide) (.cons h9323 .nil)

theorem step9325  : Safe .white (position 0x1c00600006000006000000000005007000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9326  : Safe .white (position 0x1c00600006000006000000700005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9327 (h9325 : Safe .white (position 0x1c00600006000006000000000005007000 .white)) (h9234 : Safe .white (position 0x1c00600006000006000000000005700000 .white)) (h9326 : Safe .white (position 0x1c00600006000006000000700005000000 .white)) (h9171 : Safe .white (position 0x1c00600006000006000070000005000000 .white)) : Safe .white (position 0x1c00600006000006000000000005070000 .black) :=
  node_sound (es := [⟨⟨(4,0),(3,0),none⟩,some (position 0x1c00600006000006000000000005007000 .white)⟩, ⟨⟨(4,0),(5,0),none⟩,some (position 0x1c00600006000006000000000005700000 .white)⟩, ⟨⟨(4,0),(3,1),none⟩,some (position 0x1c00600006000006000000700005000000 .white)⟩, ⟨⟨(4,0),(5,1),none⟩,some (position 0x1c00600006000006000070000005000000 .white)⟩]) (by decide) (.cons h9325 (.cons h9234 (.cons h9326 (.cons h9171 .nil))))

theorem step9328 (h9327 : Safe .white (position 0x1c00600006000006000000000005070000 .black)) : Safe .white (position 0x10c00600006000006000000000005070000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c00600006000006000000000005070000 .black)⟩]) (by decide) (.cons h9327 .nil)

theorem step9329 (h9233 : Safe .white (position 0x1c00600006000006000000000005070000 .white)) (h9235 : Safe .white (position 0x1c00600006000006000000000007000000 .white)) (h9171 : Safe .white (position 0x1c00600006000006000070000005000000 .white)) (h9172 : Safe .white (position 0x1c00600006000006000700000005000000 .white)) : Safe .white (position 0x1c00600006000006000000000005700000 .black) :=
  node_sound (es := [⟨⟨(5,0),(4,0),none⟩,some (position 0x1c00600006000006000000000005070000 .white)⟩, ⟨⟨(5,0),(6,0),none⟩,some (position 0x1c00600006000006000000000007000000 .white)⟩, ⟨⟨(5,0),(5,1),none⟩,some (position 0x1c00600006000006000070000005000000 .white)⟩, ⟨⟨(5,0),(6,1),none⟩,some (position 0x1c00600006000006000700000005000000 .white)⟩]) (by decide) (.cons h9233 (.cons h9235 (.cons h9171 (.cons h9172 .nil))))

theorem step9330 (h9329 : Safe .white (position 0x1c00600006000006000000000005700000 .black)) : Safe .white (position 0x10c00600006000006000000000005700000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c00600006000006000000000005700000 .black)⟩]) (by decide) (.cons h9329 .nil)

theorem step9331  : Safe .white (position 0x1c00600006000006000000000000700000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9332  : Safe .white (position 0x1c00600006000006000000000070000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9333  : Safe .white (position 0x1c00600006000006000070000000000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessBareStrategy
