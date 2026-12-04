import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step8160  : Safe .white (position 0x40000c0000070100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8161  : Safe .white (position 0x40070c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8162  : Safe .white (position 0x7000040000c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8163  : Safe .white (position 0x70000040000c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8164 (h8160 : Safe .white (position 0x40000c0000070100000006060005000000000000 .white)) (h8161 : Safe .white (position 0x40070c0000000100000006060005000000000000 .white)) (h8120 : Safe .white (position 0x47000c0000000100000006060005000000000000 .white)) (h8162 : Safe .white (position 0x7000040000c0000000100000006060005000000000000 .white)) (h8163 : Safe .white (position 0x70000040000c0000000100000006060005000000000000 .white)) : Safe .white (position 0x40700c0000000100000006060005000000000000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x40000c0000070100000006060005000000000000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x40070c0000000100000006060005000000000000 .white)⟩, ⟨⟨(5,4),(6,4),none⟩,some (position 0x47000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000040000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000040000c0000000100000006060005000000000000 .white)⟩]) (by decide) (.cons h8160 (.cons h8161 (.cons h8120 (.cons h8162 (.cons h8163 .nil)))))

theorem step8165 (h8164 : Safe .white (position 0x40700c0000000100000006060005000000000000 .black)) : Safe .white (position 0x40700c0000000000000016060005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x40700c0000000100000006060005000000000000 .black)⟩]) (by decide) (.cons h8164 .nil)

theorem step8166  : Safe .white (position 0xc0007000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8167  : Safe .white (position 0xc0070000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8168  : Safe .white (position 0x7000c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8169  : Safe .white (position 0x700000000000c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8170  : Safe .white (position 0x7000000000000c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8171 (h8166 : Safe .white (position 0xc0007000100000006060005000000000000 .white)) (h8167 : Safe .white (position 0xc0070000100000006060005000000000000 .white)) (h8168 : Safe .white (position 0x7000c0000000100000006060005000000000000 .white)) (h8169 : Safe .white (position 0x700000000000c0000000100000006060005000000000000 .white)) (h8170 : Safe .white (position 0x7000000000000c0000000100000006060005000000000000 .white)) : Safe .white (position 0x70000c0000000100000006060005000000000000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0xc0007000100000006060005000000000000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0xc0070000100000006060005000000000000 .white)⟩, ⟨⟨(7,4),(6,4),none⟩,some (position 0x7000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x700000000000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x7000000000000c0000000100000006060005000000000000 .white)⟩]) (by decide) (.cons h8166 (.cons h8167 (.cons h8168 (.cons h8169 (.cons h8170 .nil)))))

theorem step8172 (h8171 : Safe .white (position 0x70000c0000000100000006060005000000000000 .black)) : Safe .white (position 0x70000c0000000000000016060005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x70000c0000000100000006060005000000000000 .black)⟩]) (by decide) (.cons h8171 .nil)

theorem step8173  : Safe .white (position 0x40700c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8174  : Safe .white (position 0x700000000000040000c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8175  : Safe .white (position 0x70000000000000040000c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8176 (h8161 : Safe .white (position 0x40070c0000000100000006060005000000000000 .white)) (h8173 : Safe .white (position 0x40700c0000000100000006060005000000000000 .white)) (h8120 : Safe .white (position 0x47000c0000000100000006060005000000000000 .white)) (h8162 : Safe .white (position 0x7000040000c0000000100000006060005000000000000 .white)) (h8174 : Safe .white (position 0x700000000000040000c0000000100000006060005000000000000 .white)) (h8175 : Safe .white (position 0x70000000000000040000c0000000100000006060005000000000000 .white)) : Safe .white (position 0x70000040000c0000000100000006060005000000000000 .black) :=
  node_sound (es := [⟨⟨(5,5),(4,4),none⟩,some (position 0x40070c0000000100000006060005000000000000 .white)⟩, ⟨⟨(5,5),(5,4),none⟩,some (position 0x40700c0000000100000006060005000000000000 .white)⟩, ⟨⟨(5,5),(6,4),none⟩,some (position 0x47000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x7000040000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x700000000000040000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x70000000000000040000c0000000100000006060005000000000000 .white)⟩]) (by decide) (.cons h8161 (.cons h8173 (.cons h8120 (.cons h8162 (.cons h8174 (.cons h8175 .nil))))))

theorem step8177 (h8176 : Safe .white (position 0x70000040000c0000000100000006060005000000000000 .black)) : Safe .white (position 0x70000040000c0000000000000016060005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x70000040000c0000000100000006060005000000000000 .black)⟩]) (by decide) (.cons h8176 .nil)

theorem step8178  : Safe .white (position 0x700000000000000040000c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8179 (h8120 : Safe .white (position 0x47000c0000000100000006060005000000000000 .white)) (h8121 : Safe .white (position 0x70000c0000000100000006060005000000000000 .white)) (h8175 : Safe .white (position 0x70000000000000040000c0000000100000006060005000000000000 .white)) (h8178 : Safe .white (position 0x700000000000000040000c0000000100000006060005000000000000 .white)) : Safe .white (position 0x7000000040000c0000000100000006060005000000000000 .black) :=
  node_sound (es := [⟨⟨(7,5),(6,4),none⟩,some (position 0x47000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(7,5),(7,4),none⟩,some (position 0x70000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(7,5),(6,6),none⟩,some (position 0x70000000000000040000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x700000000000000040000c0000000100000006060005000000000000 .white)⟩]) (by decide) (.cons h8120 (.cons h8121 (.cons h8175 (.cons h8178 .nil))))

theorem step8180 (h8179 : Safe .white (position 0x7000000040000c0000000100000006060005000000000000 .black)) : Safe .white (position 0x7000000040000c0000000000000016060005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x7000000040000c0000000100000006060005000000000000 .black)⟩]) (by decide) (.cons h8179 .nil)

theorem step8181  : Safe .white (position 0x4700000000000c00000016060005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8182 (h8123 : Safe .white (position 0x40000c0070000000000016060005000000000000 .white)) (h8165 : Safe .white (position 0x40700c0000000000000016060005000000000000 .white)) (h8172 : Safe .white (position 0x70000c0000000000000016060005000000000000 .white)) (h8177 : Safe .white (position 0x70000040000c0000000000000016060005000000000000 .white)) (h8180 : Safe .white (position 0x7000000040000c0000000000000016060005000000000000 .white)) (h8181 : Safe .white (position 0x4700000000000c00000016060005000000000000 .white)) : Safe .white (position 0x47000c0000000000000016060005000000000000 .black) :=
  node_sound (es := [⟨⟨(6,4),(7,3),none⟩,some (position 0x40000c0070000000000016060005000000000000 .white)⟩, ⟨⟨(6,4),(5,4),none⟩,some (position 0x40700c0000000000000016060005000000000000 .white)⟩, ⟨⟨(6,4),(7,4),none⟩,some (position 0x70000c0000000000000016060005000000000000 .white)⟩, ⟨⟨(6,4),(5,5),none⟩,some (position 0x70000040000c0000000000000016060005000000000000 .white)⟩, ⟨⟨(6,4),(7,5),none⟩,some (position 0x7000000040000c0000000000000016060005000000000000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4700000000000c00000016060005000000000000 .white)⟩]) (by decide) (.cons h8123 (.cons h8165 (.cons h8172 (.cons h8177 (.cons h8180 (.cons h8181 .nil))))))

theorem step8183 (h8182 : Safe .white (position 0x47000c0000000000000016060005000000000000 .black)) : Safe .white (position 0x47000c0000000000000006060005100000000000 .white) :=
  node_sound (es := [⟨⟨(3,1),(3,2),none⟩,some (position 0x47000c0000000000000016060005000000000000 .black)⟩]) (by decide) (.cons h8182 .nil)

theorem step8184  : Safe .white (position 0xc0000000100007006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8185  : Safe .white (position 0xc0000000100700006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8186  : Safe .white (position 0x700c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8187 (h8184 : Safe .white (position 0xc0000000100007006060005000000000000 .white)) (h8185 : Safe .white (position 0xc0000000100700006060005000000000000 .white)) (h8167 : Safe .white (position 0xc0070000100000006060005000000000000 .white)) (h8186 : Safe .white (position 0x700c0000000100000006060005000000000000 .white)) (h8168 : Safe .white (position 0x7000c0000000100000006060005000000000000 .white)) (h8121 : Safe .white (position 0x70000c0000000100000006060005000000000000 .white)) : Safe .white (position 0xc0007000100000006060005000000000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(5,2),none⟩,some (position 0xc0000000100007006060005000000000000 .white)⟩, ⟨⟨(6,3),(7,2),none⟩,some (position 0xc0000000100700006060005000000000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc0070000100000006060005000000000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x700c0000000100000006060005000000000000 .white)⟩, ⟨⟨(6,3),(6,4),none⟩,some (position 0x7000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x70000c0000000100000006060005000000000000 .white)⟩]) (by decide) (.cons h8184 (.cons h8185 (.cons h8167 (.cons h8186 (.cons h8168 (.cons h8121 .nil))))))

theorem step8188 (h8187 : Safe .white (position 0xc0007000100000006060005000000000000 .black)) : Safe .white (position 0xc0007000000000016060005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0xc0007000100000006060005000000000000 .black)⟩]) (by decide) (.cons h8187 .nil)

theorem step8189 (h8185 : Safe .white (position 0xc0000000100700006060005000000000000 .white)) (h8166 : Safe .white (position 0xc0007000100000006060005000000000000 .white)) (h8168 : Safe .white (position 0x7000c0000000100000006060005000000000000 .white)) (h8121 : Safe .white (position 0x70000c0000000100000006060005000000000000 .white)) : Safe .white (position 0xc0070000100000006060005000000000000 .black) :=
  node_sound (es := [⟨⟨(7,3),(7,2),none⟩,some (position 0xc0000000100700006060005000000000000 .white)⟩, ⟨⟨(7,3),(6,3),none⟩,some (position 0xc0007000100000006060005000000000000 .white)⟩, ⟨⟨(7,3),(6,4),none⟩,some (position 0x7000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x70000c0000000100000006060005000000000000 .white)⟩]) (by decide) (.cons h8185 (.cons h8166 (.cons h8168 (.cons h8121 .nil))))

theorem step8190 (h8189 : Safe .white (position 0xc0070000100000006060005000000000000 .black)) : Safe .white (position 0xc0070000000000016060005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0xc0070000100000006060005000000000000 .black)⟩]) (by decide) (.cons h8189 .nil)

theorem step8191  : Safe .white (position 0x70000000000c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8192 (h8166 : Safe .white (position 0xc0007000100000006060005000000000000 .white)) (h8167 : Safe .white (position 0xc0070000100000006060005000000000000 .white)) (h8186 : Safe .white (position 0x700c0000000100000006060005000000000000 .white)) (h8121 : Safe .white (position 0x70000c0000000100000006060005000000000000 .white)) (h8191 : Safe .white (position 0x70000000000c0000000100000006060005000000000000 .white)) (h8169 : Safe .white (position 0x700000000000c0000000100000006060005000000000000 .white)) (h8170 : Safe .white (position 0x7000000000000c0000000100000006060005000000000000 .white)) : Safe .white (position 0x7000c0000000100000006060005000000000000 .black) :=
  node_sound (es := [⟨⟨(6,4),(6,3),none⟩,some (position 0xc0007000100000006060005000000000000 .white)⟩, ⟨⟨(6,4),(7,3),none⟩,some (position 0xc0070000100000006060005000000000000 .white)⟩, ⟨⟨(6,4),(5,4),none⟩,some (position 0x700c0000000100000006060005000000000000 .white)⟩, ⟨⟨(6,4),(7,4),none⟩,some (position 0x70000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(6,4),(5,5),none⟩,some (position 0x70000000000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(6,4),(6,5),none⟩,some (position 0x700000000000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(6,4),(7,5),none⟩,some (position 0x7000000000000c0000000100000006060005000000000000 .white)⟩]) (by decide) (.cons h8166 (.cons h8167 (.cons h8186 (.cons h8121 (.cons h8191 (.cons h8169 (.cons h8170 .nil)))))))

theorem step8193 (h8192 : Safe .white (position 0x7000c0000000100000006060005000000000000 .black)) : Safe .white (position 0x7000c0000000000000016060005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x7000c0000000100000006060005000000000000 .black)⟩]) (by decide) (.cons h8192 .nil)

theorem step8194  : Safe .white (position 0x7000000000000000000c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8195  : Safe .white (position 0x70000000000000000000c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8196  : Safe .white (position 0x700000000000000000000c0000000100000006060005000000000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8197 (h8186 : Safe .white (position 0x700c0000000100000006060005000000000000 .white)) (h8168 : Safe .white (position 0x7000c0000000100000006060005000000000000 .white)) (h8121 : Safe .white (position 0x70000c0000000100000006060005000000000000 .white)) (h8191 : Safe .white (position 0x70000000000c0000000100000006060005000000000000 .white)) (h8170 : Safe .white (position 0x7000000000000c0000000100000006060005000000000000 .white)) (h8194 : Safe .white (position 0x7000000000000000000c0000000100000006060005000000000000 .white)) (h8195 : Safe .white (position 0x70000000000000000000c0000000100000006060005000000000000 .white)) (h8196 : Safe .white (position 0x700000000000000000000c0000000100000006060005000000000000 .white)) : Safe .white (position 0x700000000000c0000000100000006060005000000000000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x700c0000000100000006060005000000000000 .white)⟩, ⟨⟨(6,5),(6,4),none⟩,some (position 0x7000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x70000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x70000000000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x7000000000000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x7000000000000000000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x70000000000000000000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x700000000000000000000c0000000100000006060005000000000000 .white)⟩]) (by decide) (.cons h8186 (.cons h8168 (.cons h8121 (.cons h8191 (.cons h8170 (.cons h8194 (.cons h8195 (.cons h8196 .nil))))))))

theorem step8198 (h8197 : Safe .white (position 0x700000000000c0000000100000006060005000000000000 .black)) : Safe .white (position 0x700000000000c0000000000000016060005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x700000000000c0000000100000006060005000000000000 .black)⟩]) (by decide) (.cons h8197 .nil)

theorem step8199 (h8168 : Safe .white (position 0x7000c0000000100000006060005000000000000 .white)) (h8121 : Safe .white (position 0x70000c0000000100000006060005000000000000 .white)) (h8169 : Safe .white (position 0x700000000000c0000000100000006060005000000000000 .white)) (h8195 : Safe .white (position 0x70000000000000000000c0000000100000006060005000000000000 .white)) (h8196 : Safe .white (position 0x700000000000000000000c0000000100000006060005000000000000 .white)) : Safe .white (position 0x7000000000000c0000000100000006060005000000000000 .black) :=
  node_sound (es := [⟨⟨(7,5),(6,4),none⟩,some (position 0x7000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(7,5),(7,4),none⟩,some (position 0x70000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(7,5),(6,5),none⟩,some (position 0x700000000000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(7,5),(6,6),none⟩,some (position 0x70000000000000000000c0000000100000006060005000000000000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x700000000000000000000c0000000100000006060005000000000000 .white)⟩]) (by decide) (.cons h8168 (.cons h8121 (.cons h8169 (.cons h8195 (.cons h8196 .nil)))))

theorem step8200 (h8199 : Safe .white (position 0x7000000000000c0000000100000006060005000000000000 .black)) : Safe .white (position 0x7000000000000c0000000000000016060005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x7000000000000c0000000100000006060005000000000000 .black)⟩]) (by decide) (.cons h8199 .nil)

theorem step8201  : Safe .white (position 0x7000000000000c00000016060005000000000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8202 (h8188 : Safe .white (position 0xc0007000000000016060005000000000000 .white)) (h8190 : Safe .white (position 0xc0070000000000016060005000000000000 .white)) (h8193 : Safe .white (position 0x7000c0000000000000016060005000000000000 .white)) (h8198 : Safe .white (position 0x700000000000c0000000000000016060005000000000000 .white)) (h8200 : Safe .white (position 0x7000000000000c0000000000000016060005000000000000 .white)) (h8201 : Safe .white (position 0x7000000000000c00000016060005000000000000 .white)) : Safe .white (position 0x70000c0000000000000016060005000000000000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0xc0007000000000016060005000000000000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0xc0070000000000016060005000000000000 .white)⟩, ⟨⟨(7,4),(6,4),none⟩,some (position 0x7000c0000000000000016060005000000000000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x700000000000c0000000000000016060005000000000000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x7000000000000c0000000000000016060005000000000000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7000000000000c00000016060005000000000000 .white)⟩]) (by decide) (.cons h8188 (.cons h8190 (.cons h8193 (.cons h8198 (.cons h8200 (.cons h8201 .nil))))))

theorem step8203 (h8202 : Safe .white (position 0x70000c0000000000000016060005000000000000 .black)) : Safe .white (position 0x70000c0000000000000006060005100000000000 .white) :=
  node_sound (es := [⟨⟨(3,1),(3,2),none⟩,some (position 0x70000c0000000000000016060005000000000000 .black)⟩]) (by decide) (.cons h8202 .nil)

theorem step8204  : Safe .white (position 0x400000000000000000000000000c00700006060005100000000000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8205  : Safe .white (position 0x400000000000000000000007000c00000006060005100000000000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8206  : Safe .white (position 0x400000000000000700000000000c00000006060005100000000000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8207 (h8204 : Safe .white (position 0x400000000000000000000000000c00700006060005100000000000 .white)) (h8205 : Safe .white (position 0x400000000000000000000007000c00000006060005100000000000 .white)) (h8206 : Safe .white (position 0x400000000000000700000000000c00000006060005100000000000 .white)) : Safe .white (position 0x400000000000000000000070000c00000006060005100000000000 .black) :=
  node_sound (es := [⟨⟨(7,3),(7,2),none⟩,some (position 0x400000000000000000000000000c00700006060005100000000000 .white)⟩, ⟨⟨(7,3),(6,3),none⟩,some (position 0x400000000000000000000007000c00000006060005100000000000 .white)⟩, ⟨⟨(7,3),(6,4),none⟩,some (position 0x400000000000000700000000000c00000006060005100000000000 .white)⟩]) (by decide) (.cons h8204 (.cons h8205 (.cons h8206 .nil)))

theorem step8208 (h8207 : Safe .white (position 0x400000000000000000000070000c00000006060005100000000000 .black)) : Safe .white (position 0x4000000070000c00000006060005100000000000 .white) :=
  node_sound (es := [⟨⟨(7,4),(5,6),none⟩,some (position 0x400000000000000000000070000c00000006060005100000000000 .black)⟩]) (by decide) (.cons h8207 .nil)

theorem step8209 (h8159 : Safe .white (position 0x40000c0000000000700006060005100000000000 .white)) (h8183 : Safe .white (position 0x47000c0000000000000006060005100000000000 .white)) (h8203 : Safe .white (position 0x70000c0000000000000006060005100000000000 .white)) (h8208 : Safe .white (position 0x4000000070000c00000006060005100000000000 .white)) : Safe .white (position 0x40000c0070000000000006060005100000000000 .black) :=
  node_sound (es := [⟨⟨(7,3),(7,2),none⟩,some (position 0x40000c0000000000700006060005100000000000 .white)⟩, ⟨⟨(7,3),(6,4),none⟩,some (position 0x47000c0000000000000006060005100000000000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x70000c0000000000000006060005100000000000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000070000c00000006060005100000000000 .white)⟩]) (by decide) (.cons h8159 (.cons h8183 (.cons h8203 (.cons h8208 .nil))))

theorem step8210 (h8209 : Safe .white (position 0x40000c0070000000000006060005100000000000 .black)) : Safe .white (position 0x40000c0070000000000006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,0),(3,1),none⟩,some (position 0x40000c0070000000000006060005100000000000 .black)⟩]) (by decide) (.cons h8209 .nil)

theorem step8211 (h8091 : Safe .white (position 0x40000c0060000000000006060705000000010000 .white)) (h8133 : Safe .white (position 0x40000c0060000000000006067005000000010000 .white)) (h8147 : Safe .white (position 0x40000c0060000000700006060005000000010000 .white)) (h8210 : Safe .white (position 0x40000c0070000000000006060005000000010000 .white)) : Safe .white (position 0x40000c0060000000070006060005000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x40000c0060000000000006060705000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x40000c0060000000000006067005000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x40000c0060000000700006060005000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x40000c0070000000000006060005000000010000 .white)⟩]) (by decide) (.cons h8091 (.cons h8133 (.cons h8147 (.cons h8210 .nil))))

theorem step8212 (h8211 : Safe .white (position 0x40000c0060000000070006060005000000010000 .black)) : Safe .white (position 0x40000c0060000000070006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(4,1),none⟩,some (position 0x40000c0060000000070006060005000000010000 .black)⟩]) (by decide) (.cons h8211 .nil)

theorem step8213  : Safe .white (position 0x40007c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8214  : Safe .white (position 0x700040000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8215  : Safe .white (position 0x7000040000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8216  : Safe .white (position 0x70000040000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8217 (h5693 : Safe .white (position 0x40000c0060070000000056060000000000010000 .white)) (h8213 : Safe .white (position 0x40007c0060000000000056060000000000010000 .white)) (h5694 : Safe .white (position 0x40700c0060000000000056060000000000010000 .white)) (h8214 : Safe .white (position 0x700040000c0060000000000056060000000000010000 .white)) (h8215 : Safe .white (position 0x7000040000c0060000000000056060000000000010000 .white)) (h8216 : Safe .white (position 0x70000040000c0060000000000056060000000000010000 .white)) : Safe .white (position 0x40070c0060000000000056060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x40000c0060070000000056060000000000010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0x40007c0060000000000056060000000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x40700c0060000000000056060000000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x700040000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x7000040000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x70000040000c0060000000000056060000000000010000 .white)⟩]) (by decide) (.cons h5693 (.cons h8213 (.cons h5694 (.cons h8214 (.cons h8215 (.cons h8216 .nil))))))

theorem step8218 (h8217 : Safe .white (position 0x40070c0060000000000056060000000000010000 .black)) : Safe .white (position 0x40070c0060500000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x40070c0060000000000056060000000000010000 .black)⟩]) (by decide) (.cons h8217 .nil)

theorem step8219  : Safe .white (position 0x40000c7060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8220  : Safe .white (position 0x7040000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8221  : Safe .white (position 0x700000000040000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8222  : Safe .white (position 0x7000000000040000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8223  : Safe .white (position 0x70000000000040000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8224  : Safe .white (position 0x4005007060000c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8225  : Safe .white (position 0x4005070060000c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8226  : Safe .white (position 0x4005700060000c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8227  : Safe .white (position 0x704005000060000c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8228  : Safe .white (position 0x70004005000060000c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8229  : Safe .white (position 0x70000000004005000060000c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8230  : Safe .white (position 0x700000000004005000060000c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8231 (h8224 : Safe .white (position 0x4005007060000c00000006060000000000010000 .white)) (h8225 : Safe .white (position 0x4005070060000c00000006060000000000010000 .white)) (h8226 : Safe .white (position 0x4005700060000c00000006060000000000010000 .white)) (h8227 : Safe .white (position 0x704005000060000c00000006060000000000010000 .white)) (h8228 : Safe .white (position 0x70004005000060000c00000006060000000000010000 .white)) (h8229 : Safe .white (position 0x70000000004005000060000c00000006060000000000010000 .white)) (h8230 : Safe .white (position 0x700000000004005000060000c00000006060000000000010000 .white)) : Safe .white (position 0x7004005000060000c00000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(1,4),none⟩,some (position 0x4005007060000c00000006060000000000010000 .white)⟩, ⟨⟨(2,5),(2,4),none⟩,some (position 0x4005070060000c00000006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,4),none⟩,some (position 0x4005700060000c00000006060000000000010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x704005000060000c00000006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x70004005000060000c00000006060000000000010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x70000000004005000060000c00000006060000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x700000000004005000060000c00000006060000000000010000 .white)⟩]) (by decide) (.cons h8224 (.cons h8225 (.cons h8226 (.cons h8227 (.cons h8228 (.cons h8229 (.cons h8230 .nil)))))))

theorem step8232 (h8231 : Safe .white (position 0x7004005000060000c00000006060000000000010000 .black)) : Safe .white (position 0x7004000000060000c00000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(4,4),none⟩,some (position 0x7004005000060000c00000006060000000000010000 .black)⟩]) (by decide) (.cons h8231 .nil)

theorem step8233 (h8219 : Safe .white (position 0x40000c7060000000000056060000000000010000 .white)) (h8213 : Safe .white (position 0x40007c0060000000000056060000000000010000 .white)) (h8220 : Safe .white (position 0x7040000c0060000000000056060000000000010000 .white)) (h8214 : Safe .white (position 0x700040000c0060000000000056060000000000010000 .white)) (h8221 : Safe .white (position 0x700000000040000c0060000000000056060000000000010000 .white)) (h8222 : Safe .white (position 0x7000000000040000c0060000000000056060000000000010000 .white)) (h8223 : Safe .white (position 0x70000000000040000c0060000000000056060000000000010000 .white)) (h8232 : Safe .white (position 0x7004000000060000c00000056060000000000010000 .white)) : Safe .white (position 0x70040000c0060000000000056060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(1,4),none⟩,some (position 0x40000c7060000000000056060000000000010000 .white)⟩, ⟨⟨(2,5),(3,4),none⟩,some (position 0x40007c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x7040000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x700040000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x700000000040000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x7000000000040000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x70000000000040000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7004000000060000c00000056060000000000010000 .white)⟩]) (by decide) (.cons h8219 (.cons h8213 (.cons h8220 (.cons h8214 (.cons h8221 (.cons h8222 (.cons h8223 (.cons h8232 .nil))))))))

theorem step8234 (h8233 : Safe .white (position 0x70040000c0060000000000056060000000000010000 .black)) : Safe .white (position 0x70040000c0060500000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x70040000c0060000000000056060000000000010000 .black)⟩]) (by decide) (.cons h8233 .nil)

theorem step8235  : Safe .white (position 0x70040000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8236  : Safe .white (position 0x700000000000040000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8237  : Safe .white (position 0x4000070060000c00000006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8238  : Safe .white (position 0x4000700060000c00000006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8239  : Safe .white (position 0x4007000060000c00000006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8240  : Safe .white (position 0x7004000000060000c00000006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8241  : Safe .white (position 0x700004000000060000c00000006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8242  : Safe .white (position 0x700000000004000000060000c00000006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8243  : Safe .white (position 0x7000000000004000000060000c00000006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8244  : Safe .white (position 0x70000000000004000000060000c00000006060000005000010000 .white) :=
  node_sound (es := [⟨⟨(1,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8245 (h8237 : Safe .white (position 0x4000070060000c00000006060000005000010000 .white)) (h8238 : Safe .white (position 0x4000700060000c00000006060000005000010000 .white)) (h8239 : Safe .white (position 0x4007000060000c00000006060000005000010000 .white)) (h8240 : Safe .white (position 0x7004000000060000c00000006060000005000010000 .white)) (h8241 : Safe .white (position 0x700004000000060000c00000006060000005000010000 .white)) (h8242 : Safe .white (position 0x700000000004000000060000c00000006060000005000010000 .white)) (h8243 : Safe .white (position 0x7000000000004000000060000c00000006060000005000010000 .white)) (h8244 : Safe .white (position 0x70000000000004000000060000c00000006060000005000010000 .white)) : Safe .white (position 0x70004000000060000c00000006060000005000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(2,4),none⟩,some (position 0x4000070060000c00000006060000005000010000 .white)⟩, ⟨⟨(3,5),(3,4),none⟩,some (position 0x4000700060000c00000006060000005000010000 .white)⟩, ⟨⟨(3,5),(4,4),none⟩,some (position 0x4007000060000c00000006060000005000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x7004000000060000c00000006060000005000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x700004000000060000c00000006060000005000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x700000000004000000060000c00000006060000005000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x7000000000004000000060000c00000006060000005000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x70000000000004000000060000c00000006060000005000010000 .white)⟩]) (by decide) (.cons h8237 (.cons h8238 (.cons h8239 (.cons h8240 (.cons h8241 (.cons h8242 (.cons h8243 (.cons h8244 .nil))))))))

theorem step8246 (h8245 : Safe .white (position 0x70004000000060000c00000006060000005000010000 .black)) : Safe .white (position 0x70004000000060000c00000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(1,1),none⟩,some (position 0x70004000000060000c00000006060000005000010000 .black)⟩]) (by decide) (.cons h8245 .nil)

theorem step8247 (h8213 : Safe .white (position 0x40007c0060000000000056060000000000010000 .white)) (h8235 : Safe .white (position 0x70040000c0060000000000056060000000000010000 .white)) (h8215 : Safe .white (position 0x7000040000c0060000000000056060000000000010000 .white)) (h8222 : Safe .white (position 0x7000000000040000c0060000000000056060000000000010000 .white)) (h8223 : Safe .white (position 0x70000000000040000c0060000000000056060000000000010000 .white)) (h8236 : Safe .white (position 0x700000000000040000c0060000000000056060000000000010000 .white)) (h8246 : Safe .white (position 0x70004000000060000c00000056060000000000010000 .white)) : Safe .white (position 0x700040000c0060000000000056060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0x40007c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x70040000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x7000040000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000000000040000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000040000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700000000000040000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70004000000060000c00000056060000000000010000 .white)⟩]) (by decide) (.cons h8213 (.cons h8235 (.cons h8215 (.cons h8222 (.cons h8223 (.cons h8236 (.cons h8246 .nil)))))))

theorem step8248 (h8247 : Safe .white (position 0x700040000c0060000000000056060000000000010000 .black)) : Safe .white (position 0x700040000c0060500000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x700040000c0060000000000056060000000000010000 .black)⟩]) (by decide) (.cons h8247 .nil)

theorem step8249 (h8042 : Safe .white (position 0x40000c0060500700000006060000000000010000 .white)) (h8050 : Safe .white (position 0x40000c0060570000000006060000000000010000 .white)) (h8218 : Safe .white (position 0x40070c0060500000000006060000000000010000 .white)) (h8234 : Safe .white (position 0x70040000c0060500000000006060000000000010000 .white)) (h8248 : Safe .white (position 0x700040000c0060500000000006060000000000010000 .white)) : Safe .white (position 0x40007c0060500000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x40000c0060500700000006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0x40000c0060570000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,4),none⟩,some (position 0x40070c0060500000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x70040000c0060500000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700040000c0060500000000006060000000000010000 .white)⟩]) (by decide) (.cons h8042 (.cons h8050 (.cons h8218 (.cons h8234 (.cons h8248 .nil)))))

theorem step8250 (h8249 : Safe .white (position 0x40007c0060500000000006060000000000010000 .black)) : Safe .white (position 0x40007c0060000000000006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(5,3),none⟩,some (position 0x40007c0060500000000006060000000000010000 .black)⟩]) (by decide) (.cons h8249 .nil)

theorem step8251  : Safe .white (position 0x400000000000000000000060000c00000706060005000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8252  : Safe .white (position 0x400000000000000007000060000c00000006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8253  : Safe .white (position 0x400000000000000070000060000c00000006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8254 (h8053 : Safe .white (position 0x400000000000000000000060000c00000076060005000000010000 .white)) (h8251 : Safe .white (position 0x400000000000000000000060000c00000706060005000000010000 .white)) (h8054 : Safe .white (position 0x400000000000000000000060000c00007006060005000000010000 .white)) (h8252 : Safe .white (position 0x400000000000000007000060000c00000006060005000000010000 .white)) (h8253 : Safe .white (position 0x400000000000000070000060000c00000006060005000000010000 .white)) : Safe .white (position 0x400000000000000000000060070c00000006060005000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x400000000000000000000060000c00000076060005000000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x400000000000000000000060000c00000706060005000000010000 .white)⟩, ⟨⟨(4,3),(5,2),none⟩,some (position 0x400000000000000000000060000c00007006060005000000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x400000000000000007000060000c00000006060005000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x400000000000000070000060000c00000006060005000000010000 .white)⟩]) (by decide) (.cons h8053 (.cons h8251 (.cons h8054 (.cons h8252 (.cons h8253 .nil)))))

theorem step8255 (h8254 : Safe .white (position 0x400000000000000000000060070c00000006060005000000010000 .black)) : Safe .white (position 0x4000000060070c00000006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(5,6),none⟩,some (position 0x400000000000000000000060070c00000006060005000000010000 .black)⟩]) (by decide) (.cons h8254 .nil)

theorem step8256 (h8052 : Safe .white (position 0x40000c0060000000000076060005000000010000 .white)) (h5874 : Safe .white (position 0x40000c0060000000000706060005000000010000 .white)) (h8250 : Safe .white (position 0x40007c0060000000000006060005000000010000 .white)) (h5969 : Safe .white (position 0x40070c0060000000000006060005000000010000 .white)) (h6005 : Safe .white (position 0x40700c0060000000000006060005000000010000 .white)) (h8255 : Safe .white (position 0x4000000060070c00000006060005000000010000 .white)) : Safe .white (position 0x40000c0060070000000006060005000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000c0060000000000076060005000000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0060000000000706060005000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x40007c0060000000000006060005000000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x40070c0060000000000006060005000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0060000000000006060005000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060070c00000006060005000000010000 .white)⟩]) (by decide) (.cons h8052 (.cons h5874 (.cons h8250 (.cons h5969 (.cons h6005 (.cons h8255 .nil))))))

theorem step8257 (h8256 : Safe .white (position 0x40000c0060070000000006060005000000010000 .black)) : Safe .white (position 0x40000c0060070000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(4,1),none⟩,some (position 0x40000c0060070000000006060005000000010000 .black)⟩]) (by decide) (.cons h8256 .nil)

theorem step8258  : Safe .white (position 0x40000c0060000000000006560000070000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8259  : Safe .white (position 0x40000c0060000000000007560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessEarlierStrategy
