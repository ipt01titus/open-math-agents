import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step7294 (h7293 : Safe .white (position 0x7000000040000c0560600606000000000000000000010000 .black)) : Safe .white (position 0x7000000040000c0c60600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x7000000040000c0560600606000000000000000000010000 .black)⟩]) (by decide) (.cons h7293 .nil)

theorem step7295 (h7260 : Safe .white (position 0x7000000040000c0560600606000000000000000000010000 .white)) (h7197 : Safe .white (position 0x70000000000000040000c0560600606000000000000000000010000 .white)) (h7264 : Safe .white (position 0x7000000000000000000000040000c0560600606000000000000000000010000 .white)) (h7266 : Safe .white (position 0x70000000000000000000000040000c0560600606000000000000000000010000 .white)) : Safe .white (position 0x700000000000000040000c0560600606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,6),(7,5),none⟩,some (position 0x7000000040000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(7,6),(6,6),none⟩,some (position 0x70000000000000040000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(7,6),(6,7),none⟩,some (position 0x7000000000000000000000040000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(7,6),(7,7),none⟩,some (position 0x70000000000000000000000040000c0560600606000000000000000000010000 .white)⟩]) (by decide) (.cons h7260 (.cons h7197 (.cons h7264 (.cons h7266 .nil))))

theorem step7296 (h7295 : Safe .white (position 0x700000000000000040000c0560600606000000000000000000010000 .black)) : Safe .white (position 0x700000000000000040000c0c60600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x700000000000000040000c0560600606000000000000000000010000 .black)⟩]) (by decide) (.cons h7295 .nil)

theorem step7297 (h7197 : Safe .white (position 0x70000000000000040000c0560600606000000000000000000010000 .white)) (h7262 : Safe .white (position 0x700000000000000040000c0560600606000000000000000000010000 .white)) (h7253 : Safe .white (position 0x700000000000000000000040000c0560600606000000000000000000010000 .white)) (h7266 : Safe .white (position 0x70000000000000000000000040000c0560600606000000000000000000010000 .white)) : Safe .white (position 0x7000000000000000000000040000c0560600606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,7),(6,6),none⟩,some (position 0x70000000000000040000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(6,7),(7,6),none⟩,some (position 0x700000000000000040000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(6,7),(5,7),none⟩,some (position 0x700000000000000000000040000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(6,7),(7,7),none⟩,some (position 0x70000000000000000000000040000c0560600606000000000000000000010000 .white)⟩]) (by decide) (.cons h7197 (.cons h7262 (.cons h7253 (.cons h7266 .nil))))

theorem step7298 (h7297 : Safe .white (position 0x7000000000000000000000040000c0560600606000000000000000000010000 .black)) : Safe .white (position 0x7000000000000000000000040000c0c60600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x7000000000000000000000040000c0560600606000000000000000000010000 .black)⟩]) (by decide) (.cons h7297 .nil)

theorem step7299 (h7197 : Safe .white (position 0x70000000000000040000c0560600606000000000000000000010000 .white)) (h7262 : Safe .white (position 0x700000000000000040000c0560600606000000000000000000010000 .white)) (h7264 : Safe .white (position 0x7000000000000000000000040000c0560600606000000000000000000010000 .white)) : Safe .white (position 0x70000000000000000000000040000c0560600606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,7),(6,6),none⟩,some (position 0x70000000000000040000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(7,7),(7,6),none⟩,some (position 0x700000000000000040000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(7,7),(6,7),none⟩,some (position 0x7000000000000000000000040000c0560600606000000000000000000010000 .white)⟩]) (by decide) (.cons h7197 (.cons h7262 (.cons h7264 .nil)))

theorem step7300 (h7299 : Safe .white (position 0x70000000000000000000000040000c0560600606000000000000000000010000 .black)) : Safe .white (position 0x70000000000000000000000040000c0c60600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x70000000000000000000000040000c0560600606000000000000000000010000 .black)⟩]) (by decide) (.cons h7299 .nil)

theorem step7301 (h7199 : Safe .white (position 0x70000040000c0c60600606000000500000000000010000 .white)) (h7294 : Safe .white (position 0x7000000040000c0c60600606000000500000000000010000 .white)) (h7296 : Safe .white (position 0x700000000000000040000c0c60600606000000500000000000010000 .white)) (h7280 : Safe .white (position 0x700000000000000000000040000c0c60600606000000500000000000010000 .white)) (h7298 : Safe .white (position 0x7000000000000000000000040000c0c60600606000000500000000000010000 .white)) (h7300 : Safe .white (position 0x70000000000000000000000040000c0c60600606000000500000000000010000 .white)) : Safe .white (position 0x70000000000000040000c0c60600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,6),(5,5),none⟩,some (position 0x70000040000c0c60600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(7,5),none⟩,some (position 0x7000000040000c0c60600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(7,6),none⟩,some (position 0x700000000000000040000c0c60600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(5,7),none⟩,some (position 0x700000000000000000000040000c0c60600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(6,7),none⟩,some (position 0x7000000000000000000000040000c0c60600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(7,7),none⟩,some (position 0x70000000000000000000000040000c0c60600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7199 (.cons h7294 (.cons h7296 (.cons h7280 (.cons h7298 (.cons h7300 .nil))))))

theorem step7302 (h7301 : Safe .white (position 0x70000000000000040000c0c60600606000000500000000000010000 .black)) : Safe .white (position 0x70000000000000040000c0c60600606000000000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x70000000000000040000c0c60600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7301 .nil)

theorem step7303 (h7201 : Safe .white (position 0x40700c0c60600606000000000000500000010000 .white)) (h7286 : Safe .white (position 0x7000040000c0c60600606000000000000500000010000 .white)) (h7282 : Safe .white (position 0x700000000000040000c0c60600606000000000000500000010000 .white)) (h7302 : Safe .white (position 0x70000000000000040000c0c60600606000000000000500000010000 .white)) : Safe .white (position 0x70000040000c0c60600606000000000000500000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(5,4),none⟩,some (position 0x40700c0c60600606000000000000500000010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x7000040000c0c60600606000000000000500000010000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x700000000000040000c0c60600606000000000000500000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x70000000000000040000c0c60600606000000000000500000010000 .white)⟩]) (by decide) (.cons h7201 (.cons h7286 (.cons h7282 (.cons h7302 .nil))))

theorem step7304 (h7303 : Safe .white (position 0x70000040000c0c60600606000000000000500000010000 .black)) : Safe .white (position 0x700000c0000c0c60600606000000000004500000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x70000040000c0c60600606000000000000500000010000 .black)⟩]) (by decide) (.cons h7303 .nil)

theorem step7305  : Safe .white (position 0xc0060600606000000500700000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7306  : Safe .white (position 0xc0060600606000700500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7307  : Safe .white (position 0xc0060600606070000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7308  : Safe .white (position 0xc0060670606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7309  : Safe .white (position 0xc0060700606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7310 (h7305 : Safe .white (position 0xc0060600606000000500700000000010000 .white)) (h7306 : Safe .white (position 0xc0060600606000700500000000000010000 .white)) (h7307 : Safe .white (position 0xc0060600606070000500000000000010000 .white)) (h7308 : Safe .white (position 0xc0060670606000000500000000000010000 .white)) (h7309 : Safe .white (position 0xc0060700606000000500000000000010000 .white)) (h7287 : Safe .white (position 0xc0067600606000000500000000000010000 .white)) : Safe .white (position 0xc0060600606007000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,2),(6,1),none⟩,some (position 0xc0060600606000000500700000000010000 .white)⟩, ⟨⟨(5,2),(4,2),none⟩,some (position 0xc0060600606000700500000000000010000 .white)⟩, ⟨⟨(5,2),(6,2),none⟩,some (position 0xc0060600606070000500000000000010000 .white)⟩, ⟨⟨(5,2),(4,3),none⟩,some (position 0xc0060670606000000500000000000010000 .white)⟩, ⟨⟨(5,2),(5,3),none⟩,some (position 0xc0060700606000000500000000000010000 .white)⟩, ⟨⟨(5,2),(6,3),none⟩,some (position 0xc0067600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7305 (.cons h7306 (.cons h7307 (.cons h7308 (.cons h7309 (.cons h7287 .nil))))))

theorem step7311 (h7310 : Safe .white (position 0xc0060600606007000500000000000010000 .black)) : Safe .white (position 0xc0560600606007000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0xc0060600606007000500000000000010000 .black)⟩]) (by decide) (.cons h7310 .nil)

theorem step7312  : Safe .white (position 0xc0060600606000000507000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7313  : Safe .white (position 0xc0060600606007000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7314  : Safe .white (position 0xc0060600606700000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7315 (h7305 : Safe .white (position 0xc0060600606000000500700000000010000 .white)) (h7312 : Safe .white (position 0xc0060600606000000507000000000010000 .white)) (h7313 : Safe .white (position 0xc0060600606007000500000000000010000 .white)) (h7314 : Safe .white (position 0xc0060600606700000500000000000010000 .white)) (h7309 : Safe .white (position 0xc0060700606000000500000000000010000 .white)) (h7287 : Safe .white (position 0xc0067600606000000500000000000010000 .white)) (h7288 : Safe .white (position 0xc0070600606000000500000000000010000 .white)) : Safe .white (position 0xc0060600606070000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0xc0060600606000000500700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0xc0060600606000000507000000000010000 .white)⟩, ⟨⟨(6,2),(5,2),none⟩,some (position 0xc0060600606007000500000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0xc0060600606700000500000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc0060700606000000500000000000010000 .white)⟩, ⟨⟨(6,2),(6,3),none⟩,some (position 0xc0067600606000000500000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc0070600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7305 (.cons h7312 (.cons h7313 (.cons h7314 (.cons h7309 (.cons h7287 (.cons h7288 .nil)))))))

theorem step7316 (h7315 : Safe .white (position 0xc0060600606070000500000000000010000 .black)) : Safe .white (position 0xc0560600606070000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0xc0060600606070000500000000000010000 .black)⟩]) (by decide) (.cons h7315 .nil)

theorem step7317 (h7305 : Safe .white (position 0xc0060600606000000500700000000010000 .white)) (h7312 : Safe .white (position 0xc0060600606000000507000000000010000 .white)) (h7307 : Safe .white (position 0xc0060600606070000500000000000010000 .white)) (h7287 : Safe .white (position 0xc0067600606000000500000000000010000 .white)) (h7288 : Safe .white (position 0xc0070600606000000500000000000010000 .white)) : Safe .white (position 0xc0060600606700000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0xc0060600606000000500700000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0xc0060600606000000507000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0xc0060600606070000500000000000010000 .white)⟩, ⟨⟨(7,2),(6,3),none⟩,some (position 0xc0067600606000000500000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0xc0070600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7305 (.cons h7312 (.cons h7307 (.cons h7287 (.cons h7288 .nil)))))

theorem step7318 (h7317 : Safe .white (position 0xc0060600606700000500000000000010000 .black)) : Safe .white (position 0xc0560600606700000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0xc0060600606700000500000000000010000 .black)⟩]) (by decide) (.cons h7317 .nil)

theorem step7319  : Safe .white (position 0xc0060000606000700500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7320  : Safe .white (position 0xc0060000606007000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7321  : Safe .white (position 0xc0060000606070000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7322  : Safe .white (position 0xc0060070606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7323  : Safe .white (position 0xc0067000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7324  : Safe .white (position 0x70c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7325  : Safe .white (position 0x700c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7326 (h7319 : Safe .white (position 0xc0060000606000700500000000000010000 .white)) (h7320 : Safe .white (position 0xc0060000606007000500000000000010000 .white)) (h7321 : Safe .white (position 0xc0060000606070000500000000000010000 .white)) (h7322 : Safe .white (position 0xc0060070606000000500000000000010000 .white)) (h7323 : Safe .white (position 0xc0067000606000000500000000000010000 .white)) (h7324 : Safe .white (position 0x70c0060000606000000500000000000010000 .white)) (h7325 : Safe .white (position 0x700c0060000606000000500000000000010000 .white)) : Safe .white (position 0xc0060700606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc0060000606000700500000000000010000 .white)⟩, ⟨⟨(5,3),(5,2),none⟩,some (position 0xc0060000606007000500000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc0060000606070000500000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc0060070606000000500000000000010000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0xc0067000606000000500000000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x70c0060000606000000500000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x700c0060000606000000500000000000010000 .white)⟩]) (by decide) (.cons h7319 (.cons h7320 (.cons h7321 (.cons h7322 (.cons h7323 (.cons h7324 (.cons h7325 .nil)))))))

theorem step7327 (h7326 : Safe .white (position 0xc0060700606000000500000000000010000 .black)) : Safe .white (position 0xc0560700606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0xc0060700606000000500000000000010000 .black)⟩]) (by decide) (.cons h7326 .nil)

theorem step7328  : Safe .white (position 0xc0000600606070000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7329  : Safe .white (position 0xc0000600606700000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7330  : Safe .white (position 0xc0007600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7331  : Safe .white (position 0x70000c0000600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7332 (h7328 : Safe .white (position 0xc0000600606070000500000000000010000 .white)) (h7329 : Safe .white (position 0xc0000600606700000500000000000010000 .white)) (h7330 : Safe .white (position 0xc0007600606000000500000000000010000 .white)) (h7331 : Safe .white (position 0x70000c0000600606000000500000000000010000 .white)) : Safe .white (position 0xc0070600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0xc0000600606070000500000000000010000 .white)⟩, ⟨⟨(7,3),(7,2),none⟩,some (position 0xc0000600606700000500000000000010000 .white)⟩, ⟨⟨(7,3),(6,3),none⟩,some (position 0xc0007600606000000500000000000010000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x70000c0000600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7328 (.cons h7329 (.cons h7330 (.cons h7331 .nil))))

theorem step7333 (h7332 : Safe .white (position 0xc0070600606000000500000000000010000 .black)) : Safe .white (position 0xc0570600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0xc0070600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7332 .nil)

theorem step7334  : Safe .white (position 0x7000000000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7335  : Safe .white (position 0x70000000000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7336 (h7308 : Safe .white (position 0xc0060670606000000500000000000010000 .white)) (h7309 : Safe .white (position 0xc0060700606000000500000000000010000 .white)) (h7287 : Safe .white (position 0xc0067600606000000500000000000010000 .white)) (h7334 : Safe .white (position 0x7000000000c0060600606000000500000000000010000 .white)) (h7335 : Safe .white (position 0x70000000000c0060600606000000500000000000010000 .white)) (h7289 : Safe .white (position 0x700000000000c0060600606000000500000000000010000 .white)) : Safe .white (position 0x700c0060600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc0060670606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc0060700606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0xc0067600606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x700000000000c0060600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7308 (.cons h7309 (.cons h7287 (.cons h7334 (.cons h7335 (.cons h7289 .nil))))))

theorem step7337 (h7336 : Safe .white (position 0x700c0060600606000000500000000000010000 .black)) : Safe .white (position 0x700c0560600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x700c0060600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7336 .nil)

theorem step7338 (h7311 : Safe .white (position 0xc0560600606007000000000000000010000 .white)) (h7316 : Safe .white (position 0xc0560600606070000000000000000010000 .white)) (h7318 : Safe .white (position 0xc0560600606700000000000000000010000 .white)) (h7327 : Safe .white (position 0xc0560700606000000000000000000010000 .white)) (h7333 : Safe .white (position 0xc0570600606000000000000000000010000 .white)) (h7337 : Safe .white (position 0x700c0560600606000000000000000000010000 .white)) (h7292 : Safe .white (position 0x70000c0560600606000000000000000000010000 .white)) : Safe .white (position 0xc0567600606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(5,2),none⟩,some (position 0xc0560600606007000000000000000010000 .white)⟩, ⟨⟨(6,3),(6,2),none⟩,some (position 0xc0560600606070000000000000000010000 .white)⟩, ⟨⟨(6,3),(7,2),none⟩,some (position 0xc0560600606700000000000000000010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc0560700606000000000000000000010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc0570600606000000000000000000010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x700c0560600606000000000000000000010000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x70000c0560600606000000000000000000010000 .white)⟩]) (by decide) (.cons h7311 (.cons h7316 (.cons h7318 (.cons h7327 (.cons h7333 (.cons h7337 (.cons h7292 .nil)))))))

theorem step7339 (h7338 : Safe .white (position 0xc0567600606000000000000000000010000 .black)) : Safe .white (position 0xc0c67600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0xc0567600606000000000000000000010000 .black)⟩]) (by decide) (.cons h7338 .nil)

theorem step7340  : Safe .white (position 0xc0000600606000000500700000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7341  : Safe .white (position 0xc0000600606000000507000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7342  : Safe .white (position 0xc0000600606007000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7343 (h7340 : Safe .white (position 0xc0000600606000000500700000000010000 .white)) (h7341 : Safe .white (position 0xc0000600606000000507000000000010000 .white)) (h7342 : Safe .white (position 0xc0000600606007000500000000000010000 .white)) (h7329 : Safe .white (position 0xc0000600606700000500000000000010000 .white)) (h7081 : Safe .white (position 0xc0000700606000000500000000000010000 .white)) (h7330 : Safe .white (position 0xc0007600606000000500000000000010000 .white)) (h7288 : Safe .white (position 0xc0070600606000000500000000000010000 .white)) : Safe .white (position 0xc0000600606070000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0xc0000600606000000500700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0xc0000600606000000507000000000010000 .white)⟩, ⟨⟨(6,2),(5,2),none⟩,some (position 0xc0000600606007000500000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0xc0000600606700000500000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc0000700606000000500000000000010000 .white)⟩, ⟨⟨(6,2),(6,3),none⟩,some (position 0xc0007600606000000500000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc0070600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7340 (.cons h7341 (.cons h7342 (.cons h7329 (.cons h7081 (.cons h7330 (.cons h7288 .nil)))))))

theorem step7344 (h7343 : Safe .white (position 0xc0000600606070000500000000000010000 .black)) : Safe .white (position 0xc0500600606070000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0xc0000600606070000500000000000010000 .black)⟩]) (by decide) (.cons h7343 .nil)

theorem step7345 (h7340 : Safe .white (position 0xc0000600606000000500700000000010000 .white)) (h7341 : Safe .white (position 0xc0000600606000000507000000000010000 .white)) (h7328 : Safe .white (position 0xc0000600606070000500000000000010000 .white)) (h7330 : Safe .white (position 0xc0007600606000000500000000000010000 .white)) (h7288 : Safe .white (position 0xc0070600606000000500000000000010000 .white)) : Safe .white (position 0xc0000600606700000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0xc0000600606000000500700000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0xc0000600606000000507000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0xc0000600606070000500000000000010000 .white)⟩, ⟨⟨(7,2),(6,3),none⟩,some (position 0xc0007600606000000500000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0xc0070600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7340 (.cons h7341 (.cons h7328 (.cons h7330 (.cons h7288 .nil)))))

theorem step7346 (h7345 : Safe .white (position 0xc0000600606700000500000000000010000 .black)) : Safe .white (position 0xc0500600606700000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0xc0000600606700000500000000000010000 .black)⟩]) (by decide) (.cons h7345 .nil)

theorem step7347  : Safe .white (position 0x700c0000600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7348 (h7342 : Safe .white (position 0xc0000600606007000500000000000010000 .white)) (h7328 : Safe .white (position 0xc0000600606070000500000000000010000 .white)) (h7329 : Safe .white (position 0xc0000600606700000500000000000010000 .white)) (h7081 : Safe .white (position 0xc0000700606000000500000000000010000 .white)) (h7288 : Safe .white (position 0xc0070600606000000500000000000010000 .white)) (h7347 : Safe .white (position 0x700c0000600606000000500000000000010000 .white)) (h7331 : Safe .white (position 0x70000c0000600606000000500000000000010000 .white)) : Safe .white (position 0xc0007600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(5,2),none⟩,some (position 0xc0000600606007000500000000000010000 .white)⟩, ⟨⟨(6,3),(6,2),none⟩,some (position 0xc0000600606070000500000000000010000 .white)⟩, ⟨⟨(6,3),(7,2),none⟩,some (position 0xc0000600606700000500000000000010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc0000700606000000500000000000010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc0070600606000000500000000000010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x700c0000600606000000500000000000010000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x70000c0000600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7342 (.cons h7328 (.cons h7329 (.cons h7081 (.cons h7288 (.cons h7347 (.cons h7331 .nil)))))))

theorem step7349 (h7348 : Safe .white (position 0xc0007600606000000500000000000010000 .black)) : Safe .white (position 0xc0507600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0xc0007600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7348 .nil)

theorem step7350  : Safe .white (position 0x700000000000c0000600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7351  : Safe .white (position 0x7000000000000c0000600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7352 (h7330 : Safe .white (position 0xc0007600606000000500000000000010000 .white)) (h7288 : Safe .white (position 0xc0070600606000000500000000000010000 .white)) (h7350 : Safe .white (position 0x700000000000c0000600606000000500000000000010000 .white)) (h7351 : Safe .white (position 0x7000000000000c0000600606000000500000000000010000 .white)) : Safe .white (position 0x70000c0000600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0xc0007600606000000500000000000010000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0xc0070600606000000500000000000010000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x700000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x7000000000000c0000600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7330 (.cons h7288 (.cons h7350 (.cons h7351 .nil))))

theorem step7353 (h7352 : Safe .white (position 0x70000c0000600606000000500000000000010000 .black)) : Safe .white (position 0x70000c0500600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x70000c0000600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7352 .nil)

theorem step7354 (h7344 : Safe .white (position 0xc0500600606070000000000000000010000 .white)) (h7346 : Safe .white (position 0xc0500600606700000000000000000010000 .white)) (h7349 : Safe .white (position 0xc0507600606000000000000000000010000 .white)) (h7353 : Safe .white (position 0x70000c0500600606000000000000000000010000 .white)) : Safe .white (position 0xc0570600606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0xc0500600606070000000000000000010000 .white)⟩, ⟨⟨(7,3),(7,2),none⟩,some (position 0xc0500600606700000000000000000010000 .white)⟩, ⟨⟨(7,3),(6,3),none⟩,some (position 0xc0507600606000000000000000000010000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x70000c0500600606000000000000000000010000 .white)⟩]) (by decide) (.cons h7344 (.cons h7346 (.cons h7349 (.cons h7353 .nil))))

theorem step7355 (h7354 : Safe .white (position 0xc0570600606000000000000000000010000 .black)) : Safe .white (position 0xc0c70600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0xc0570600606000000000000000000010000 .black)⟩]) (by decide) (.cons h7354 .nil)

theorem step7356  : Safe .white (position 0x700c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7357  : Safe .white (position 0x700000000000000000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7358  : Safe .white (position 0x7000000000000000000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7359  : Safe .white (position 0x70000000000000000000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7360 (h7356 : Safe .white (position 0x700c0060600606000000500000000000010000 .white)) (h7334 : Safe .white (position 0x7000000000c0060600606000000500000000000010000 .white)) (h7289 : Safe .white (position 0x700000000000c0060600606000000500000000000010000 .white)) (h7357 : Safe .white (position 0x700000000000000000c0060600606000000500000000000010000 .white)) (h7358 : Safe .white (position 0x7000000000000000000c0060600606000000500000000000010000 .white)) (h7359 : Safe .white (position 0x70000000000000000000c0060600606000000500000000000010000 .white)) : Safe .white (position 0x70000000000c0060600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(5,4),none⟩,some (position 0x700c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x7000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,5),(6,5),none⟩,some (position 0x700000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x700000000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x7000000000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x70000000000000000000c0060600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7356 (.cons h7334 (.cons h7289 (.cons h7357 (.cons h7358 (.cons h7359 .nil))))))

theorem step7361 (h7360 : Safe .white (position 0x70000000000c0060600606000000500000000000010000 .black)) : Safe .white (position 0x70000000000c0560600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x70000000000c0060600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7360 .nil)

theorem step7362  : Safe .white (position 0x700000000000000000000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7363 (h7258 : Safe .white (position 0x70000c0060600606000000500000000000010000 .white)) (h7289 : Safe .white (position 0x700000000000c0060600606000000500000000000010000 .white)) (h7359 : Safe .white (position 0x70000000000000000000c0060600606000000500000000000010000 .white)) (h7362 : Safe .white (position 0x700000000000000000000c0060600606000000500000000000010000 .white)) : Safe .white (position 0x7000000000000c0060600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,5),(7,4),none⟩,some (position 0x70000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(7,5),(6,5),none⟩,some (position 0x700000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(7,5),(6,6),none⟩,some (position 0x70000000000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x700000000000000000000c0060600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7258 (.cons h7289 (.cons h7359 (.cons h7362 .nil))))

theorem step7364 (h7363 : Safe .white (position 0x7000000000000c0060600606000000500000000000010000 .black)) : Safe .white (position 0x7000000000000c0560600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x7000000000000c0060600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7363 .nil)

theorem step7365  : Safe .white (position 0x70000000000000000000000000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7366  : Safe .white (position 0x700000000000000000000000000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7367  : Safe .white (position 0x7000000000000000000000000000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7368 (h7334 : Safe .white (position 0x7000000000c0060600606000000500000000000010000 .white)) (h7335 : Safe .white (position 0x70000000000c0060600606000000500000000000010000 .white)) (h7289 : Safe .white (position 0x700000000000c0060600606000000500000000000010000 .white)) (h7357 : Safe .white (position 0x700000000000000000c0060600606000000500000000000010000 .white)) (h7359 : Safe .white (position 0x70000000000000000000c0060600606000000500000000000010000 .white)) (h7365 : Safe .white (position 0x70000000000000000000000000c0060600606000000500000000000010000 .white)) (h7366 : Safe .white (position 0x700000000000000000000000000c0060600606000000500000000000010000 .white)) (h7367 : Safe .white (position 0x7000000000000000000000000000c0060600606000000500000000000010000 .white)) : Safe .white (position 0x7000000000000000000c0060600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,6),(4,5),none⟩,some (position 0x7000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,6),(5,5),none⟩,some (position 0x70000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,6),(6,5),none⟩,some (position 0x700000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,6),(4,6),none⟩,some (position 0x700000000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,6),(6,6),none⟩,some (position 0x70000000000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,6),(4,7),none⟩,some (position 0x70000000000000000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,6),(5,7),none⟩,some (position 0x700000000000000000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,6),(6,7),none⟩,some (position 0x7000000000000000000000000000c0060600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7334 (.cons h7335 (.cons h7289 (.cons h7357 (.cons h7359 (.cons h7365 (.cons h7366 (.cons h7367 .nil))))))))

theorem step7369 (h7368 : Safe .white (position 0x7000000000000000000c0060600606000000500000000000010000 .black)) : Safe .white (position 0x7000000000000000000c0560600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x7000000000000000000c0060600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7368 .nil)

theorem step7370  : Safe .white (position 0x70000000000000000000000000000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7371 (h7335 : Safe .white (position 0x70000000000c0060600606000000500000000000010000 .white)) (h7289 : Safe .white (position 0x700000000000c0060600606000000500000000000010000 .white)) (h7290 : Safe .white (position 0x7000000000000c0060600606000000500000000000010000 .white)) (h7358 : Safe .white (position 0x7000000000000000000c0060600606000000500000000000010000 .white)) (h7362 : Safe .white (position 0x700000000000000000000c0060600606000000500000000000010000 .white)) (h7366 : Safe .white (position 0x700000000000000000000000000c0060600606000000500000000000010000 .white)) (h7367 : Safe .white (position 0x7000000000000000000000000000c0060600606000000500000000000010000 .white)) (h7370 : Safe .white (position 0x70000000000000000000000000000c0060600606000000500000000000010000 .white)) : Safe .white (position 0x70000000000000000000c0060600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,6),(5,5),none⟩,some (position 0x70000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(6,5),none⟩,some (position 0x700000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(7,5),none⟩,some (position 0x7000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(5,6),none⟩,some (position 0x7000000000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(7,6),none⟩,some (position 0x700000000000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(5,7),none⟩,some (position 0x700000000000000000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(6,7),none⟩,some (position 0x7000000000000000000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(7,7),none⟩,some (position 0x70000000000000000000000000000c0060600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7335 (.cons h7289 (.cons h7290 (.cons h7358 (.cons h7362 (.cons h7366 (.cons h7367 (.cons h7370 .nil))))))))

theorem step7372 (h7371 : Safe .white (position 0x70000000000000000000c0060600606000000500000000000010000 .black)) : Safe .white (position 0x70000000000000000000c0560600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x70000000000000000000c0060600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7371 .nil)

theorem step7373 (h7289 : Safe .white (position 0x700000000000c0060600606000000500000000000010000 .white)) (h7290 : Safe .white (position 0x7000000000000c0060600606000000500000000000010000 .white)) (h7359 : Safe .white (position 0x70000000000000000000c0060600606000000500000000000010000 .white)) (h7367 : Safe .white (position 0x7000000000000000000000000000c0060600606000000500000000000010000 .white)) (h7370 : Safe .white (position 0x70000000000000000000000000000c0060600606000000500000000000010000 .white)) : Safe .white (position 0x700000000000000000000c0060600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,6),(6,5),none⟩,some (position 0x700000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(7,6),(7,5),none⟩,some (position 0x7000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(7,6),(6,6),none⟩,some (position 0x70000000000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(7,6),(6,7),none⟩,some (position 0x7000000000000000000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(7,6),(7,7),none⟩,some (position 0x70000000000000000000000000000c0060600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7289 (.cons h7290 (.cons h7359 (.cons h7367 (.cons h7370 .nil)))))

theorem step7374 (h7373 : Safe .white (position 0x700000000000000000000c0060600606000000500000000000010000 .black)) : Safe .white (position 0x700000000000000000000c0560600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x700000000000000000000c0060600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7373 .nil)

theorem step7375 (h7337 : Safe .white (position 0x700c0560600606000000000000000000010000 .white)) (h7292 : Safe .white (position 0x70000c0560600606000000000000000000010000 .white)) (h7361 : Safe .white (position 0x70000000000c0560600606000000000000000000010000 .white)) (h7364 : Safe .white (position 0x7000000000000c0560600606000000000000000000010000 .white)) (h7369 : Safe .white (position 0x7000000000000000000c0560600606000000000000000000010000 .white)) (h7372 : Safe .white (position 0x70000000000000000000c0560600606000000000000000000010000 .white)) (h7374 : Safe .white (position 0x700000000000000000000c0560600606000000000000000000010000 .white)) : Safe .white (position 0x700000000000c0560600606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x700c0560600606000000000000000000010000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x70000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x70000000000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x7000000000000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x7000000000000000000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x70000000000000000000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x700000000000000000000c0560600606000000000000000000010000 .white)⟩]) (by decide) (.cons h7337 (.cons h7292 (.cons h7361 (.cons h7364 (.cons h7369 (.cons h7372 (.cons h7374 .nil)))))))

theorem step7376 (h7375 : Safe .white (position 0x700000000000c0560600606000000000000000000010000 .black)) : Safe .white (position 0x700000000000c0c60600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x700000000000c0560600606000000000000000000010000 .black)⟩]) (by decide) (.cons h7375 .nil)

theorem step7377 (h7356 : Safe .white (position 0x700c0060600606000000500000000000010000 .white)) (h7258 : Safe .white (position 0x70000c0060600606000000500000000000010000 .white)) (h7335 : Safe .white (position 0x70000000000c0060600606000000500000000000010000 .white)) (h7290 : Safe .white (position 0x7000000000000c0060600606000000500000000000010000 .white)) (h7358 : Safe .white (position 0x7000000000000000000c0060600606000000500000000000010000 .white)) (h7359 : Safe .white (position 0x70000000000000000000c0060600606000000500000000000010000 .white)) (h7362 : Safe .white (position 0x700000000000000000000c0060600606000000500000000000010000 .white)) : Safe .white (position 0x700000000000c0060600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x700c0060600606000000500000000000010000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x70000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x70000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x7000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x7000000000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x70000000000000000000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x700000000000000000000c0060600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7356 (.cons h7258 (.cons h7335 (.cons h7290 (.cons h7358 (.cons h7359 (.cons h7362 .nil)))))))

theorem step7378 (h7377 : Safe .white (position 0x700000000000c0060600606000000500000000000010000 .black)) : Safe .white (position 0x700000000000c0560600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x700000000000c0060600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7377 .nil)

theorem step7379 (h7292 : Safe .white (position 0x70000c0560600606000000000000000000010000 .white)) (h7378 : Safe .white (position 0x700000000000c0560600606000000000000000000010000 .white)) (h7372 : Safe .white (position 0x70000000000000000000c0560600606000000000000000000010000 .white)) (h7374 : Safe .white (position 0x700000000000000000000c0560600606000000000000000000010000 .white)) : Safe .white (position 0x7000000000000c0560600606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,5),(7,4),none⟩,some (position 0x70000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(7,5),(6,5),none⟩,some (position 0x700000000000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(7,5),(6,6),none⟩,some (position 0x70000000000000000000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x700000000000000000000c0560600606000000000000000000010000 .white)⟩]) (by decide) (.cons h7292 (.cons h7378 (.cons h7372 (.cons h7374 .nil))))

theorem step7380 (h7379 : Safe .white (position 0x7000000000000c0560600606000000000000000000010000 .black)) : Safe .white (position 0x7000000000000c0c60600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x7000000000000c0560600606000000000000000000010000 .black)⟩]) (by decide) (.cons h7379 .nil)

theorem step7381 (h7339 : Safe .white (position 0xc0c67600606000000500000000000010000 .white)) (h7355 : Safe .white (position 0xc0c70600606000000500000000000010000 .white)) (h7376 : Safe .white (position 0x700000000000c0c60600606000000500000000000010000 .white)) (h7380 : Safe .white (position 0x7000000000000c0c60600606000000500000000000010000 .white)) : Safe .white (position 0x70000c0c60600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0xc0c67600606000000500000000000010000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0xc0c70600606000000500000000000010000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x700000000000c0c60600606000000500000000000010000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x7000000000000c0c60600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7339 (.cons h7355 (.cons h7376 (.cons h7380 .nil))))

theorem step7382 (h7381 : Safe .white (position 0x70000c0c60600606000000500000000000010000 .black)) : Safe .white (position 0x70000c0c60600606000000000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x70000c0c60600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7381 .nil)

theorem step7383 (h7313 : Safe .white (position 0xc0060600606007000500000000000010000 .white)) (h7307 : Safe .white (position 0xc0060600606070000500000000000010000 .white)) (h7314 : Safe .white (position 0xc0060600606700000500000000000010000 .white)) (h7309 : Safe .white (position 0xc0060700606000000500000000000010000 .white)) (h7288 : Safe .white (position 0xc0070600606000000500000000000010000 .white)) (h7356 : Safe .white (position 0x700c0060600606000000500000000000010000 .white)) (h7258 : Safe .white (position 0x70000c0060600606000000500000000000010000 .white)) : Safe .white (position 0xc0067600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(5,2),none⟩,some (position 0xc0060600606007000500000000000010000 .white)⟩, ⟨⟨(6,3),(6,2),none⟩,some (position 0xc0060600606070000500000000000010000 .white)⟩, ⟨⟨(6,3),(7,2),none⟩,some (position 0xc0060600606700000500000000000010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc0060700606000000500000000000010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc0070600606000000500000000000010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x700c0060600606000000500000000000010000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x70000c0060600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7313 (.cons h7307 (.cons h7314 (.cons h7309 (.cons h7288 (.cons h7356 (.cons h7258 .nil)))))))

theorem step7384 (h7383 : Safe .white (position 0xc0067600606000000500000000000010000 .black)) : Safe .white (position 0xc0567600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0xc0067600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7383 .nil)

theorem step7385 (h7384 : Safe .white (position 0xc0567600606000000000000000000010000 .white)) (h7333 : Safe .white (position 0xc0570600606000000000000000000010000 .white)) (h7378 : Safe .white (position 0x700000000000c0560600606000000000000000000010000 .white)) (h7364 : Safe .white (position 0x7000000000000c0560600606000000000000000000010000 .white)) : Safe .white (position 0x70000c0560600606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0xc0567600606000000000000000000010000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0xc0570600606000000000000000000010000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x700000000000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x7000000000000c0560600606000000000000000000010000 .white)⟩]) (by decide) (.cons h7384 (.cons h7333 (.cons h7378 (.cons h7364 .nil))))

theorem step7386 (h7385 : Safe .white (position 0x70000c0560600606000000000000000000010000 .black)) : Safe .white (position 0x70000c0c60600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x70000c0560600606000000000000000000010000 .black)⟩]) (by decide) (.cons h7385 .nil)

theorem step7387 (h7386 : Safe .white (position 0x70000c0c60600606000000500000000000010000 .white)) (h7268 : Safe .white (position 0x70000000000000040000c0c60600606000000500000000000010000 .white)) (h7296 : Safe .white (position 0x700000000000000040000c0c60600606000000500000000000010000 .white)) : Safe .white (position 0x7000000040000c0c60600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,5),(7,4),none⟩,some (position 0x70000c0c60600606000000500000000000010000 .white)⟩, ⟨⟨(7,5),(6,6),none⟩,some (position 0x70000000000000040000c0c60600606000000500000000000010000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x700000000000000040000c0c60600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7386 (.cons h7268 (.cons h7296 .nil)))

theorem step7388 (h7387 : Safe .white (position 0x7000000040000c0c60600606000000500000000000010000 .black)) : Safe .white (position 0x7000000040000c0c60600606000000000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x7000000040000c0c60600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7387 .nil)

theorem step7389 (h7294 : Safe .white (position 0x7000000040000c0c60600606000000500000000000010000 .white)) (h7268 : Safe .white (position 0x70000000000000040000c0c60600606000000500000000000010000 .white)) (h7298 : Safe .white (position 0x7000000000000000000000040000c0c60600606000000500000000000010000 .white)) (h7300 : Safe .white (position 0x70000000000000000000000040000c0c60600606000000500000000000010000 .white)) : Safe .white (position 0x700000000000000040000c0c60600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,6),(7,5),none⟩,some (position 0x7000000040000c0c60600606000000500000000000010000 .white)⟩, ⟨⟨(7,6),(6,6),none⟩,some (position 0x70000000000000040000c0c60600606000000500000000000010000 .white)⟩, ⟨⟨(7,6),(6,7),none⟩,some (position 0x7000000000000000000000040000c0c60600606000000500000000000010000 .white)⟩, ⟨⟨(7,6),(7,7),none⟩,some (position 0x70000000000000000000000040000c0c60600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7294 (.cons h7268 (.cons h7298 (.cons h7300 .nil))))

theorem step7390 (h7389 : Safe .white (position 0x700000000000000040000c0c60600606000000500000000000010000 .black)) : Safe .white (position 0x700000000000000040000c0c60600606000000000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x700000000000000040000c0c60600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7389 .nil)

theorem step7391 (h7201 : Safe .white (position 0x40700c0c60600606000000000000500000010000 .white)) (h7382 : Safe .white (position 0x70000c0c60600606000000000000500000010000 .white)) (h7270 : Safe .white (position 0x70000040000c0c60600606000000000000500000010000 .white)) (h7388 : Safe .white (position 0x7000000040000c0c60600606000000000000500000010000 .white)) (h7302 : Safe .white (position 0x70000000000000040000c0c60600606000000000000500000010000 .white)) (h7390 : Safe .white (position 0x700000000000000040000c0c60600606000000000000500000010000 .white)) : Safe .white (position 0x700000040000c0c60600606000000000000500000010000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x40700c0c60600606000000000000500000010000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x70000c0c60600606000000000000500000010000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x70000040000c0c60600606000000000000500000010000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x7000000040000c0c60600606000000000000500000010000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x70000000000000040000c0c60600606000000000000500000010000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x700000000000000040000c0c60600606000000000000500000010000 .white)⟩]) (by decide) (.cons h7201 (.cons h7382 (.cons h7270 (.cons h7388 (.cons h7302 (.cons h7390 .nil))))))

theorem step7392 (h7391 : Safe .white (position 0x700000040000c0c60600606000000000000500000010000 .black)) : Safe .white (position 0x7000000c0000c0c60600606000000000004500000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x700000040000c0c60600606000000000000500000010000 .black)⟩]) (by decide) (.cons h7391 .nil)

theorem step7393 (h7024 : Safe .white (position 0xc0000c0c60700606000000000004500000010000 .white)) (h7284 : Safe .white (position 0x70000c0000c0c60600606000000000004500000010000 .white)) (h7304 : Safe .white (position 0x700000c0000c0c60600606000000000004500000010000 .white)) (h7392 : Safe .white (position 0x7000000c0000c0c60600606000000000004500000010000 .white)) : Safe .white (position 0xc0700c0c60600606000000000004500000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(5,3),none⟩,some (position 0xc0000c0c60700606000000000004500000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c0000c0c60600606000000000004500000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c0000c0c60600606000000000004500000010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c0000c0c60600606000000000004500000010000 .white)⟩]) (by decide) (.cons h7024 (.cons h7284 (.cons h7304 (.cons h7392 .nil))))

theorem step7394 (h7393 : Safe .white (position 0xc0700c0c60600606000000000004500000010000 .black)) : Safe .white (position 0xc0700c0c60600606005000000004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0700c0c60600606000000000004500000010000 .black)⟩]) (by decide) (.cons h7393 .nil)

theorem step7395 (h7026 : Safe .white (position 0xc0000c0c60600606005700000004000000010000 .white)) (h7165 : Safe .white (position 0xc0000c0c60700606005000000004000000010000 .white)) (h7394 : Safe .white (position 0xc0700c0c60600606005000000004000000010000 .white)) : Safe .white (position 0xc0000c0c60670606005000000004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0xc0000c0c60600606005700000004000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0xc0000c0c60700606005000000004000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0xc0700c0c60600606005000000004000000010000 .white)⟩]) (by decide) (.cons h7026 (.cons h7165 (.cons h7394 .nil)))

theorem step7396 (h7395 : Safe .white (position 0xc0000c0c60670606005000000004000000010000 .black)) : Safe .white (position 0xc0000c0c60670606000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(5,2),none⟩,some (position 0xc0000c0c60670606005000000004000000010000 .black)⟩]) (by decide) (.cons h7395 .nil)

theorem step7397  : Safe .white (position 0x40000c0060000606000000500000000000010070 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7398  : Safe .white (position 0x40000c0060000606000000500000000700010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7399  : Safe .white (position 0x40000c0060000606000000500000007000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7400 (h7397 : Safe .white (position 0x40000c0060000606000000500000000000010070 .white)) (h7398 : Safe .white (position 0x40000c0060000606000000500000000700010000 .white)) (h7399 : Safe .white (position 0x40000c0060000606000000500000007000010000 .white)) : Safe .white (position 0x40000c0060000606000000500000000000010007 .black) :=
  node_sound (es := [⟨⟨(0,0),(1,0),none⟩,some (position 0x40000c0060000606000000500000000000010070 .white)⟩, ⟨⟨(0,0),(0,1),none⟩,some (position 0x40000c0060000606000000500000000700010000 .white)⟩, ⟨⟨(0,0),(1,1),none⟩,some (position 0x40000c0060000606000000500000007000010000 .white)⟩]) (by decide) (.cons h7397 (.cons h7398 (.cons h7399 .nil)))

theorem step7401 (h7400 : Safe .white (position 0x40000c0060000606000000500000000000010007 .black)) : Safe .white (position 0x40000c0560000606000000000000000000010007 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060000606000000500000000000010007 .black)⟩]) (by decide) (.cons h7400 .nil)

theorem step7402 (h7398 : Safe .white (position 0x40000c0060000606000000500000000700010000 .white)) (h7399 : Safe .white (position 0x40000c0060000606000000500000007000010000 .white)) (h7027 : Safe .white (position 0x40000c0060000606000000500000070000010000 .white)) : Safe .white (position 0x40000c0060000606000000500000000000010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,1),none⟩,some (position 0x40000c0060000606000000500000000700010000 .white)⟩, ⟨⟨(1,0),(1,1),none⟩,some (position 0x40000c0060000606000000500000007000010000 .white)⟩, ⟨⟨(1,0),(2,1),none⟩,some (position 0x40000c0060000606000000500000070000010000 .white)⟩]) (by decide) (.cons h7398 (.cons h7399 (.cons h7027 .nil)))

theorem step7403 (h7402 : Safe .white (position 0x40000c0060000606000000500000000000010070 .black)) : Safe .white (position 0x40000c0560000606000000000000000000010070 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060000606000000500000000000010070 .black)⟩]) (by decide) (.cons h7402 .nil)

theorem step7404 (h7397 : Safe .white (position 0x40000c0060000606000000500000000000010070 .white)) (h7399 : Safe .white (position 0x40000c0060000606000000500000007000010000 .white)) (h7027 : Safe .white (position 0x40000c0060000606000000500000070000010000 .white)) : Safe .white (position 0x40000c0060000606000000500000000000010700 .black) :=
  node_sound (es := [⟨⟨(2,0),(1,0),none⟩,some (position 0x40000c0060000606000000500000000000010070 .white)⟩, ⟨⟨(2,0),(1,1),none⟩,some (position 0x40000c0060000606000000500000007000010000 .white)⟩, ⟨⟨(2,0),(2,1),none⟩,some (position 0x40000c0060000606000000500000070000010000 .white)⟩]) (by decide) (.cons h7397 (.cons h7399 (.cons h7027 .nil)))

theorem step7405 (h7404 : Safe .white (position 0x40000c0060000606000000500000000000010700 .black)) : Safe .white (position 0x40000c0560000606000000000000000000010700 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060000606000000500000000000010700 .black)⟩]) (by decide) (.cons h7404 .nil)

theorem step7406  : Safe .white (position 0x500000000040000c0060000606000000000000000000010007 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7407  : Safe .white (position 0x500000000040000c0060000606000000000000000000010070 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7408  : Safe .white (position 0x500000000040000c0060000606000000000000007000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7409  : Safe .white (position 0x500000000040000c0060000606000000070000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7410  : Safe .white (position 0x500000000040000c0060000606000000700000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7411 (h7406 : Safe .white (position 0x500000000040000c0060000606000000000000000000010007 .white)) (h7407 : Safe .white (position 0x500000000040000c0060000606000000000000000000010070 .white)) (h7408 : Safe .white (position 0x500000000040000c0060000606000000000000007000010000 .white)) (h7409 : Safe .white (position 0x500000000040000c0060000606000000070000000000010000 .white)) (h7410 : Safe .white (position 0x500000000040000c0060000606000000700000000000010000 .white)) : Safe .white (position 0x500000000040000c0060000606000000000000000700010000 .black) :=
  node_sound (es := [⟨⟨(0,1),(0,0),none⟩,some (position 0x500000000040000c0060000606000000000000000000010007 .white)⟩, ⟨⟨(0,1),(1,0),none⟩,some (position 0x500000000040000c0060000606000000000000000000010070 .white)⟩, ⟨⟨(0,1),(1,1),none⟩,some (position 0x500000000040000c0060000606000000000000007000010000 .white)⟩, ⟨⟨(0,1),(0,2),none⟩,some (position 0x500000000040000c0060000606000000070000000000010000 .white)⟩, ⟨⟨(0,1),(1,2),none⟩,some (position 0x500000000040000c0060000606000000700000000000010000 .white)⟩]) (by decide) (.cons h7406 (.cons h7407 (.cons h7408 (.cons h7409 (.cons h7410 .nil)))))

theorem step7412 (h7411 : Safe .white (position 0x500000000040000c0060000606000000000000000700010000 .black)) : Safe .white (position 0x40000c0560000606000000000000000700010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,6),none⟩,some (position 0x500000000040000c0060000606000000000000000700010000 .black)⟩]) (by decide) (.cons h7411 .nil)

theorem step7413  : Safe .white (position 0x500000000040000c0060000606000000000000000000010700 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessBareStrategy
