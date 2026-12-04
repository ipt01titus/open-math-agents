import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step8374 (h8365 : Safe .white (position 0x70000040000c0c60600606500000000000000000010000 .white)) (h8367 : Safe .white (position 0x7000000040000c0c60600606500000000000000000010000 .white)) (h8330 : Safe .white (position 0x700000000000000040000c0c60600606500000000000000000010000 .white)) (h8369 : Safe .white (position 0x700000000000000000000040000c0c60600606500000000000000000010000 .white)) (h8371 : Safe .white (position 0x7000000000000000000000040000c0c60600606500000000000000000010000 .white)) (h8373 : Safe .white (position 0x70000000000000000000000040000c0c60600606500000000000000000010000 .white)) : Safe .white (position 0x70000000000000040000c0c60600606500000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,6),(5,5),none⟩,some (position 0x70000040000c0c60600606500000000000000000010000 .white)⟩, ⟨⟨(6,6),(7,5),none⟩,some (position 0x7000000040000c0c60600606500000000000000000010000 .white)⟩, ⟨⟨(6,6),(7,6),none⟩,some (position 0x700000000000000040000c0c60600606500000000000000000010000 .white)⟩, ⟨⟨(6,6),(5,7),none⟩,some (position 0x700000000000000000000040000c0c60600606500000000000000000010000 .white)⟩, ⟨⟨(6,6),(6,7),none⟩,some (position 0x7000000000000000000000040000c0c60600606500000000000000000010000 .white)⟩, ⟨⟨(6,6),(7,7),none⟩,some (position 0x70000000000000000000000040000c0c60600606500000000000000000010000 .white)⟩]) (by decide) (.cons h8365 (.cons h8367 (.cons h8330 (.cons h8369 (.cons h8371 (.cons h8373 .nil))))))

theorem step8375 (h8374 : Safe .white (position 0x70000000000000040000c0c60600606500000000000000000010000 .black)) : Safe .white (position 0x700000000000000c0000c0c60600606500000000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x70000000000000040000c0c60600606500000000000000000010000 .black)⟩]) (by decide) (.cons h8374 .nil)

theorem step8376 (h8367 : Safe .white (position 0x7000000040000c0c60600606500000000000000000010000 .white)) (h8312 : Safe .white (position 0x70000000000000040000c0c60600606500000000000000000010000 .white)) (h8371 : Safe .white (position 0x7000000000000000000000040000c0c60600606500000000000000000010000 .white)) (h8373 : Safe .white (position 0x70000000000000000000000040000c0c60600606500000000000000000010000 .white)) : Safe .white (position 0x700000000000000040000c0c60600606500000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,6),(7,5),none⟩,some (position 0x7000000040000c0c60600606500000000000000000010000 .white)⟩, ⟨⟨(7,6),(6,6),none⟩,some (position 0x70000000000000040000c0c60600606500000000000000000010000 .white)⟩, ⟨⟨(7,6),(6,7),none⟩,some (position 0x7000000000000000000000040000c0c60600606500000000000000000010000 .white)⟩, ⟨⟨(7,6),(7,7),none⟩,some (position 0x70000000000000000000000040000c0c60600606500000000000000000010000 .white)⟩]) (by decide) (.cons h8367 (.cons h8312 (.cons h8371 (.cons h8373 .nil))))

theorem step8377 (h8376 : Safe .white (position 0x700000000000000040000c0c60600606500000000000000000010000 .black)) : Safe .white (position 0x7000000000000000c0000c0c60600606500000000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x700000000000000040000c0c60600606500000000000000000010000 .black)⟩]) (by decide) (.cons h8376 .nil)

theorem step8378 (h8216 : Safe .white (position 0xc0700c0c60600606500000000004000000010000 .white)) (h8243 : Safe .white (position 0x700000c0000c0c60600606500000000004000000010000 .white)) (h8332 : Safe .white (position 0x70000000c0000c0c60600606500000000004000000010000 .white)) (h8364 : Safe .white (position 0x70000000000000c0000c0c60600606500000000004000000010000 .white)) (h8375 : Safe .white (position 0x700000000000000c0000c0c60600606500000000004000000010000 .white)) (h8377 : Safe .white (position 0x7000000000000000c0000c0c60600606500000000004000000010000 .white)) : Safe .white (position 0x7000000c0000c0c60600606500000000004000000010000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0xc0700c0c60600606500000000004000000010000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x700000c0000c0c60600606500000000004000000010000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x70000000c0000c0c60600606500000000004000000010000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x70000000000000c0000c0c60600606500000000004000000010000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x700000000000000c0000c0c60600606500000000004000000010000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x7000000000000000c0000c0c60600606500000000004000000010000 .white)⟩]) (by decide) (.cons h8216 (.cons h8243 (.cons h8332 (.cons h8364 (.cons h8375 (.cons h8377 .nil))))))

theorem step8379 (h8378 : Safe .white (position 0x7000000c0000c0c60600606500000000004000000010000 .black)) : Safe .white (position 0x7000000c0000c0c60600606000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(7,2),none⟩,some (position 0x7000000c0000c0c60600606500000000004000000010000 .black)⟩]) (by decide) (.cons h8378 .nil)

theorem step8380 (h7396 : Safe .white (position 0xc0000c0c60670606000000000004000005010000 .white)) (h7649 : Safe .white (position 0xc0000c0c60700606000000000004000005010000 .white)) (h7918 : Safe .white (position 0x70000c0000c0c60600606000000000004000005010000 .white)) (h8033 : Safe .white (position 0x700000c0000c0c60600606000000000004000005010000 .white)) (h8379 : Safe .white (position 0x7000000c0000c0c60600606000000000004000005010000 .white)) : Safe .white (position 0xc0700c0c60600606000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc0000c0c60670606000000000004000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc0000c0c60700606000000000004000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c0000c0c60600606000000000004000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c0000c0c60600606000000000004000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c0000c0c60600606000000000004000005010000 .white)⟩]) (by decide) (.cons h7396 (.cons h7649 (.cons h7918 (.cons h8033 (.cons h8379 .nil)))))

theorem step8381 (h8380 : Safe .white (position 0xc0700c0c60600606000000000004000005010000 .black)) : Safe .white (position 0xc0700c0c60600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(2,3),none⟩,some (position 0xc0700c0c60600606000000000004000005010000 .black)⟩]) (by decide) (.cons h8380 .nil)

theorem step8382 (h6861 : Safe .white (position 0xc0000c0c60670606000000500004000000010000 .white)) (h7037 : Safe .white (position 0xc0000c0c60700606000000500004000000010000 .white)) : Safe .white (position 0xc0000c0c60600606000700500004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0xc0000c0c60670606000000500004000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0xc0000c0c60700606000000500004000000010000 .white)⟩]) (by decide) (.cons h6861 (.cons h7037 .nil))

theorem step8383 (h8382 : Safe .white (position 0xc0000c0c60600606000700500004000000010000 .black)) : Safe .white (position 0xc0000c0c60600606000700000004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0xc0000c0c60600606000700500004000000010000 .black)⟩]) (by decide) (.cons h8382 .nil)

theorem step8384 (h8383 : Safe .white (position 0xc0000c0c60600606000700000004500000010000 .white)) (h6863 : Safe .white (position 0xc0000c0c60607606000000000004500000010000 .white)) (h7024 : Safe .white (position 0xc0000c0c60700606000000000004500000010000 .white)) (h7743 : Safe .white (position 0xc0700c0c60600606000000000004500000010000 .white)) : Safe .white (position 0xc0000c0c60670606000000000004500000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0xc0000c0c60600606000700000004500000010000 .white)⟩, ⟨⟨(4,3),(3,3),none⟩,some (position 0xc0000c0c60607606000000000004500000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0xc0000c0c60700606000000000004500000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0xc0700c0c60600606000000000004500000010000 .white)⟩]) (by decide) (.cons h8383 (.cons h6863 (.cons h7024 (.cons h7743 .nil))))

theorem step8385 (h8384 : Safe .white (position 0xc0000c0c60670606000000000004500000010000 .black)) : Safe .white (position 0xc0000c0c60670606005000000004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0000c0c60670606000000000004500000010000 .black)⟩]) (by decide) (.cons h8384 .nil)

theorem step8386  : Safe .white (position 0x40000c0060600606000000500000000007010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8387  : Safe .white (position 0x40000c0060600606000000500700000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8388  : Safe .white (position 0x40000c0060600606000000507000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8389 (h8386 : Safe .white (position 0x40000c0060600606000000500000000007010000 .white)) (h8387 : Safe .white (position 0x40000c0060600606000000500700000000010000 .white)) (h8388 : Safe .white (position 0x40000c0060600606000000507000000000010000 .white)) : Safe .white (position 0x40000c0060600606000000500000000070010000 .black) :=
  node_sound (es := [⟨⟨(7,0),(6,0),none⟩,some (position 0x40000c0060600606000000500000000007010000 .white)⟩, ⟨⟨(7,0),(6,1),none⟩,some (position 0x40000c0060600606000000500700000000010000 .white)⟩, ⟨⟨(7,0),(7,1),none⟩,some (position 0x40000c0060600606000000507000000000010000 .white)⟩]) (by decide) (.cons h8386 (.cons h8387 (.cons h8388 .nil)))

theorem step8390 (h8389 : Safe .white (position 0x40000c0060600606000000500000000070010000 .black)) : Safe .white (position 0x40000c0560600606000000000000000070010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060600606000000500000000070010000 .black)⟩]) (by decide) (.cons h8389 .nil)

theorem step8391  : Safe .white (position 0x40000c0060600606000000500000000070010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8392  : Safe .white (position 0x40000c0060600606070000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8393  : Safe .white (position 0x40000c0060600606700000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8394 (h8386 : Safe .white (position 0x40000c0060600606000000500000000007010000 .white)) (h8391 : Safe .white (position 0x40000c0060600606000000500000000070010000 .white)) (h8388 : Safe .white (position 0x40000c0060600606000000507000000000010000 .white)) (h8392 : Safe .white (position 0x40000c0060600606070000500000000000010000 .white)) (h8393 : Safe .white (position 0x40000c0060600606700000500000000000010000 .white)) : Safe .white (position 0x40000c0060600606000000500700000000010000 .black) :=
  node_sound (es := [⟨⟨(6,1),(6,0),none⟩,some (position 0x40000c0060600606000000500000000007010000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x40000c0060600606000000500000000070010000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x40000c0060600606000000507000000000010000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x40000c0060600606070000500000000000010000 .white)⟩, ⟨⟨(6,1),(7,2),none⟩,some (position 0x40000c0060600606700000500000000000010000 .white)⟩]) (by decide) (.cons h8386 (.cons h8391 (.cons h8388 (.cons h8392 (.cons h8393 .nil)))))

theorem step8395 (h8394 : Safe .white (position 0x40000c0060600606000000500700000000010000 .black)) : Safe .white (position 0x40000c0560600606000000000700000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060600606000000500700000000010000 .black)⟩]) (by decide) (.cons h8394 .nil)

theorem step8396 (h8386 : Safe .white (position 0x40000c0060600606000000500000000007010000 .white)) (h8391 : Safe .white (position 0x40000c0060600606000000500000000070010000 .white)) (h8387 : Safe .white (position 0x40000c0060600606000000500700000000010000 .white)) (h8392 : Safe .white (position 0x40000c0060600606070000500000000000010000 .white)) (h8393 : Safe .white (position 0x40000c0060600606700000500000000000010000 .white)) : Safe .white (position 0x40000c0060600606000000507000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x40000c0060600606000000500000000007010000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x40000c0060600606000000500000000070010000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x40000c0060600606000000500700000000010000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x40000c0060600606070000500000000000010000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x40000c0060600606700000500000000000010000 .white)⟩]) (by decide) (.cons h8386 (.cons h8391 (.cons h8387 (.cons h8392 (.cons h8393 .nil)))))

theorem step8397 (h8396 : Safe .white (position 0x40000c0060600606000000507000000000010000 .black)) : Safe .white (position 0x40000c0560600606000000007000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060600606000000507000000000010000 .black)⟩]) (by decide) (.cons h8396 .nil)

theorem step8398 (h8390 : Safe .white (position 0x40000c0560600606000000000000000070010000 .white)) (h8395 : Safe .white (position 0x40000c0560600606000000000700000000010000 .white)) (h8397 : Safe .white (position 0x40000c0560600606000000007000000000010000 .white)) : Safe .white (position 0x40000c0560600606000000000000000007010000 .black) :=
  node_sound (es := [⟨⟨(6,0),(7,0),none⟩,some (position 0x40000c0560600606000000000000000070010000 .white)⟩, ⟨⟨(6,0),(6,1),none⟩,some (position 0x40000c0560600606000000000700000000010000 .white)⟩, ⟨⟨(6,0),(7,1),none⟩,some (position 0x40000c0560600606000000007000000000010000 .white)⟩]) (by decide) (.cons h8390 (.cons h8395 (.cons h8397 .nil)))

theorem step8399 (h8398 : Safe .white (position 0x40000c0560600606000000000000000007010000 .black)) : Safe .white (position 0x40000c0c60600606000000500000000007010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0560600606000000000000000007010000 .black)⟩]) (by decide) (.cons h8398 .nil)

theorem step8400 (h8391 : Safe .white (position 0x40000c0060600606000000500000000070010000 .white)) (h8387 : Safe .white (position 0x40000c0060600606000000500700000000010000 .white)) (h8388 : Safe .white (position 0x40000c0060600606000000507000000000010000 .white)) : Safe .white (position 0x40000c0060600606000000500000000007010000 .black) :=
  node_sound (es := [⟨⟨(6,0),(7,0),none⟩,some (position 0x40000c0060600606000000500000000070010000 .white)⟩, ⟨⟨(6,0),(6,1),none⟩,some (position 0x40000c0060600606000000500700000000010000 .white)⟩, ⟨⟨(6,0),(7,1),none⟩,some (position 0x40000c0060600606000000507000000000010000 .white)⟩]) (by decide) (.cons h8391 (.cons h8387 (.cons h8388 .nil)))

theorem step8401 (h8400 : Safe .white (position 0x40000c0060600606000000500000000007010000 .black)) : Safe .white (position 0x40000c0560600606000000000000000007010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060600606000000500000000007010000 .black)⟩]) (by decide) (.cons h8400 .nil)

theorem step8402 (h8401 : Safe .white (position 0x40000c0560600606000000000000000007010000 .white)) (h8395 : Safe .white (position 0x40000c0560600606000000000700000000010000 .white)) (h8397 : Safe .white (position 0x40000c0560600606000000007000000000010000 .white)) : Safe .white (position 0x40000c0560600606000000000000000070010000 .black) :=
  node_sound (es := [⟨⟨(7,0),(6,0),none⟩,some (position 0x40000c0560600606000000000000000007010000 .white)⟩, ⟨⟨(7,0),(6,1),none⟩,some (position 0x40000c0560600606000000000700000000010000 .white)⟩, ⟨⟨(7,0),(7,1),none⟩,some (position 0x40000c0560600606000000007000000000010000 .white)⟩]) (by decide) (.cons h8401 (.cons h8395 (.cons h8397 .nil)))

theorem step8403 (h8402 : Safe .white (position 0x40000c0560600606000000000000000070010000 .black)) : Safe .white (position 0x40000c0c60600606000000500000000070010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0560600606000000000000000070010000 .black)⟩]) (by decide) (.cons h8402 .nil)

theorem step8404  : Safe .white (position 0x40000c0070600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8405 (h8387 : Safe .white (position 0x40000c0060600606000000500700000000010000 .white)) (h8388 : Safe .white (position 0x40000c0060600606000000507000000000010000 .white)) (h8393 : Safe .white (position 0x40000c0060600606700000500000000000010000 .white)) (h6759 : Safe .white (position 0x40000c0060700606000000500000000000010000 .white)) (h8404 : Safe .white (position 0x40000c0070600606000000500000000000010000 .white)) : Safe .white (position 0x40000c0060600606070000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x40000c0060600606000000500700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x40000c0060600606000000507000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x40000c0060600606700000500000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x40000c0060700606000000500000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x40000c0070600606000000500000000000010000 .white)⟩]) (by decide) (.cons h8387 (.cons h8388 (.cons h8393 (.cons h6759 (.cons h8404 .nil)))))

theorem step8406 (h8405 : Safe .white (position 0x40000c0060600606070000500000000000010000 .black)) : Safe .white (position 0x40000c0560600606070000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060600606070000500000000000010000 .black)⟩]) (by decide) (.cons h8405 .nil)

theorem step8407 (h8387 : Safe .white (position 0x40000c0060600606000000500700000000010000 .white)) (h8388 : Safe .white (position 0x40000c0060600606000000507000000000010000 .white)) (h8392 : Safe .white (position 0x40000c0060600606070000500000000000010000 .white)) (h8404 : Safe .white (position 0x40000c0070600606000000500000000000010000 .white)) : Safe .white (position 0x40000c0060600606700000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x40000c0060600606000000500700000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x40000c0060600606000000507000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0x40000c0060600606070000500000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x40000c0070600606000000500000000000010000 .white)⟩]) (by decide) (.cons h8387 (.cons h8388 (.cons h8392 (.cons h8404 .nil))))

theorem step8408 (h8407 : Safe .white (position 0x40000c0060600606700000500000000000010000 .black)) : Safe .white (position 0x40000c0560600606700000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060600606700000500000000000010000 .black)⟩]) (by decide) (.cons h8407 .nil)

theorem step8409 (h8401 : Safe .white (position 0x40000c0560600606000000000000000007010000 .white)) (h8390 : Safe .white (position 0x40000c0560600606000000000000000070010000 .white)) (h8395 : Safe .white (position 0x40000c0560600606000000000700000000010000 .white)) (h8406 : Safe .white (position 0x40000c0560600606070000000000000000010000 .white)) (h8408 : Safe .white (position 0x40000c0560600606700000000000000000010000 .white)) : Safe .white (position 0x40000c0560600606000000007000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x40000c0560600606000000000000000007010000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x40000c0560600606000000000000000070010000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x40000c0560600606000000000700000000010000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x40000c0560600606070000000000000000010000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x40000c0560600606700000000000000000010000 .white)⟩]) (by decide) (.cons h8401 (.cons h8390 (.cons h8395 (.cons h8406 (.cons h8408 .nil)))))

theorem step8410 (h8409 : Safe .white (position 0x40000c0560600606000000007000000000010000 .black)) : Safe .white (position 0x40000c0c60600606000000507000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0560600606000000007000000000010000 .black)⟩]) (by decide) (.cons h8409 .nil)

theorem step8411  : Safe .white (position 0x40000c0000600606070000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8412  : Safe .white (position 0x40000c0000600606700000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8413 (h8411 : Safe .white (position 0x40000c0000600606070000500000000000010000 .white)) (h8412 : Safe .white (position 0x40000c0000600606700000500000000000010000 .white)) (h7331 : Safe .white (position 0x70000c0000600606000000500000000000010000 .white)) : Safe .white (position 0x40000c0070600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x40000c0000600606070000500000000000010000 .white)⟩, ⟨⟨(7,3),(7,2),none⟩,some (position 0x40000c0000600606700000500000000000010000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x70000c0000600606000000500000000000010000 .white)⟩]) (by decide) (.cons h8411 (.cons h8412 (.cons h7331 .nil)))

theorem step8414 (h8413 : Safe .white (position 0x40000c0070600606000000500000000000010000 .black)) : Safe .white (position 0x40000c0570600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0070600606000000500000000000010000 .black)⟩]) (by decide) (.cons h8413 .nil)

theorem step8415 (h8395 : Safe .white (position 0x40000c0560600606000000000700000000010000 .white)) (h8397 : Safe .white (position 0x40000c0560600606000000007000000000010000 .white)) (h8408 : Safe .white (position 0x40000c0560600606700000000000000000010000 .white)) (h6845 : Safe .white (position 0x40000c0560700606000000000000000000010000 .white)) (h8414 : Safe .white (position 0x40000c0570600606000000000000000000010000 .white)) : Safe .white (position 0x40000c0560600606070000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x40000c0560600606000000000700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x40000c0560600606000000007000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x40000c0560600606700000000000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x40000c0560700606000000000000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x40000c0570600606000000000000000000010000 .white)⟩]) (by decide) (.cons h8395 (.cons h8397 (.cons h8408 (.cons h6845 (.cons h8414 .nil)))))

theorem step8416 (h8415 : Safe .white (position 0x40000c0560600606070000000000000000010000 .black)) : Safe .white (position 0x40000c0c60600606070000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0560600606070000000000000000010000 .black)⟩]) (by decide) (.cons h8415 .nil)

theorem step8417 (h8395 : Safe .white (position 0x40000c0560600606000000000700000000010000 .white)) (h8397 : Safe .white (position 0x40000c0560600606000000007000000000010000 .white)) (h8406 : Safe .white (position 0x40000c0560600606070000000000000000010000 .white)) (h8414 : Safe .white (position 0x40000c0570600606000000000000000000010000 .white)) : Safe .white (position 0x40000c0560600606700000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x40000c0560600606000000000700000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x40000c0560600606000000007000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0x40000c0560600606070000000000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x40000c0570600606000000000000000000010000 .white)⟩]) (by decide) (.cons h8395 (.cons h8397 (.cons h8406 (.cons h8414 .nil))))

theorem step8418 (h8417 : Safe .white (position 0x40000c0560600606700000000000000000010000 .black)) : Safe .white (position 0x40000c0c60600606700000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0560600606700000000000000000010000 .black)⟩]) (by decide) (.cons h8417 .nil)

theorem step8419 (h8399 : Safe .white (position 0x40000c0c60600606000000500000000007010000 .white)) (h8403 : Safe .white (position 0x40000c0c60600606000000500000000070010000 .white)) (h8410 : Safe .white (position 0x40000c0c60600606000000507000000000010000 .white)) (h8416 : Safe .white (position 0x40000c0c60600606070000500000000000010000 .white)) (h8418 : Safe .white (position 0x40000c0c60600606700000500000000000010000 .white)) : Safe .white (position 0x40000c0c60600606000000500700000000010000 .black) :=
  node_sound (es := [⟨⟨(6,1),(6,0),none⟩,some (position 0x40000c0c60600606000000500000000007010000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x40000c0c60600606000000500000000070010000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x40000c0c60600606000000507000000000010000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x40000c0c60600606070000500000000000010000 .white)⟩, ⟨⟨(6,1),(7,2),none⟩,some (position 0x40000c0c60600606700000500000000000010000 .white)⟩]) (by decide) (.cons h8399 (.cons h8403 (.cons h8410 (.cons h8416 (.cons h8418 .nil)))))

theorem step8420 (h8419 : Safe .white (position 0x40000c0c60600606000000500700000000010000 .black)) : Safe .white (position 0x40000c0c60600606000000000700500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0c60600606000000500700000000010000 .black)⟩]) (by decide) (.cons h8419 .nil)

theorem step8421 (h8401 : Safe .white (position 0x40000c0560600606000000000000000007010000 .white)) (h8390 : Safe .white (position 0x40000c0560600606000000000000000070010000 .white)) (h8397 : Safe .white (position 0x40000c0560600606000000007000000000010000 .white)) (h8406 : Safe .white (position 0x40000c0560600606070000000000000000010000 .white)) (h8408 : Safe .white (position 0x40000c0560600606700000000000000000010000 .white)) : Safe .white (position 0x40000c0560600606000000000700000000010000 .black) :=
  node_sound (es := [⟨⟨(6,1),(6,0),none⟩,some (position 0x40000c0560600606000000000000000007010000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x40000c0560600606000000000000000070010000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x40000c0560600606000000007000000000010000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x40000c0560600606070000000000000000010000 .white)⟩, ⟨⟨(6,1),(7,2),none⟩,some (position 0x40000c0560600606700000000000000000010000 .white)⟩]) (by decide) (.cons h8401 (.cons h8390 (.cons h8397 (.cons h8406 (.cons h8408 .nil)))))

theorem step8422 (h8421 : Safe .white (position 0x40000c0560600606000000000700000000010000 .black)) : Safe .white (position 0x40000c0c60600606000000500700000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0560600606000000000700000000010000 .black)⟩]) (by decide) (.cons h8421 .nil)

theorem step8423 (h8399 : Safe .white (position 0x40000c0c60600606000000500000000007010000 .white)) (h8403 : Safe .white (position 0x40000c0c60600606000000500000000070010000 .white)) (h8422 : Safe .white (position 0x40000c0c60600606000000500700000000010000 .white)) (h8416 : Safe .white (position 0x40000c0c60600606070000500000000000010000 .white)) (h8418 : Safe .white (position 0x40000c0c60600606700000500000000000010000 .white)) : Safe .white (position 0x40000c0c60600606000000507000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x40000c0c60600606000000500000000007010000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x40000c0c60600606000000500000000070010000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x40000c0c60600606000000500700000000010000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x40000c0c60600606070000500000000000010000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x40000c0c60600606700000500000000000010000 .white)⟩]) (by decide) (.cons h8399 (.cons h8403 (.cons h8422 (.cons h8416 (.cons h8418 .nil)))))

theorem step8424 (h8423 : Safe .white (position 0x40000c0c60600606000000507000000000010000 .black)) : Safe .white (position 0x40000c0c60600606000000007000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0c60600606000000507000000000010000 .black)⟩]) (by decide) (.cons h8423 .nil)

theorem step8425  : Safe .white (position 0x40000c0000600606000000500700000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8426  : Safe .white (position 0x40000c0000600606000000507000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8427 (h8425 : Safe .white (position 0x40000c0000600606000000500700000000010000 .white)) (h8426 : Safe .white (position 0x40000c0000600606000000507000000000010000 .white)) (h8412 : Safe .white (position 0x40000c0000600606700000500000000000010000 .white)) (h6932 : Safe .white (position 0x40000c0000700606000000500000000000010000 .white)) (h8404 : Safe .white (position 0x40000c0070600606000000500000000000010000 .white)) : Safe .white (position 0x40000c0000600606070000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x40000c0000600606000000500700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x40000c0000600606000000507000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x40000c0000600606700000500000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x40000c0000700606000000500000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x40000c0070600606000000500000000000010000 .white)⟩]) (by decide) (.cons h8425 (.cons h8426 (.cons h8412 (.cons h6932 (.cons h8404 .nil)))))

theorem step8428 (h8427 : Safe .white (position 0x40000c0000600606070000500000000000010000 .black)) : Safe .white (position 0x40000c0500600606070000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0000600606070000500000000000010000 .black)⟩]) (by decide) (.cons h8427 .nil)

theorem step8429 (h8425 : Safe .white (position 0x40000c0000600606000000500700000000010000 .white)) (h8426 : Safe .white (position 0x40000c0000600606000000507000000000010000 .white)) (h8411 : Safe .white (position 0x40000c0000600606070000500000000000010000 .white)) (h8404 : Safe .white (position 0x40000c0070600606000000500000000000010000 .white)) : Safe .white (position 0x40000c0000600606700000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x40000c0000600606000000500700000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x40000c0000600606000000507000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0x40000c0000600606070000500000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x40000c0070600606000000500000000000010000 .white)⟩]) (by decide) (.cons h8425 (.cons h8426 (.cons h8411 (.cons h8404 .nil))))

theorem step8430 (h8429 : Safe .white (position 0x40000c0000600606700000500000000000010000 .black)) : Safe .white (position 0x40000c0500600606700000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0000600606700000500000000000010000 .black)⟩]) (by decide) (.cons h8429 .nil)

theorem step8431 (h8428 : Safe .white (position 0x40000c0500600606070000000000000000010000 .white)) (h8430 : Safe .white (position 0x40000c0500600606700000000000000000010000 .white)) (h7353 : Safe .white (position 0x70000c0500600606000000000000000000010000 .white)) : Safe .white (position 0x40000c0570600606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x40000c0500600606070000000000000000010000 .white)⟩, ⟨⟨(7,3),(7,2),none⟩,some (position 0x40000c0500600606700000000000000000010000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x70000c0500600606000000000000000000010000 .white)⟩]) (by decide) (.cons h8428 (.cons h8430 (.cons h7353 .nil)))

theorem step8432 (h8431 : Safe .white (position 0x40000c0570600606000000000000000000010000 .black)) : Safe .white (position 0x40000c0c70600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0570600606000000000000000000010000 .black)⟩]) (by decide) (.cons h8431 .nil)

theorem step8433 (h8422 : Safe .white (position 0x40000c0c60600606000000500700000000010000 .white)) (h8410 : Safe .white (position 0x40000c0c60600606000000507000000000010000 .white)) (h8416 : Safe .white (position 0x40000c0c60600606070000500000000000010000 .white)) (h8432 : Safe .white (position 0x40000c0c70600606000000500000000000010000 .white)) : Safe .white (position 0x40000c0c60600606700000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x40000c0c60600606000000500700000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x40000c0c60600606000000507000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0x40000c0c60600606070000500000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x40000c0c70600606000000500000000000010000 .white)⟩]) (by decide) (.cons h8422 (.cons h8410 (.cons h8416 (.cons h8432 .nil))))

theorem step8434 (h8433 : Safe .white (position 0x40000c0c60600606700000500000000000010000 .black)) : Safe .white (position 0x40000c0c60600606700000000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0c60600606700000500000000000010000 .black)⟩]) (by decide) (.cons h8433 .nil)

theorem step8435  : Safe .white (position 0x40000c0000600606000000500000000007010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8436  : Safe .white (position 0x40000c0000600606000000500000000070010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8437 (h8435 : Safe .white (position 0x40000c0000600606000000500000000007010000 .white)) (h8436 : Safe .white (position 0x40000c0000600606000000500000000070010000 .white)) (h8426 : Safe .white (position 0x40000c0000600606000000507000000000010000 .white)) (h8411 : Safe .white (position 0x40000c0000600606070000500000000000010000 .white)) (h8412 : Safe .white (position 0x40000c0000600606700000500000000000010000 .white)) : Safe .white (position 0x40000c0000600606000000500700000000010000 .black) :=
  node_sound (es := [⟨⟨(6,1),(6,0),none⟩,some (position 0x40000c0000600606000000500000000007010000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x40000c0000600606000000500000000070010000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x40000c0000600606000000507000000000010000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x40000c0000600606070000500000000000010000 .white)⟩, ⟨⟨(6,1),(7,2),none⟩,some (position 0x40000c0000600606700000500000000000010000 .white)⟩]) (by decide) (.cons h8435 (.cons h8436 (.cons h8426 (.cons h8411 (.cons h8412 .nil)))))

theorem step8438 (h8437 : Safe .white (position 0x40000c0000600606000000500700000000010000 .black)) : Safe .white (position 0x40000c0500600606000000000700000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0000600606000000500700000000010000 .black)⟩]) (by decide) (.cons h8437 .nil)

theorem step8439 (h8435 : Safe .white (position 0x40000c0000600606000000500000000007010000 .white)) (h8436 : Safe .white (position 0x40000c0000600606000000500000000070010000 .white)) (h8425 : Safe .white (position 0x40000c0000600606000000500700000000010000 .white)) (h8411 : Safe .white (position 0x40000c0000600606070000500000000000010000 .white)) (h8412 : Safe .white (position 0x40000c0000600606700000500000000000010000 .white)) : Safe .white (position 0x40000c0000600606000000507000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x40000c0000600606000000500000000007010000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x40000c0000600606000000500000000070010000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x40000c0000600606000000500700000000010000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x40000c0000600606070000500000000000010000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x40000c0000600606700000500000000000010000 .white)⟩]) (by decide) (.cons h8435 (.cons h8436 (.cons h8425 (.cons h8411 (.cons h8412 .nil)))))

theorem step8440 (h8439 : Safe .white (position 0x40000c0000600606000000507000000000010000 .black)) : Safe .white (position 0x40000c0500600606000000007000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0000600606000000507000000000010000 .black)⟩]) (by decide) (.cons h8439 .nil)

theorem step8441 (h8438 : Safe .white (position 0x40000c0500600606000000000700000000010000 .white)) (h8440 : Safe .white (position 0x40000c0500600606000000007000000000010000 .white)) (h8430 : Safe .white (position 0x40000c0500600606700000000000000000010000 .white)) (h7061 : Safe .white (position 0x40000c0500700606000000000000000000010000 .white)) (h8414 : Safe .white (position 0x40000c0570600606000000000000000000010000 .white)) : Safe .white (position 0x40000c0500600606070000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x40000c0500600606000000000700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x40000c0500600606000000007000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x40000c0500600606700000000000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x40000c0500700606000000000000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x40000c0570600606000000000000000000010000 .white)⟩]) (by decide) (.cons h8438 (.cons h8440 (.cons h8430 (.cons h7061 (.cons h8414 .nil)))))

theorem step8442 (h8441 : Safe .white (position 0x40000c0500600606070000000000000000010000 .black)) : Safe .white (position 0x40000c0c00600606070000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0500600606070000000000000000010000 .black)⟩]) (by decide) (.cons h8441 .nil)

theorem step8443 (h8438 : Safe .white (position 0x40000c0500600606000000000700000000010000 .white)) (h8440 : Safe .white (position 0x40000c0500600606000000007000000000010000 .white)) (h8428 : Safe .white (position 0x40000c0500600606070000000000000000010000 .white)) (h8414 : Safe .white (position 0x40000c0570600606000000000000000000010000 .white)) : Safe .white (position 0x40000c0500600606700000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x40000c0500600606000000000700000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x40000c0500600606000000007000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0x40000c0500600606070000000000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x40000c0570600606000000000000000000010000 .white)⟩]) (by decide) (.cons h8438 (.cons h8440 (.cons h8428 (.cons h8414 .nil))))

theorem step8444 (h8443 : Safe .white (position 0x40000c0500600606700000000000000000010000 .black)) : Safe .white (position 0x40000c0c00600606700000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0500600606700000000000000000010000 .black)⟩]) (by decide) (.cons h8443 .nil)

theorem step8445  : Safe .white (position 0x70000000000c0000600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8446  : Safe .white (position 0x7000000000000000000c0000600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8447  : Safe .white (position 0x70000000000000000000c0000600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8448  : Safe .white (position 0x700000000000000000000c0000600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8449 (h7347 : Safe .white (position 0x700c0000600606000000500000000000010000 .white)) (h7331 : Safe .white (position 0x70000c0000600606000000500000000000010000 .white)) (h8445 : Safe .white (position 0x70000000000c0000600606000000500000000000010000 .white)) (h7351 : Safe .white (position 0x7000000000000c0000600606000000500000000000010000 .white)) (h8446 : Safe .white (position 0x7000000000000000000c0000600606000000500000000000010000 .white)) (h8447 : Safe .white (position 0x70000000000000000000c0000600606000000500000000000010000 .white)) (h8448 : Safe .white (position 0x700000000000000000000c0000600606000000500000000000010000 .white)) : Safe .white (position 0x700000000000c0000600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x700c0000600606000000500000000000010000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x70000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x70000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x7000000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x7000000000000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x70000000000000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x700000000000000000000c0000600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7347 (.cons h7331 (.cons h8445 (.cons h7351 (.cons h8446 (.cons h8447 (.cons h8448 .nil)))))))

theorem step8450 (h8449 : Safe .white (position 0x700000000000c0000600606000000500000000000010000 .black)) : Safe .white (position 0x700000000000c0500600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x700000000000c0000600606000000500000000000010000 .black)⟩]) (by decide) (.cons h8449 .nil)

theorem step8451 (h7331 : Safe .white (position 0x70000c0000600606000000500000000000010000 .white)) (h7350 : Safe .white (position 0x700000000000c0000600606000000500000000000010000 .white)) (h8447 : Safe .white (position 0x70000000000000000000c0000600606000000500000000000010000 .white)) (h8448 : Safe .white (position 0x700000000000000000000c0000600606000000500000000000010000 .white)) : Safe .white (position 0x7000000000000c0000600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,5),(7,4),none⟩,some (position 0x70000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(7,5),(6,5),none⟩,some (position 0x700000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(7,5),(6,6),none⟩,some (position 0x70000000000000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x700000000000000000000c0000600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7331 (.cons h7350 (.cons h8447 (.cons h8448 .nil))))

theorem step8452 (h8451 : Safe .white (position 0x7000000000000c0000600606000000500000000000010000 .black)) : Safe .white (position 0x7000000000000c0500600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x7000000000000c0000600606000000500000000000010000 .black)⟩]) (by decide) (.cons h8451 .nil)

theorem step8453 (h7349 : Safe .white (position 0xc0507600606000000000000000000010000 .white)) (h7333 : Safe .white (position 0xc0570600606000000000000000000010000 .white)) (h8450 : Safe .white (position 0x700000000000c0500600606000000000000000000010000 .white)) (h8452 : Safe .white (position 0x7000000000000c0500600606000000000000000000010000 .white)) : Safe .white (position 0x70000c0500600606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0xc0507600606000000000000000000010000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0xc0570600606000000000000000000010000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x700000000000c0500600606000000000000000000010000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x7000000000000c0500600606000000000000000000010000 .white)⟩]) (by decide) (.cons h7349 (.cons h7333 (.cons h8450 (.cons h8452 .nil))))

theorem step8454 (h8453 : Safe .white (position 0x70000c0500600606000000000000000000010000 .black)) : Safe .white (position 0x70000c0c00600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x70000c0500600606000000000000000000010000 .black)⟩]) (by decide) (.cons h8453 .nil)

theorem step8455 (h8442 : Safe .white (position 0x40000c0c00600606070000500000000000010000 .white)) (h8444 : Safe .white (position 0x40000c0c00600606700000500000000000010000 .white)) (h8454 : Safe .white (position 0x70000c0c00600606000000500000000000010000 .white)) : Safe .white (position 0x40000c0c70600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x40000c0c00600606070000500000000000010000 .white)⟩, ⟨⟨(7,3),(7,2),none⟩,some (position 0x40000c0c00600606700000500000000000010000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x70000c0c00600606000000500000000000010000 .white)⟩]) (by decide) (.cons h8442 (.cons h8444 (.cons h8454 .nil)))

theorem step8456 (h8455 : Safe .white (position 0x40000c0c70600606000000500000000000010000 .black)) : Safe .white (position 0x40000c0c70600606000000000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0c70600606000000500000000000010000 .black)⟩]) (by decide) (.cons h8455 .nil)

theorem step8457 (h8420 : Safe .white (position 0x40000c0c60600606000000000700500000010000 .white)) (h8424 : Safe .white (position 0x40000c0c60600606000000007000500000010000 .white)) (h8434 : Safe .white (position 0x40000c0c60600606700000000000500000010000 .white)) (h7050 : Safe .white (position 0x40000c0c60700606000000000000500000010000 .white)) (h8456 : Safe .white (position 0x40000c0c70600606000000000000500000010000 .white)) : Safe .white (position 0x40000c0c60600606070000000000500000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x40000c0c60600606000000000700500000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x40000c0c60600606000000007000500000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x40000c0c60600606700000000000500000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x40000c0c60700606000000000000500000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x40000c0c70600606000000000000500000010000 .white)⟩]) (by decide) (.cons h8420 (.cons h8424 (.cons h8434 (.cons h7050 (.cons h8456 .nil)))))

theorem step8458 (h8457 : Safe .white (position 0x40000c0c60600606070000000000500000010000 .black)) : Safe .white (position 0xc0000c0c60600606070000000004500000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x40000c0c60600606070000000000500000010000 .black)⟩]) (by decide) (.cons h8457 .nil)

theorem step8459 (h8422 : Safe .white (position 0x40000c0c60600606000000500700000000010000 .white)) (h8410 : Safe .white (position 0x40000c0c60600606000000507000000000010000 .white)) (h8418 : Safe .white (position 0x40000c0c60600606700000500000000000010000 .white)) (h6838 : Safe .white (position 0x40000c0c60700606000000500000000000010000 .white)) (h8432 : Safe .white (position 0x40000c0c70600606000000500000000000010000 .white)) : Safe .white (position 0x40000c0c60600606070000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x40000c0c60600606000000500700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x40000c0c60600606000000507000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x40000c0c60600606700000500000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x40000c0c60700606000000500000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x40000c0c70600606000000500000000000010000 .white)⟩]) (by decide) (.cons h8422 (.cons h8410 (.cons h8418 (.cons h6838 (.cons h8432 .nil)))))

theorem step8460 (h8459 : Safe .white (position 0x40000c0c60600606070000500000000000010000 .black)) : Safe .white (position 0x40000c0c60600606070000000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0c60600606070000500000000000010000 .black)⟩]) (by decide) (.cons h8459 .nil)

theorem step8461 (h8420 : Safe .white (position 0x40000c0c60600606000000000700500000010000 .white)) (h8424 : Safe .white (position 0x40000c0c60600606000000007000500000010000 .white)) (h8460 : Safe .white (position 0x40000c0c60600606070000000000500000010000 .white)) (h8456 : Safe .white (position 0x40000c0c70600606000000000000500000010000 .white)) : Safe .white (position 0x40000c0c60600606700000000000500000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x40000c0c60600606000000000700500000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x40000c0c60600606000000007000500000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0x40000c0c60600606070000000000500000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x40000c0c70600606000000000000500000010000 .white)⟩]) (by decide) (.cons h8420 (.cons h8424 (.cons h8460 (.cons h8456 .nil))))

theorem step8462 (h8461 : Safe .white (position 0x40000c0c60600606700000000000500000010000 .black)) : Safe .white (position 0xc0000c0c60600606700000000004500000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x40000c0c60600606700000000000500000010000 .black)⟩]) (by decide) (.cons h8461 .nil)

theorem step8463 (h8436 : Safe .white (position 0x40000c0000600606000000500000000070010000 .white)) (h8425 : Safe .white (position 0x40000c0000600606000000500700000000010000 .white)) (h8426 : Safe .white (position 0x40000c0000600606000000507000000000010000 .white)) : Safe .white (position 0x40000c0000600606000000500000000007010000 .black) :=
  node_sound (es := [⟨⟨(6,0),(7,0),none⟩,some (position 0x40000c0000600606000000500000000070010000 .white)⟩, ⟨⟨(6,0),(6,1),none⟩,some (position 0x40000c0000600606000000500700000000010000 .white)⟩, ⟨⟨(6,0),(7,1),none⟩,some (position 0x40000c0000600606000000507000000000010000 .white)⟩]) (by decide) (.cons h8436 (.cons h8425 (.cons h8426 .nil)))

theorem step8464 (h8463 : Safe .white (position 0x40000c0000600606000000500000000007010000 .black)) : Safe .white (position 0x40000c0500600606000000000000000007010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0000600606000000500000000007010000 .black)⟩]) (by decide) (.cons h8463 .nil)

theorem step8465 (h8435 : Safe .white (position 0x40000c0000600606000000500000000007010000 .white)) (h8425 : Safe .white (position 0x40000c0000600606000000500700000000010000 .white)) (h8426 : Safe .white (position 0x40000c0000600606000000507000000000010000 .white)) : Safe .white (position 0x40000c0000600606000000500000000070010000 .black) :=
  node_sound (es := [⟨⟨(7,0),(6,0),none⟩,some (position 0x40000c0000600606000000500000000007010000 .white)⟩, ⟨⟨(7,0),(6,1),none⟩,some (position 0x40000c0000600606000000500700000000010000 .white)⟩, ⟨⟨(7,0),(7,1),none⟩,some (position 0x40000c0000600606000000507000000000010000 .white)⟩]) (by decide) (.cons h8435 (.cons h8425 (.cons h8426 .nil)))

theorem step8466 (h8465 : Safe .white (position 0x40000c0000600606000000500000000070010000 .black)) : Safe .white (position 0x40000c0500600606000000000000000070010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0000600606000000500000000070010000 .black)⟩]) (by decide) (.cons h8465 .nil)

theorem step8467 (h8464 : Safe .white (position 0x40000c0500600606000000000000000007010000 .white)) (h8466 : Safe .white (position 0x40000c0500600606000000000000000070010000 .white)) (h8440 : Safe .white (position 0x40000c0500600606000000007000000000010000 .white)) (h8428 : Safe .white (position 0x40000c0500600606070000000000000000010000 .white)) (h8430 : Safe .white (position 0x40000c0500600606700000000000000000010000 .white)) : Safe .white (position 0x40000c0500600606000000000700000000010000 .black) :=
  node_sound (es := [⟨⟨(6,1),(6,0),none⟩,some (position 0x40000c0500600606000000000000000007010000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x40000c0500600606000000000000000070010000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x40000c0500600606000000007000000000010000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x40000c0500600606070000000000000000010000 .white)⟩, ⟨⟨(6,1),(7,2),none⟩,some (position 0x40000c0500600606700000000000000000010000 .white)⟩]) (by decide) (.cons h8464 (.cons h8466 (.cons h8440 (.cons h8428 (.cons h8430 .nil)))))

theorem step8468 (h8467 : Safe .white (position 0x40000c0500600606000000000700000000010000 .black)) : Safe .white (position 0x40000c0c00600606000000500700000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0500600606000000000700000000010000 .black)⟩]) (by decide) (.cons h8467 .nil)

theorem step8469 (h8464 : Safe .white (position 0x40000c0500600606000000000000000007010000 .white)) (h8466 : Safe .white (position 0x40000c0500600606000000000000000070010000 .white)) (h8438 : Safe .white (position 0x40000c0500600606000000000700000000010000 .white)) (h8428 : Safe .white (position 0x40000c0500600606070000000000000000010000 .white)) (h8430 : Safe .white (position 0x40000c0500600606700000000000000000010000 .white)) : Safe .white (position 0x40000c0500600606000000007000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x40000c0500600606000000000000000007010000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x40000c0500600606000000000000000070010000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x40000c0500600606000000000700000000010000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x40000c0500600606070000000000000000010000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x40000c0500600606700000000000000000010000 .white)⟩]) (by decide) (.cons h8464 (.cons h8466 (.cons h8438 (.cons h8428 (.cons h8430 .nil)))))

theorem step8470 (h8469 : Safe .white (position 0x40000c0500600606000000007000000000010000 .black)) : Safe .white (position 0x40000c0c00600606000000507000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0500600606000000007000000000010000 .black)⟩]) (by decide) (.cons h8469 .nil)

theorem step8471 (h8468 : Safe .white (position 0x40000c0c00600606000000500700000000010000 .white)) (h8470 : Safe .white (position 0x40000c0c00600606000000507000000000010000 .white)) (h8444 : Safe .white (position 0x40000c0c00600606700000500000000000010000 .white)) (h7491 : Safe .white (position 0x40000c0c00700606000000500000000000010000 .white)) (h8432 : Safe .white (position 0x40000c0c70600606000000500000000000010000 .white)) : Safe .white (position 0x40000c0c00600606070000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x40000c0c00600606000000500700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x40000c0c00600606000000507000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x40000c0c00600606700000500000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x40000c0c00700606000000500000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x40000c0c70600606000000500000000000010000 .white)⟩]) (by decide) (.cons h8468 (.cons h8470 (.cons h8444 (.cons h7491 (.cons h8432 .nil)))))

theorem step8472 (h8471 : Safe .white (position 0x40000c0c00600606070000500000000000010000 .black)) : Safe .white (position 0x40000c0c00600606070000000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0c00600606070000500000000000010000 .black)⟩]) (by decide) (.cons h8471 .nil)

theorem step8473 (h8468 : Safe .white (position 0x40000c0c00600606000000500700000000010000 .white)) (h8470 : Safe .white (position 0x40000c0c00600606000000507000000000010000 .white)) (h8442 : Safe .white (position 0x40000c0c00600606070000500000000000010000 .white)) (h8432 : Safe .white (position 0x40000c0c70600606000000500000000000010000 .white)) : Safe .white (position 0x40000c0c00600606700000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x40000c0c00600606000000500700000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x40000c0c00600606000000507000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0x40000c0c00600606070000500000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x40000c0c70600606000000500000000000010000 .white)⟩]) (by decide) (.cons h8468 (.cons h8470 (.cons h8442 (.cons h8432 .nil))))

theorem step8474 (h8473 : Safe .white (position 0x40000c0c00600606700000500000000000010000 .black)) : Safe .white (position 0x40000c0c00600606700000000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0c00600606700000500000000000010000 .black)⟩]) (by decide) (.cons h8473 .nil)

theorem step8475  : Safe .white (position 0xc0000600606000700500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8476  : Safe .white (position 0xc0000670606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8477 (h7340 : Safe .white (position 0xc0000600606000000500700000000010000 .white)) (h8475 : Safe .white (position 0xc0000600606000700500000000000010000 .white)) (h7328 : Safe .white (position 0xc0000600606070000500000000000010000 .white)) (h8476 : Safe .white (position 0xc0000670606000000500000000000010000 .white)) (h7081 : Safe .white (position 0xc0000700606000000500000000000010000 .white)) (h7330 : Safe .white (position 0xc0007600606000000500000000000010000 .white)) : Safe .white (position 0xc0000600606007000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,2),(6,1),none⟩,some (position 0xc0000600606000000500700000000010000 .white)⟩, ⟨⟨(5,2),(4,2),none⟩,some (position 0xc0000600606000700500000000000010000 .white)⟩, ⟨⟨(5,2),(6,2),none⟩,some (position 0xc0000600606070000500000000000010000 .white)⟩, ⟨⟨(5,2),(4,3),none⟩,some (position 0xc0000670606000000500000000000010000 .white)⟩, ⟨⟨(5,2),(5,3),none⟩,some (position 0xc0000700606000000500000000000010000 .white)⟩, ⟨⟨(5,2),(6,3),none⟩,some (position 0xc0007600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7340 (.cons h8475 (.cons h7328 (.cons h8476 (.cons h7081 (.cons h7330 .nil))))))

theorem step8478 (h8477 : Safe .white (position 0xc0000600606007000500000000000010000 .black)) : Safe .white (position 0xc0500600606007000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0xc0000600606007000500000000000010000 .black)⟩]) (by decide) (.cons h8477 .nil)

theorem step8479  : Safe .white (position 0x7000000000c0000600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8480 (h8476 : Safe .white (position 0xc0000670606000000500000000000010000 .white)) (h7081 : Safe .white (position 0xc0000700606000000500000000000010000 .white)) (h7330 : Safe .white (position 0xc0007600606000000500000000000010000 .white)) (h8479 : Safe .white (position 0x7000000000c0000600606000000500000000000010000 .white)) (h8445 : Safe .white (position 0x70000000000c0000600606000000500000000000010000 .white)) (h7350 : Safe .white (position 0x700000000000c0000600606000000500000000000010000 .white)) : Safe .white (position 0x700c0000600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc0000670606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc0000700606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0xc0007600606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x700000000000c0000600606000000500000000000010000 .white)⟩]) (by decide) (.cons h8476 (.cons h7081 (.cons h7330 (.cons h8479 (.cons h8445 (.cons h7350 .nil))))))

theorem step8481 (h8480 : Safe .white (position 0x700c0000600606000000500000000000010000 .black)) : Safe .white (position 0x700c0500600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x700c0000600606000000500000000000010000 .black)⟩]) (by decide) (.cons h8480 .nil)

theorem step8482 (h8478 : Safe .white (position 0xc0500600606007000000000000000010000 .white)) (h7344 : Safe .white (position 0xc0500600606070000000000000000010000 .white)) (h7346 : Safe .white (position 0xc0500600606700000000000000000010000 .white)) (h7529 : Safe .white (position 0xc0500700606000000000000000000010000 .white)) (h7333 : Safe .white (position 0xc0570600606000000000000000000010000 .white)) (h8481 : Safe .white (position 0x700c0500600606000000000000000000010000 .white)) (h7353 : Safe .white (position 0x70000c0500600606000000000000000000010000 .white)) : Safe .white (position 0xc0507600606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(5,2),none⟩,some (position 0xc0500600606007000000000000000010000 .white)⟩, ⟨⟨(6,3),(6,2),none⟩,some (position 0xc0500600606070000000000000000010000 .white)⟩, ⟨⟨(6,3),(7,2),none⟩,some (position 0xc0500600606700000000000000000010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc0500700606000000000000000000010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc0570600606000000000000000000010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x700c0500600606000000000000000000010000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x70000c0500600606000000000000000000010000 .white)⟩]) (by decide) (.cons h8478 (.cons h7344 (.cons h7346 (.cons h7529 (.cons h7333 (.cons h8481 (.cons h7353 .nil)))))))

theorem step8483 (h8482 : Safe .white (position 0xc0507600606000000000000000000010000 .black)) : Safe .white (position 0xc0c07600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0xc0507600606000000000000000000010000 .black)⟩]) (by decide) (.cons h8482 .nil)

theorem step8484  : Safe .white (position 0x700000000000000000c0000600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8485 (h7347 : Safe .white (position 0x700c0000600606000000500000000000010000 .white)) (h8479 : Safe .white (position 0x7000000000c0000600606000000500000000000010000 .white)) (h7350 : Safe .white (position 0x700000000000c0000600606000000500000000000010000 .white)) (h8484 : Safe .white (position 0x700000000000000000c0000600606000000500000000000010000 .white)) (h8446 : Safe .white (position 0x7000000000000000000c0000600606000000500000000000010000 .white)) (h8447 : Safe .white (position 0x70000000000000000000c0000600606000000500000000000010000 .white)) : Safe .white (position 0x70000000000c0000600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(5,4),none⟩,some (position 0x700c0000600606000000500000000000010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x7000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(5,5),(6,5),none⟩,some (position 0x700000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x700000000000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x7000000000000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x70000000000000000000c0000600606000000500000000000010000 .white)⟩]) (by decide) (.cons h7347 (.cons h8479 (.cons h7350 (.cons h8484 (.cons h8446 (.cons h8447 .nil))))))

theorem step8486 (h8485 : Safe .white (position 0x70000000000c0000600606000000500000000000010000 .black)) : Safe .white (position 0x70000000000c0500600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x70000000000c0000600606000000500000000000010000 .black)⟩]) (by decide) (.cons h8485 .nil)

theorem step8487  : Safe .white (position 0x70000000000000000000000000c0000600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8488  : Safe .white (position 0x700000000000000000000000000c0000600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8489  : Safe .white (position 0x7000000000000000000000000000c0000600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8490 (h8479 : Safe .white (position 0x7000000000c0000600606000000500000000000010000 .white)) (h8445 : Safe .white (position 0x70000000000c0000600606000000500000000000010000 .white)) (h7350 : Safe .white (position 0x700000000000c0000600606000000500000000000010000 .white)) (h8484 : Safe .white (position 0x700000000000000000c0000600606000000500000000000010000 .white)) (h8447 : Safe .white (position 0x70000000000000000000c0000600606000000500000000000010000 .white)) (h8487 : Safe .white (position 0x70000000000000000000000000c0000600606000000500000000000010000 .white)) (h8488 : Safe .white (position 0x700000000000000000000000000c0000600606000000500000000000010000 .white)) (h8489 : Safe .white (position 0x7000000000000000000000000000c0000600606000000500000000000010000 .white)) : Safe .white (position 0x7000000000000000000c0000600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,6),(4,5),none⟩,some (position 0x7000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(5,6),(5,5),none⟩,some (position 0x70000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(5,6),(6,5),none⟩,some (position 0x700000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(5,6),(4,6),none⟩,some (position 0x700000000000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(5,6),(6,6),none⟩,some (position 0x70000000000000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(5,6),(4,7),none⟩,some (position 0x70000000000000000000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(5,6),(5,7),none⟩,some (position 0x700000000000000000000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(5,6),(6,7),none⟩,some (position 0x7000000000000000000000000000c0000600606000000500000000000010000 .white)⟩]) (by decide) (.cons h8479 (.cons h8445 (.cons h7350 (.cons h8484 (.cons h8447 (.cons h8487 (.cons h8488 (.cons h8489 .nil))))))))

theorem step8491 (h8490 : Safe .white (position 0x7000000000000000000c0000600606000000500000000000010000 .black)) : Safe .white (position 0x7000000000000000000c0500600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x7000000000000000000c0000600606000000500000000000010000 .black)⟩]) (by decide) (.cons h8490 .nil)

theorem step8492  : Safe .white (position 0x70000000000000000000000000000c0000600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8493 (h8445 : Safe .white (position 0x70000000000c0000600606000000500000000000010000 .white)) (h7350 : Safe .white (position 0x700000000000c0000600606000000500000000000010000 .white)) (h7351 : Safe .white (position 0x7000000000000c0000600606000000500000000000010000 .white)) (h8446 : Safe .white (position 0x7000000000000000000c0000600606000000500000000000010000 .white)) (h8448 : Safe .white (position 0x700000000000000000000c0000600606000000500000000000010000 .white)) (h8488 : Safe .white (position 0x700000000000000000000000000c0000600606000000500000000000010000 .white)) (h8489 : Safe .white (position 0x7000000000000000000000000000c0000600606000000500000000000010000 .white)) (h8492 : Safe .white (position 0x70000000000000000000000000000c0000600606000000500000000000010000 .white)) : Safe .white (position 0x70000000000000000000c0000600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,6),(5,5),none⟩,some (position 0x70000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(6,5),none⟩,some (position 0x700000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(7,5),none⟩,some (position 0x7000000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(5,6),none⟩,some (position 0x7000000000000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(7,6),none⟩,some (position 0x700000000000000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(5,7),none⟩,some (position 0x700000000000000000000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(6,7),none⟩,some (position 0x7000000000000000000000000000c0000600606000000500000000000010000 .white)⟩, ⟨⟨(6,6),(7,7),none⟩,some (position 0x70000000000000000000000000000c0000600606000000500000000000010000 .white)⟩]) (by decide) (.cons h8445 (.cons h7350 (.cons h7351 (.cons h8446 (.cons h8448 (.cons h8488 (.cons h8489 (.cons h8492 .nil))))))))

end ChessBareStrategy
