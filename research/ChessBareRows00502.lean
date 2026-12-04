import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step502  : Safe .white (position 0xc070000060600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step503 (h499 : Safe .white (position 0xc000000060600066000700000004000005010000 .white)) (h500 : Safe .white (position 0xc000000060607066000000000004000005010000 .white)) (h501 : Safe .white (position 0xc000000060700066000000000004000005010000 .white)) (h391 : Safe .white (position 0xc000700060600066000000000004000005010000 .white)) (h502 : Safe .white (position 0xc070000060600066000000000004000005010000 .white)) : Safe .white (position 0xc000000060670066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0xc000000060600066000700000004000005010000 .white)⟩, ⟨⟨(4,3),(3,3),none⟩,some (position 0xc000000060607066000000000004000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0xc000000060700066000000000004000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0xc000700060600066000000000004000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0xc070000060600066000000000004000005010000 .white)⟩]) (by decide) (.cons h499 (.cons h500 (.cons h501 (.cons h391 (.cons h502 .nil)))))

theorem step504 (h503 : Safe .white (position 0xc000000060670066000000000004000005010000 .black)) : Safe .white (position 0xc000000060670066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000060670066000000000004000005010000 .black)⟩]) (by decide) (.cons h503 .nil)

theorem step505  : Safe .white (position 0xc000000060000066000700000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step506  : Safe .white (position 0xc000000060000066070000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step507  : Safe .white (position 0xc000000060070066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step508  : Safe .white (position 0xc007000060000066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step509  : Safe .white (position 0xc070000060000066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step510 (h505 : Safe .white (position 0xc000000060000066000700000004000005010000 .white)) (h506 : Safe .white (position 0xc000000060000066070000000004000005010000 .white)) (h507 : Safe .white (position 0xc000000060070066000000000004000005010000 .white)) (h508 : Safe .white (position 0xc007000060000066000000000004000005010000 .white)) (h509 : Safe .white (position 0xc070000060000066000000000004000005010000 .white)) : Safe .white (position 0xc000000060700066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc000000060000066000700000004000005010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc000000060000066070000000004000005010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc000000060070066000000000004000005010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0xc007000060000066000000000004000005010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0xc070000060000066000000000004000005010000 .white)⟩]) (by decide) (.cons h505 (.cons h506 (.cons h507 (.cons h508 (.cons h509 .nil)))))

theorem step511 (h510 : Safe .white (position 0xc000000060700066000000000004000005010000 .black)) : Safe .white (position 0xc000000060700066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000060700066000000000004000005010000 .black)⟩]) (by decide) (.cons h510 .nil)

theorem step512  : Safe .white (position 0xc000000060600066070000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step513  : Safe .white (position 0xc000000070600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step514 (h512 : Safe .white (position 0xc000000060600066070000000004000005010000 .white)) (h501 : Safe .white (position 0xc000000060700066000000000004000005010000 .white)) (h513 : Safe .white (position 0xc000000070600066000000000004000005010000 .white)) (h502 : Safe .white (position 0xc070000060600066000000000004000005010000 .white)) : Safe .white (position 0xc000000067600066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc000000060600066070000000004000005010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc000000060700066000000000004000005010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc000000070600066000000000004000005010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0xc070000060600066000000000004000005010000 .white)⟩]) (by decide) (.cons h512 (.cons h501 (.cons h513 (.cons h502 .nil))))

theorem step515 (h514 : Safe .white (position 0xc000000067600066000000000004000005010000 .black)) : Safe .white (position 0xc000000067600066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000000067600066000000000004000005010000 .black)⟩]) (by decide) (.cons h514 .nil)

theorem step516  : Safe .white (position 0x7000c000000060600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step517  : Safe .white (position 0x700000c000000060600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step518  : Safe .white (position 0x70000000000000c000000060600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step519 (h391 : Safe .white (position 0xc000700060600066000000000004000005010000 .white)) (h502 : Safe .white (position 0xc070000060600066000000000004000005010000 .white)) (h516 : Safe .white (position 0x7000c000000060600066000000000004000005010000 .white)) (h517 : Safe .white (position 0x700000c000000060600066000000000004000005010000 .white)) (h395 : Safe .white (position 0x700000000000c000000060600066000000000004000005010000 .white)) (h396 : Safe .white (position 0x7000000000000c000000060600066000000000004000005010000 .white)) (h518 : Safe .white (position 0x70000000000000c000000060600066000000000004000005010000 .white)) : Safe .white (position 0x70000c000000060600066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0xc000700060600066000000000004000005010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0xc070000060600066000000000004000005010000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x7000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x700000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x700000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x7000000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x70000000000000c000000060600066000000000004000005010000 .white)⟩]) (by decide) (.cons h391 (.cons h502 (.cons h516 (.cons h517 (.cons h395 (.cons h396 (.cons h518 .nil)))))))

theorem step520 (h519 : Safe .white (position 0x70000c000000060600066000000000004000005010000 .black)) : Safe .white (position 0x70000c000000060600066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x70000c000000060600066000000000004000005010000 .black)⟩]) (by decide) (.cons h519 .nil)

theorem step521  : Safe .white (position 0x7000000c000000060600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step522  : Safe .white (position 0x700000000000000c000000060600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step523 (h502 : Safe .white (position 0xc070000060600066000000000004000005010000 .white)) (h393 : Safe .white (position 0x70000c000000060600066000000000004000005010000 .white)) (h521 : Safe .white (position 0x7000000c000000060600066000000000004000005010000 .white)) (h396 : Safe .white (position 0x7000000000000c000000060600066000000000004000005010000 .white)) (h518 : Safe .white (position 0x70000000000000c000000060600066000000000004000005010000 .white)) (h522 : Safe .white (position 0x700000000000000c000000060600066000000000004000005010000 .white)) : Safe .white (position 0x700000c000000060600066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(5,4),none⟩,some (position 0xc070000060600066000000000004000005010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x70000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(5,5),(6,5),none⟩,some (position 0x7000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x7000000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x70000000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x700000000000000c000000060600066000000000004000005010000 .white)⟩]) (by decide) (.cons h502 (.cons h393 (.cons h521 (.cons h396 (.cons h518 (.cons h522 .nil))))))

theorem step524 (h523 : Safe .white (position 0x700000c000000060600066000000000004000005010000 .black)) : Safe .white (position 0x700000c000000060600066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x700000c000000060600066000000000004000005010000 .black)⟩]) (by decide) (.cons h523 .nil)

theorem step525  : Safe .white (position 0x70000000c000000060600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step526  : Safe .white (position 0x7000000000000000c000000060600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step527 (h502 : Safe .white (position 0xc070000060600066000000000004000005010000 .white)) (h517 : Safe .white (position 0x700000c000000060600066000000000004000005010000 .white)) (h525 : Safe .white (position 0x70000000c000000060600066000000000004000005010000 .white)) (h518 : Safe .white (position 0x70000000000000c000000060600066000000000004000005010000 .white)) (h522 : Safe .white (position 0x700000000000000c000000060600066000000000004000005010000 .white)) (h526 : Safe .white (position 0x7000000000000000c000000060600066000000000004000005010000 .white)) : Safe .white (position 0x7000000c000000060600066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0xc070000060600066000000000004000005010000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x700000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x70000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x70000000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x700000000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x7000000000000000c000000060600066000000000004000005010000 .white)⟩]) (by decide) (.cons h502 (.cons h517 (.cons h525 (.cons h518 (.cons h522 (.cons h526 .nil))))))

theorem step528 (h527 : Safe .white (position 0x7000000c000000060600066000000000004000005010000 .black)) : Safe .white (position 0x7000000c000000060600066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x7000000c000000060600066000000000004000005010000 .black)⟩]) (by decide) (.cons h527 .nil)

theorem step529 (h504 : Safe .white (position 0xc000000060670066000000000000000005410000 .white)) (h511 : Safe .white (position 0xc000000060700066000000000000000005410000 .white)) (h515 : Safe .white (position 0xc000000067600066000000000000000005410000 .white)) (h520 : Safe .white (position 0x70000c000000060600066000000000000000005410000 .white)) (h524 : Safe .white (position 0x700000c000000060600066000000000000000005410000 .white)) (h528 : Safe .white (position 0x7000000c000000060600066000000000000000005410000 .white)) : Safe .white (position 0xc070000060600066000000000000000005410000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc000000060670066000000000000000005410000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc000000060700066000000000000000005410000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0xc000000067600066000000000000000005410000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c000000060600066000000000000000005410000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c000000060600066000000000000000005410000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c000000060600066000000000000000005410000 .white)⟩]) (by decide) (.cons h504 (.cons h511 (.cons h515 (.cons h520 (.cons h524 (.cons h528 .nil))))))

theorem step530 (h529 : Safe .white (position 0xc070000060600066000000000000000005410000 .black)) : Safe .white (position 0xc0700000606000c6000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,some (position 0xc070000060600066000000000000000005410000 .black)⟩]) (by decide) (.cons h529 .nil)

theorem step531  : Safe .white (position 0xc000000060600046000706000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step532  : Safe .white (position 0xc000000060700046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step533  : Safe .white (position 0xc000700060600046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step534  : Safe .white (position 0xc070000060600046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step535 (h531 : Safe .white (position 0xc000000060600046000706000004000005010000 .white)) (h532 : Safe .white (position 0xc000000060700046000006000004000005010000 .white)) (h533 : Safe .white (position 0xc000700060600046000006000004000005010000 .white)) (h534 : Safe .white (position 0xc070000060600046000006000004000005010000 .white)) : Safe .white (position 0xc000000060670046000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0xc000000060600046000706000004000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0xc000000060700046000006000004000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0xc000700060600046000006000004000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0xc070000060600046000006000004000005010000 .white)⟩]) (by decide) (.cons h531 (.cons h532 (.cons h533 (.cons h534 .nil))))

theorem step536 (h535 : Safe .white (position 0xc000000060670046000006000004000005010000 .black)) : Safe .white (position 0xc000000060670446000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0xc000000060670046000006000004000005010000 .black)⟩]) (by decide) (.cons h535 .nil)

theorem step537  : Safe .white (position 0xc000000060000046000706000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step538  : Safe .white (position 0xc000000060000046070006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step539  : Safe .white (position 0xc000000060070046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step540  : Safe .white (position 0xc007000060000046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step541  : Safe .white (position 0xc070000060000046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step542 (h537 : Safe .white (position 0xc000000060000046000706000004000005010000 .white)) (h538 : Safe .white (position 0xc000000060000046070006000004000005010000 .white)) (h539 : Safe .white (position 0xc000000060070046000006000004000005010000 .white)) (h540 : Safe .white (position 0xc007000060000046000006000004000005010000 .white)) (h541 : Safe .white (position 0xc070000060000046000006000004000005010000 .white)) : Safe .white (position 0xc000000060700046000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc000000060000046000706000004000005010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc000000060000046070006000004000005010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc000000060070046000006000004000005010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0xc007000060000046000006000004000005010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0xc070000060000046000006000004000005010000 .white)⟩]) (by decide) (.cons h537 (.cons h538 (.cons h539 (.cons h540 (.cons h541 .nil)))))

theorem step543 (h542 : Safe .white (position 0xc000000060700046000006000004000005010000 .black)) : Safe .white (position 0xc000000060700446000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0xc000000060700046000006000004000005010000 .black)⟩]) (by decide) (.cons h542 .nil)

theorem step544  : Safe .white (position 0x40000000000000c000000060600046070006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step545  : Safe .white (position 0x40000000000000c000000060700046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step546  : Safe .white (position 0x40000000000000c000000070600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step547  : Safe .white (position 0x40000000000000c070000060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step548 (h544 : Safe .white (position 0x40000000000000c000000060600046070006000000000005010000 .white)) (h545 : Safe .white (position 0x40000000000000c000000060700046000006000000000005010000 .white)) (h546 : Safe .white (position 0x40000000000000c000000070600046000006000000000005010000 .white)) (h547 : Safe .white (position 0x40000000000000c070000060600046000006000000000005010000 .white)) : Safe .white (position 0x40000000000000c000000067600046000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x40000000000000c000000060600046070006000000000005010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x40000000000000c000000060700046000006000000000005010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x40000000000000c000000070600046000006000000000005010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x40000000000000c070000060600046000006000000000005010000 .white)⟩]) (by decide) (.cons h544 (.cons h545 (.cons h546 (.cons h547 .nil))))

theorem step549 (h548 : Safe .white (position 0x40000000000000c000000067600046000006000000000005010000 .black)) : Safe .white (position 0xc000000067600446000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(5,6),none⟩,some (position 0x40000000000000c000000067600046000006000000000005010000 .black)⟩]) (by decide) (.cons h548 .nil)

theorem step550  : Safe .white (position 0x70000c000000060600046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step551  : Safe .white (position 0x7000000c000000060600046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step552  : Safe .white (position 0x70000000000000c000000060600046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step553  : Safe .white (position 0x700000000000000c000000060600046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step554 (h534 : Safe .white (position 0xc070000060600046000006000004000005010000 .white)) (h550 : Safe .white (position 0x70000c000000060600046000006000004000005010000 .white)) (h551 : Safe .white (position 0x7000000c000000060600046000006000004000005010000 .white)) (h552 : Safe .white (position 0x70000000000000c000000060600046000006000004000005010000 .white)) (h553 : Safe .white (position 0x700000000000000c000000060600046000006000004000005010000 .white)) : Safe .white (position 0x700000c000000060600046000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(5,4),none⟩,some (position 0xc070000060600046000006000004000005010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x70000c000000060600046000006000004000005010000 .white)⟩, ⟨⟨(5,5),(6,5),none⟩,some (position 0x7000000c000000060600046000006000004000005010000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x70000000000000c000000060600046000006000004000005010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x700000000000000c000000060600046000006000004000005010000 .white)⟩]) (by decide) (.cons h534 (.cons h550 (.cons h551 (.cons h552 (.cons h553 .nil)))))

theorem step555 (h554 : Safe .white (position 0x700000c000000060600046000006000004000005010000 .black)) : Safe .white (position 0x700000c000000060600446000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0x700000c000000060600046000006000004000005010000 .black)⟩]) (by decide) (.cons h554 .nil)

theorem step556  : Safe .white (position 0x700000c000000060600046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step557  : Safe .white (position 0x70000000c000000060600046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step558  : Safe .white (position 0x7000000000000000c000000060600046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step559 (h534 : Safe .white (position 0xc070000060600046000006000004000005010000 .white)) (h556 : Safe .white (position 0x700000c000000060600046000006000004000005010000 .white)) (h557 : Safe .white (position 0x70000000c000000060600046000006000004000005010000 .white)) (h552 : Safe .white (position 0x70000000000000c000000060600046000006000004000005010000 .white)) (h553 : Safe .white (position 0x700000000000000c000000060600046000006000004000005010000 .white)) (h558 : Safe .white (position 0x7000000000000000c000000060600046000006000004000005010000 .white)) : Safe .white (position 0x7000000c000000060600046000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0xc070000060600046000006000004000005010000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x700000c000000060600046000006000004000005010000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x70000000c000000060600046000006000004000005010000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x70000000000000c000000060600046000006000004000005010000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x700000000000000c000000060600046000006000004000005010000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x7000000000000000c000000060600046000006000004000005010000 .white)⟩]) (by decide) (.cons h534 (.cons h556 (.cons h557 (.cons h552 (.cons h553 (.cons h558 .nil))))))

theorem step560 (h559 : Safe .white (position 0x7000000c000000060600046000006000004000005010000 .black)) : Safe .white (position 0x7000000c000000060600446000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(4,1),none⟩,some (position 0x7000000c000000060600046000006000004000005010000 .black)⟩]) (by decide) (.cons h559 .nil)

theorem step561 (h536 : Safe .white (position 0xc000000060670446000006000000000005010000 .white)) (h543 : Safe .white (position 0xc000000060700446000006000000000005010000 .white)) (h549 : Safe .white (position 0xc000000067600446000006000000000005010000 .white)) (h555 : Safe .white (position 0x700000c000000060600446000006000000000005010000 .white)) (h560 : Safe .white (position 0x7000000c000000060600446000006000000000005010000 .white)) : Safe .white (position 0xc070000060600446000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc000000060670446000006000000000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc000000060700446000006000000000005010000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0xc000000067600446000006000000000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c000000060600446000006000000000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c000000060600446000006000000000005010000 .white)⟩]) (by decide) (.cons h536 (.cons h543 (.cons h549 (.cons h555 (.cons h560 .nil)))))

theorem step562 (h561 : Safe .white (position 0xc070000060600446000006000000000005010000 .black)) : Safe .white (position 0xc070000060600c46000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(2,3),none⟩,some (position 0xc070000060600446000006000000000005010000 .black)⟩]) (by decide) (.cons h561 .nil)

theorem step563 (h444 : Safe .white (position 0xc0000c0060670046000006000000000005410000 .white)) (h463 : Safe .white (position 0xc0000c0060700046000006000000000005410000 .white)) (h473 : Safe .white (position 0xc0000c0067600046000006000000000005410000 .white)) (h482 : Safe .white (position 0x70000c0000c0060600046000006000000000005410000 .white)) (h492 : Safe .white (position 0x700000c0000c0060600046000006000000000005410000 .white)) (h498 : Safe .white (position 0x7000000c0000c0060600046000006000000000005410000 .white)) (h530 : Safe .white (position 0xc0700000606000c6000006000000000005410000 .white)) (h562 : Safe .white (position 0xc070000060600c46000006000000000005410000 .white)) : Safe .white (position 0xc0700c0060600046000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc0000c0060670046000006000000000005410000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc0000c0060700046000006000000000005410000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0xc0000c0067600046000006000000000005410000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c0000c0060600046000006000000000005410000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c0000c0060600046000006000000000005410000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c0000c0060600046000006000000000005410000 .white)⟩, ⟨⟨(2,4),(1,3),none⟩,some (position 0xc0700000606000c6000006000000000005410000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0xc070000060600c46000006000000000005410000 .white)⟩]) (by decide) (.cons h444 (.cons h463 (.cons h473 (.cons h482 (.cons h492 (.cons h498 (.cons h530 (.cons h562 .nil))))))))

theorem step564 (h563 : Safe .white (position 0xc0700c0060600046000006000000000005410000 .black)) : Safe .white (position 0xc0700c0460600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,3),none⟩,some (position 0xc0700c0060600046000006000000000005410000 .black)⟩]) (by decide) (.cons h563 .nil)

theorem step565 (h439 : Safe .white (position 0xc000040060700006000006000004000005010000 .white)) (h370 : Safe .white (position 0xc000740060600006000006000004000005010000 .white)) (h376 : Safe .white (position 0xc070040060600006000006000004000005010000 .white)) : Safe .white (position 0xc000040060670006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(5,3),none⟩,some (position 0xc000040060700006000006000004000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0xc000740060600006000006000004000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0xc070040060600006000006000004000005010000 .white)⟩]) (by decide) (.cons h439 (.cons h370 (.cons h376 .nil)))

theorem step566 (h565 : Safe .white (position 0xc000040060670006000006000004000005010000 .black)) : Safe .white (position 0xc000040060670006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000040060670006000006000004000005010000 .black)⟩]) (by decide) (.cons h565 .nil)

theorem step567  : Safe .white (position 0xc000700060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step568  : Safe .white (position 0x70c000000060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step569  : Safe .white (position 0x700c000000060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step570  : Safe .white (position 0x7000c000000060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step571 (h567 : Safe .white (position 0xc000700060600006000006000004000005010000 .white)) (h568 : Safe .white (position 0x70c000000060600006000006000004000005010000 .white)) (h569 : Safe .white (position 0x700c000000060600006000006000004000005010000 .white)) (h570 : Safe .white (position 0x7000c000000060600006000006000004000005010000 .white)) : Safe .white (position 0xc000070060600006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(2,4),(3,4),none⟩,some (position 0xc000700060600006000006000004000005010000 .white)⟩, ⟨⟨(2,4),(1,5),none⟩,some (position 0x70c000000060600006000006000004000005010000 .white)⟩, ⟨⟨(2,4),(2,5),none⟩,some (position 0x700c000000060600006000006000004000005010000 .white)⟩, ⟨⟨(2,4),(3,5),none⟩,some (position 0x7000c000000060600006000006000004000005010000 .white)⟩]) (by decide) (.cons h567 (.cons h568 (.cons h569 (.cons h570 .nil))))

theorem step572 (h571 : Safe .white (position 0xc000070060600006000006000004000005010000 .black)) : Safe .white (position 0xc000070060600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000070060600006000006000004000005010000 .black)⟩]) (by decide) (.cons h571 .nil)

theorem step573 (h374 : Safe .white (position 0x700c000040060600006000006000004000005010000 .black)) : Safe .white (position 0x700c000040060600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x700c000040060600006000006000004000005010000 .black)⟩]) (by decide) (.cons h374 .nil)

theorem step574 (h566 : Safe .white (position 0xc000040060670006000006000000000005410000 .white)) (h572 : Safe .white (position 0xc000070060600006000006000000000005410000 .white)) (h573 : Safe .white (position 0x700c000040060600006000006000000000005410000 .white)) (h483 : Safe .white (position 0x70000c000040060600006000006000000000005410000 .white)) : Safe .white (position 0xc000740060600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0xc000040060670006000006000000000005410000 .white)⟩, ⟨⟨(3,4),(2,4),none⟩,some (position 0xc000070060600006000006000000000005410000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x700c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x70000c000040060600006000006000000000005410000 .white)⟩]) (by decide) (.cons h566 (.cons h572 (.cons h573 (.cons h483 .nil))))

theorem step575 (h574 : Safe .white (position 0xc000740060600006000006000000000005410000 .black)) : Safe .white (position 0xc0007c0060600046000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,some (position 0xc000740060600006000006000000000005410000 .black)⟩]) (by decide) (.cons h574 .nil)

theorem step576  : Safe .white (position 0x70000000000000000c000040060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step577 (h366 : Safe .white (position 0x700c000040060600006000006000004000005010000 .white)) (h372 : Safe .white (position 0x70000000000c000040060600006000006000004000005010000 .white)) (h576 : Safe .white (position 0x70000000000000000c000040060600006000006000004000005010000 .white)) (h381 : Safe .white (position 0x700000000000000000c000040060600006000006000004000005010000 .white)) (h382 : Safe .white (position 0x7000000000000000000c000040060600006000006000004000005010000 .white)) : Safe .white (position 0x7000000000c000040060600006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(1,6),(2,5),none⟩,some (position 0x700c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(1,6),(2,6),none⟩,some (position 0x70000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(1,6),(0,7),none⟩,some (position 0x70000000000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(1,6),(1,7),none⟩,some (position 0x700000000000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(1,6),(2,7),none⟩,some (position 0x7000000000000000000c000040060600006000006000004000005010000 .white)⟩]) (by decide) (.cons h366 (.cons h372 (.cons h576 (.cons h381 (.cons h382 .nil)))))

theorem step578 (h577 : Safe .white (position 0x7000000000c000040060600006000006000004000005010000 .black)) : Safe .white (position 0x7000000000c000040060600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x7000000000c000040060600006000006000004000005010000 .black)⟩]) (by decide) (.cons h577 .nil)

theorem step579 (h384 : Safe .white (position 0x70000000000c000040060600006000006000004000005010000 .black)) : Safe .white (position 0x70000000000c000040060600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x70000000000c000040060600006000006000004000005010000 .black)⟩]) (by decide) (.cons h384 .nil)

theorem step580 (h572 : Safe .white (position 0xc000070060600006000006000000000005410000 .white)) (h438 : Safe .white (position 0xc000740060600006000006000000000005410000 .white)) (h578 : Safe .white (position 0x7000000000c000040060600006000006000000000005410000 .white)) (h579 : Safe .white (position 0x70000000000c000040060600006000006000000000005410000 .white)) (h477 : Safe .white (position 0x700000000000c000040060600006000006000000000005410000 .white)) : Safe .white (position 0x700c000040060600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(2,5),(2,4),none⟩,some (position 0xc000070060600006000006000000000005410000 .white)⟩, ⟨⟨(2,5),(3,4),none⟩,some (position 0xc000740060600006000006000000000005410000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x7000000000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x70000000000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x700000000000c000040060600006000006000000000005410000 .white)⟩]) (by decide) (.cons h572 (.cons h438 (.cons h578 (.cons h579 (.cons h477 .nil)))))

theorem step581 (h580 : Safe .white (position 0x700c000040060600006000006000000000005410000 .black)) : Safe .white (position 0x700c0000c0060600046000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,some (position 0x700c000040060600006000006000000000005410000 .black)⟩]) (by decide) (.cons h580 .nil)

theorem step582 (h371 : Safe .white (position 0x7000000000c000040060600006000006000004000005010000 .white)) (h372 : Safe .white (position 0x70000000000c000040060600006000006000004000005010000 .white)) (h576 : Safe .white (position 0x70000000000000000c000040060600006000006000004000005010000 .white)) (h382 : Safe .white (position 0x7000000000000000000c000040060600006000006000004000005010000 .white)) : Safe .white (position 0x700000000000000000c000040060600006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(1,7),(1,6),none⟩,some (position 0x7000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(1,7),(2,6),none⟩,some (position 0x70000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(1,7),(0,7),none⟩,some (position 0x70000000000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(1,7),(2,7),none⟩,some (position 0x7000000000000000000c000040060600006000006000004000005010000 .white)⟩]) (by decide) (.cons h371 (.cons h372 (.cons h576 (.cons h382 .nil))))

theorem step583 (h582 : Safe .white (position 0x700000000000000000c000040060600006000006000004000005010000 .black)) : Safe .white (position 0x700000000000000000c000040060600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x700000000000000000c000040060600006000006000004000005010000 .black)⟩]) (by decide) (.cons h582 .nil)

theorem step584 (h371 : Safe .white (position 0x7000000000c000040060600006000006000004000005010000 .white)) (h372 : Safe .white (position 0x70000000000c000040060600006000006000004000005010000 .white)) (h373 : Safe .white (position 0x700000000000c000040060600006000006000004000005010000 .white)) (h381 : Safe .white (position 0x700000000000000000c000040060600006000006000004000005010000 .white)) (h383 : Safe .white (position 0x70000000000000000000c000040060600006000006000004000005010000 .white)) : Safe .white (position 0x7000000000000000000c000040060600006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(2,7),(1,6),none⟩,some (position 0x7000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(2,7),(2,6),none⟩,some (position 0x70000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(2,7),(3,6),none⟩,some (position 0x700000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(2,7),(1,7),none⟩,some (position 0x700000000000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(2,7),(3,7),none⟩,some (position 0x70000000000000000000c000040060600006000006000004000005010000 .white)⟩]) (by decide) (.cons h371 (.cons h372 (.cons h373 (.cons h381 (.cons h383 .nil)))))

theorem step585 (h584 : Safe .white (position 0x7000000000000000000c000040060600006000006000004000005010000 .black)) : Safe .white (position 0x7000000000000000000c000040060600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x7000000000000000000c000040060600006000006000004000005010000 .black)⟩]) (by decide) (.cons h584 .nil)

theorem step586 (h372 : Safe .white (position 0x70000000000c000040060600006000006000004000005010000 .white)) (h373 : Safe .white (position 0x700000000000c000040060600006000006000004000005010000 .white)) (h382 : Safe .white (position 0x7000000000000000000c000040060600006000006000004000005010000 .white)) (h386 : Safe .white (position 0x700000000000000000000c000040060600006000006000004000005010000 .white)) : Safe .white (position 0x70000000000000000000c000040060600006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,7),(2,6),none⟩,some (position 0x70000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(3,7),(3,6),none⟩,some (position 0x700000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(3,7),(2,7),none⟩,some (position 0x7000000000000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(3,7),(4,7),none⟩,some (position 0x700000000000000000000c000040060600006000006000004000005010000 .white)⟩]) (by decide) (.cons h372 (.cons h373 (.cons h382 (.cons h386 .nil))))

theorem step587 (h586 : Safe .white (position 0x70000000000000000000c000040060600006000006000004000005010000 .black)) : Safe .white (position 0x70000000000000000000c000040060600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x70000000000000000000c000040060600006000006000004000005010000 .black)⟩]) (by decide) (.cons h586 .nil)

theorem step588 (h573 : Safe .white (position 0x700c000040060600006000006000000000005410000 .white)) (h578 : Safe .white (position 0x7000000000c000040060600006000006000000000005410000 .white)) (h477 : Safe .white (position 0x700000000000c000040060600006000006000000000005410000 .white)) (h583 : Safe .white (position 0x700000000000000000c000040060600006000006000000000005410000 .white)) (h585 : Safe .white (position 0x7000000000000000000c000040060600006000006000000000005410000 .white)) (h587 : Safe .white (position 0x70000000000000000000c000040060600006000006000000000005410000 .white)) : Safe .white (position 0x70000000000c000040060600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(2,6),(2,5),none⟩,some (position 0x700c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(2,6),(1,6),none⟩,some (position 0x7000000000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x700000000000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x700000000000000000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(2,6),(2,7),none⟩,some (position 0x7000000000000000000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x70000000000000000000c000040060600006000006000000000005410000 .white)⟩]) (by decide) (.cons h573 (.cons h578 (.cons h477 (.cons h583 (.cons h585 (.cons h587 .nil))))))

theorem step589 (h588 : Safe .white (position 0x70000000000c000040060600006000006000000000005410000 .black)) : Safe .white (position 0x70000000000c0000c0060600046000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,some (position 0x70000000000c000040060600006000006000000000005410000 .black)⟩]) (by decide) (.cons h588 .nil)

theorem step590 (h373 : Safe .white (position 0x700000000000c000040060600006000006000004000005010000 .white)) (h378 : Safe .white (position 0x70000000000000c000040060600006000006000004000005010000 .white)) (h383 : Safe .white (position 0x70000000000000000000c000040060600006000006000004000005010000 .white)) : Safe .white (position 0x700000000000000000000c000040060600006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,7),(3,6),none⟩,some (position 0x700000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(4,7),(5,6),none⟩,some (position 0x70000000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(4,7),(3,7),none⟩,some (position 0x70000000000000000000c000040060600006000006000004000005010000 .white)⟩]) (by decide) (.cons h373 (.cons h378 (.cons h383 .nil)))

theorem step591 (h590 : Safe .white (position 0x700000000000000000000c000040060600006000006000004000005010000 .black)) : Safe .white (position 0x700000000000000000000c000040060600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x700000000000000000000c000040060600006000006000004000005010000 .black)⟩]) (by decide) (.cons h590 .nil)

theorem step592 (h573 : Safe .white (position 0x700c000040060600006000006000000000005410000 .white)) (h483 : Safe .white (position 0x70000c000040060600006000006000000000005410000 .white)) (h579 : Safe .white (position 0x70000000000c000040060600006000006000000000005410000 .white)) (h585 : Safe .white (position 0x7000000000000000000c000040060600006000006000000000005410000 .white)) (h587 : Safe .white (position 0x70000000000000000000c000040060600006000006000000000005410000 .white)) (h591 : Safe .white (position 0x700000000000000000000c000040060600006000006000000000005410000 .white)) : Safe .white (position 0x700000000000c000040060600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,5),none⟩,some (position 0x700c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x70000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x70000000000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(3,6),(2,7),none⟩,some (position 0x7000000000000000000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x70000000000000000000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(3,6),(4,7),none⟩,some (position 0x700000000000000000000c000040060600006000006000000000005410000 .white)⟩]) (by decide) (.cons h573 (.cons h483 (.cons h579 (.cons h585 (.cons h587 (.cons h591 .nil))))))

theorem step593 (h592 : Safe .white (position 0x700000000000c000040060600006000006000000000005410000 .black)) : Safe .white (position 0x700000000000c0000c0060600046000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,some (position 0x700000000000c000040060600006000006000000000005410000 .black)⟩]) (by decide) (.cons h592 .nil)

theorem step594 (h483 : Safe .white (position 0x70000c000040060600006000006000000000005410000 .white)) (h476 : Safe .white (position 0x700000c000040060600006000006000000000005410000 .white)) (h477 : Safe .white (position 0x700000000000c000040060600006000006000000000005410000 .white)) (h480 : Safe .white (position 0x70000000000000c000040060600006000006000000000005410000 .white)) (h587 : Safe .white (position 0x70000000000000000000c000040060600006000006000000000005410000 .white)) (h591 : Safe .white (position 0x700000000000000000000c000040060600006000006000000000005410000 .white)) : Safe .white (position 0x7000000000000c000040060600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(4,6),(4,5),none⟩,some (position 0x70000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(4,6),(5,5),none⟩,some (position 0x700000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(4,6),(3,6),none⟩,some (position 0x700000000000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(4,6),(5,6),none⟩,some (position 0x70000000000000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(4,6),(3,7),none⟩,some (position 0x70000000000000000000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(4,6),(4,7),none⟩,some (position 0x700000000000000000000c000040060600006000006000000000005410000 .white)⟩]) (by decide) (.cons h483 (.cons h476 (.cons h477 (.cons h480 (.cons h587 (.cons h591 .nil))))))

theorem step595 (h594 : Safe .white (position 0x7000000000000c000040060600006000006000000000005410000 .black)) : Safe .white (position 0x7000000000000c0000c0060600046000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,some (position 0x7000000000000c000040060600006000006000000000005410000 .black)⟩]) (by decide) (.cons h594 .nil)

theorem step596  : Safe .white (position 0xc000000060670066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step597 (h500 : Safe .white (position 0xc000000060607066000000000004000005010000 .white)) (h596 : Safe .white (position 0xc000000060670066000000000004000005010000 .white)) (h392 : Safe .white (position 0x700c000000060600066000000000004000005010000 .white)) (h516 : Safe .white (position 0x7000c000000060600066000000000004000005010000 .white)) (h393 : Safe .white (position 0x70000c000000060600066000000000004000005010000 .white)) : Safe .white (position 0xc000700060600066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(3,3),none⟩,some (position 0xc000000060607066000000000004000005010000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0xc000000060670066000000000004000005010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x700c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x7000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x70000c000000060600066000000000004000005010000 .white)⟩]) (by decide) (.cons h500 (.cons h596 (.cons h392 (.cons h516 (.cons h393 .nil)))))

theorem step598 (h597 : Safe .white (position 0xc000700060600066000000000004000005010000 .black)) : Safe .white (position 0xc000700060600066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000700060600066000000000004000005010000 .black)⟩]) (by decide) (.cons h597 .nil)

theorem step599  : Safe .white (position 0x70c000000060600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step600  : Safe .white (position 0x7000000000c000000060600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step601 (h391 : Safe .white (position 0xc000700060600066000000000004000005010000 .white)) (h599 : Safe .white (position 0x70c000000060600066000000000004000005010000 .white)) (h516 : Safe .white (position 0x7000c000000060600066000000000004000005010000 .white)) (h600 : Safe .white (position 0x7000000000c000000060600066000000000004000005010000 .white)) (h394 : Safe .white (position 0x70000000000c000000060600066000000000004000005010000 .white)) (h395 : Safe .white (position 0x700000000000c000000060600066000000000004000005010000 .white)) : Safe .white (position 0x700c000000060600066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(3,4),none⟩,some (position 0xc000700060600066000000000004000005010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x70c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x7000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x7000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x70000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x700000000000c000000060600066000000000004000005010000 .white)⟩]) (by decide) (.cons h391 (.cons h599 (.cons h516 (.cons h600 (.cons h394 (.cons h395 .nil))))))

theorem step602 (h601 : Safe .white (position 0x700c000000060600066000000000004000005010000 .black)) : Safe .white (position 0x700c000000060600066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x700c000000060600066000000000004000005010000 .black)⟩]) (by decide) (.cons h601 .nil)

theorem step603  : Safe .white (position 0x700000000000000000c000000060600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step604  : Safe .white (position 0x7000000000000000000c000000060600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step605  : Safe .white (position 0x70000000000000000000c000000060600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step606 (h599 : Safe .white (position 0x70c000000060600066000000000004000005010000 .white)) (h392 : Safe .white (position 0x700c000000060600066000000000004000005010000 .white)) (h516 : Safe .white (position 0x7000c000000060600066000000000004000005010000 .white)) (h600 : Safe .white (position 0x7000000000c000000060600066000000000004000005010000 .white)) (h395 : Safe .white (position 0x700000000000c000000060600066000000000004000005010000 .white)) (h603 : Safe .white (position 0x700000000000000000c000000060600066000000000004000005010000 .white)) (h604 : Safe .white (position 0x7000000000000000000c000000060600066000000000004000005010000 .white)) (h605 : Safe .white (position 0x70000000000000000000c000000060600066000000000004000005010000 .white)) : Safe .white (position 0x70000000000c000000060600066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(1,5),none⟩,some (position 0x70c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(2,6),(2,5),none⟩,some (position 0x700c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(2,6),(3,5),none⟩,some (position 0x7000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(2,6),(1,6),none⟩,some (position 0x7000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x700000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x700000000000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(2,6),(2,7),none⟩,some (position 0x7000000000000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x70000000000000000000c000000060600066000000000004000005010000 .white)⟩]) (by decide) (.cons h599 (.cons h392 (.cons h516 (.cons h600 (.cons h395 (.cons h603 (.cons h604 (.cons h605 .nil))))))))

theorem step607 (h606 : Safe .white (position 0x70000000000c000000060600066000000000004000005010000 .black)) : Safe .white (position 0x70000000000c000000060600066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x70000000000c000000060600066000000000004000005010000 .black)⟩]) (by decide) (.cons h606 .nil)

theorem step608  : Safe .white (position 0x700000000000000000000c000000060600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step609 (h392 : Safe .white (position 0x700c000000060600066000000000004000005010000 .white)) (h516 : Safe .white (position 0x7000c000000060600066000000000004000005010000 .white)) (h393 : Safe .white (position 0x70000c000000060600066000000000004000005010000 .white)) (h394 : Safe .white (position 0x70000000000c000000060600066000000000004000005010000 .white)) (h396 : Safe .white (position 0x7000000000000c000000060600066000000000004000005010000 .white)) (h604 : Safe .white (position 0x7000000000000000000c000000060600066000000000004000005010000 .white)) (h605 : Safe .white (position 0x70000000000000000000c000000060600066000000000004000005010000 .white)) (h608 : Safe .white (position 0x700000000000000000000c000000060600066000000000004000005010000 .white)) : Safe .white (position 0x700000000000c000000060600066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,5),none⟩,some (position 0x700c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(3,6),(3,5),none⟩,some (position 0x7000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x70000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x70000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(3,6),(4,6),none⟩,some (position 0x7000000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(3,6),(2,7),none⟩,some (position 0x7000000000000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x70000000000000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(3,6),(4,7),none⟩,some (position 0x700000000000000000000c000000060600066000000000004000005010000 .white)⟩]) (by decide) (.cons h392 (.cons h516 (.cons h393 (.cons h394 (.cons h396 (.cons h604 (.cons h605 (.cons h608 .nil))))))))

theorem step610 (h609 : Safe .white (position 0x700000000000c000000060600066000000000004000005010000 .black)) : Safe .white (position 0x700000000000c000000060600066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x700000000000c000000060600066000000000004000005010000 .black)⟩]) (by decide) (.cons h609 .nil)

theorem step611  : Safe .white (position 0x7000000000000000000000c000000060600066000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step612 (h516 : Safe .white (position 0x7000c000000060600066000000000004000005010000 .white)) (h393 : Safe .white (position 0x70000c000000060600066000000000004000005010000 .white)) (h517 : Safe .white (position 0x700000c000000060600066000000000004000005010000 .white)) (h395 : Safe .white (position 0x700000000000c000000060600066000000000004000005010000 .white)) (h518 : Safe .white (position 0x70000000000000c000000060600066000000000004000005010000 .white)) (h605 : Safe .white (position 0x70000000000000000000c000000060600066000000000004000005010000 .white)) (h608 : Safe .white (position 0x700000000000000000000c000000060600066000000000004000005010000 .white)) (h611 : Safe .white (position 0x7000000000000000000000c000000060600066000000000004000005010000 .white)) : Safe .white (position 0x7000000000000c000000060600066000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,6),(3,5),none⟩,some (position 0x7000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(4,6),(4,5),none⟩,some (position 0x70000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(4,6),(5,5),none⟩,some (position 0x700000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(4,6),(3,6),none⟩,some (position 0x700000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(4,6),(5,6),none⟩,some (position 0x70000000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(4,6),(3,7),none⟩,some (position 0x70000000000000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(4,6),(4,7),none⟩,some (position 0x700000000000000000000c000000060600066000000000004000005010000 .white)⟩, ⟨⟨(4,6),(5,7),none⟩,some (position 0x7000000000000000000000c000000060600066000000000004000005010000 .white)⟩]) (by decide) (.cons h516 (.cons h393 (.cons h517 (.cons h395 (.cons h518 (.cons h605 (.cons h608 (.cons h611 .nil))))))))

theorem step613 (h612 : Safe .white (position 0x7000000000000c000000060600066000000000004000005010000 .black)) : Safe .white (position 0x7000000000000c000000060600066000000000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x7000000000000c000000060600066000000000004000005010000 .black)⟩]) (by decide) (.cons h612 .nil)

theorem step614 (h598 : Safe .white (position 0xc000700060600066000000000000000005410000 .white)) (h602 : Safe .white (position 0x700c000000060600066000000000000000005410000 .white)) (h520 : Safe .white (position 0x70000c000000060600066000000000000000005410000 .white)) (h607 : Safe .white (position 0x70000000000c000000060600066000000000000000005410000 .white)) (h610 : Safe .white (position 0x700000000000c000000060600066000000000000000005410000 .white)) (h613 : Safe .white (position 0x7000000000000c000000060600066000000000000000005410000 .white)) : Safe .white (position 0x7000c000000060600066000000000000000005410000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0xc000700060600066000000000000000005410000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x700c000000060600066000000000000000005410000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x70000c000000060600066000000000000000005410000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x70000000000c000000060600066000000000000000005410000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x700000000000c000000060600066000000000000000005410000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x7000000000000c000000060600066000000000000000005410000 .white)⟩]) (by decide) (.cons h598 (.cons h602 (.cons h520 (.cons h607 (.cons h610 (.cons h613 .nil))))))

theorem step615 (h614 : Safe .white (position 0x7000c000000060600066000000000000000005410000 .black)) : Safe .white (position 0x7000c0000000606000c6000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,some (position 0x7000c000000060600066000000000000000005410000 .black)⟩]) (by decide) (.cons h614 .nil)

theorem step616 (h575 : Safe .white (position 0xc0007c0060600046000006000000000005410000 .white)) (h581 : Safe .white (position 0x700c0000c0060600046000006000000000005410000 .white)) (h482 : Safe .white (position 0x70000c0000c0060600046000006000000000005410000 .white)) (h589 : Safe .white (position 0x70000000000c0000c0060600046000006000000000005410000 .white)) (h593 : Safe .white (position 0x700000000000c0000c0060600046000006000000000005410000 .white)) (h595 : Safe .white (position 0x7000000000000c0000c0060600046000006000000000005410000 .white)) (h615 : Safe .white (position 0x7000c0000000606000c6000006000000000005410000 .white)) : Safe .white (position 0x7000c0000c0060600046000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0xc0007c0060600046000006000000000005410000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x700c0000c0060600046000006000000000005410000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x70000c0000c0060600046000006000000000005410000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x70000000000c0000c0060600046000006000000000005410000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x700000000000c0000c0060600046000006000000000005410000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x7000000000000c0000c0060600046000006000000000005410000 .white)⟩, ⟨⟨(2,4),(1,3),none⟩,some (position 0x7000c0000000606000c6000006000000000005410000 .white)⟩]) (by decide) (.cons h575 (.cons h581 (.cons h482 (.cons h589 (.cons h593 (.cons h595 (.cons h615 .nil)))))))

theorem step617 (h616 : Safe .white (position 0x7000c0000c0060600046000006000000000005410000 .black)) : Safe .white (position 0x7000c0000c0460600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,3),none⟩,some (position 0x7000c0000c0060600046000006000000000005410000 .black)⟩]) (by decide) (.cons h616 .nil)

theorem step618  : Safe .white (position 0xc000040060600006070006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step619 (h618 : Safe .white (position 0xc000040060600006070006000004000005010000 .white)) (h439 : Safe .white (position 0xc000040060700006000006000004000005010000 .white)) (h466 : Safe .white (position 0xc000040070600006000006000004000005010000 .white)) (h376 : Safe .white (position 0xc070040060600006000006000004000005010000 .white)) : Safe .white (position 0xc000040067600006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc000040060600006070006000004000005010000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc000040060700006000006000004000005010000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc000040070600006000006000004000005010000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0xc070040060600006000006000004000005010000 .white)⟩]) (by decide) (.cons h618 (.cons h439 (.cons h466 (.cons h376 .nil))))

theorem step620 (h619 : Safe .white (position 0xc000040067600006000006000004000005010000 .black)) : Safe .white (position 0xc000040067600006000006000000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc000040067600006000006000004000005010000 .black)⟩]) (by decide) (.cons h619 .nil)

theorem step621 (h566 : Safe .white (position 0xc000040060670006000006000000000005410000 .white)) (h437 : Safe .white (position 0xc000040060700006000006000000000005410000 .white)) (h620 : Safe .white (position 0xc000040067600006000006000000000005410000 .white)) (h483 : Safe .white (position 0x70000c000040060600006000006000000000005410000 .white)) (h476 : Safe .white (position 0x700000c000040060600006000006000000000005410000 .white)) (h487 : Safe .white (position 0x7000000c000040060600006000006000000000005410000 .white)) : Safe .white (position 0xc070040060600006000006000000000005410000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc000040060670006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc000040060700006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0xc000040067600006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000c000040060600006000006000000000005410000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000c000040060600006000006000000000005410000 .white)⟩]) (by decide) (.cons h566 (.cons h437 (.cons h620 (.cons h483 (.cons h476 (.cons h487 .nil))))))

end ChessBareStrategy
