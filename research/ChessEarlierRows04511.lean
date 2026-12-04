import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step4511 (h4506 : Safe .white (position 0x46000c0060000605000000060000070000010000 .white)) (h4507 : Safe .white (position 0x46000c0060000605000700060000000000010000 .white)) (h4508 : Safe .white (position 0x46000c0060000705000000060000000000010000 .white)) (h4509 : Safe .white (position 0x46000c0060007605000000060000000000010000 .white)) (h4510 : Safe .white (position 0x46000c0060070605000000060000000000010000 .white)) : Safe .white (position 0x46000c0060000605000070060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x46000c0060000605000000060000070000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x46000c0060000605000700060000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x46000c0060000705000000060000000000010000 .white)⟩, ⟨⟨(3,2),(3,3),none⟩,some (position 0x46000c0060007605000000060000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x46000c0060070605000000060000000000010000 .white)⟩]) (by decide) (.cons h4506 (.cons h4507 (.cons h4508 (.cons h4509 (.cons h4510 .nil)))))

theorem step4512 (h4511 : Safe .white (position 0x46000c0060000605000070060000000000010000 .black)) : Safe .white (position 0x46000c0060000600000075060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x46000c0060000605000070060000000000010000 .black)⟩]) (by decide) (.cons h4511 .nil)

theorem step4513  : Safe .white (position 0x46000c0060000605000070060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4514  : Safe .white (position 0x46000c0060700605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4515 (h4513 : Safe .white (position 0x46000c0060000605000070060000000000010000 .white)) (h4509 : Safe .white (position 0x46000c0060007605000000060000000000010000 .white)) (h4510 : Safe .white (position 0x46000c0060070605000000060000000000010000 .white)) (h4514 : Safe .white (position 0x46000c0060700605000000060000000000010000 .white)) : Safe .white (position 0x46000c0060000605000700060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x46000c0060000605000070060000000000010000 .white)⟩, ⟨⟨(4,2),(3,3),none⟩,some (position 0x46000c0060007605000000060000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x46000c0060070605000000060000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x46000c0060700605000000060000000000010000 .white)⟩]) (by decide) (.cons h4513 (.cons h4509 (.cons h4510 (.cons h4514 .nil))))

theorem step4516 (h4515 : Safe .white (position 0x46000c0060000605000700060000000000010000 .black)) : Safe .white (position 0x46000c0060000600000705060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x46000c0060000605000700060000000000010000 .black)⟩]) (by decide) (.cons h4515 .nil)

theorem step4517  : Safe .white (position 0x46070c0060000605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4518 (h4513 : Safe .white (position 0x46000c0060000605000070060000000000010000 .white)) (h4507 : Safe .white (position 0x46000c0060000605000700060000000000010000 .white)) (h4508 : Safe .white (position 0x46000c0060000705000000060000000000010000 .white)) (h4510 : Safe .white (position 0x46000c0060070605000000060000000000010000 .white)) (h4517 : Safe .white (position 0x46070c0060000605000000060000000000010000 .white)) : Safe .white (position 0x46000c0060007605000000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(3,2),none⟩,some (position 0x46000c0060000605000070060000000000010000 .white)⟩, ⟨⟨(3,3),(4,2),none⟩,some (position 0x46000c0060000605000700060000000000010000 .white)⟩, ⟨⟨(3,3),(2,3),none⟩,some (position 0x46000c0060000705000000060000000000010000 .white)⟩, ⟨⟨(3,3),(4,3),none⟩,some (position 0x46000c0060070605000000060000000000010000 .white)⟩, ⟨⟨(3,3),(4,4),none⟩,some (position 0x46070c0060000605000000060000000000010000 .white)⟩]) (by decide) (.cons h4513 (.cons h4507 (.cons h4508 (.cons h4510 (.cons h4517 .nil)))))

theorem step4519 (h4518 : Safe .white (position 0x46000c0060007605000000060000000000010000 .black)) : Safe .white (position 0x46000c0060007600000005060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x46000c0060007605000000060000000000010000 .black)⟩]) (by decide) (.cons h4518 .nil)

theorem step4520  : Safe .white (position 0x46000c0060000605070000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4521  : Safe .white (position 0x46700c0060000605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4522 (h4507 : Safe .white (position 0x46000c0060000605000700060000000000010000 .white)) (h4520 : Safe .white (position 0x46000c0060000605070000060000000000010000 .white)) (h4510 : Safe .white (position 0x46000c0060070605000000060000000000010000 .white)) (h4517 : Safe .white (position 0x46070c0060000605000000060000000000010000 .white)) (h4521 : Safe .white (position 0x46700c0060000605000000060000000000010000 .white)) : Safe .white (position 0x46000c0060700605000000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x46000c0060000605000700060000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x46000c0060000605070000060000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x46000c0060070605000000060000000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x46070c0060000605000000060000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x46700c0060000605000000060000000000010000 .white)⟩]) (by decide) (.cons h4507 (.cons h4520 (.cons h4510 (.cons h4517 (.cons h4521 .nil)))))

theorem step4523 (h4522 : Safe .white (position 0x46000c0060700605000000060000000000010000 .black)) : Safe .white (position 0x46000c0060700600000005060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x46000c0060700605000000060000000000010000 .black)⟩]) (by decide) (.cons h4522 .nil)

theorem step4524  : Safe .white (position 0x700046000c0060000605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4525  : Safe .white (position 0x7000046000c0060000605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4526 (h4509 : Safe .white (position 0x46000c0060007605000000060000000000010000 .white)) (h4510 : Safe .white (position 0x46000c0060070605000000060000000000010000 .white)) (h4514 : Safe .white (position 0x46000c0060700605000000060000000000010000 .white)) (h4521 : Safe .white (position 0x46700c0060000605000000060000000000010000 .white)) (h4524 : Safe .white (position 0x700046000c0060000605000000060000000000010000 .white)) (h4525 : Safe .white (position 0x7000046000c0060000605000000060000000000010000 .white)) : Safe .white (position 0x46070c0060000605000000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(3,3),none⟩,some (position 0x46000c0060007605000000060000000000010000 .white)⟩, ⟨⟨(4,4),(4,3),none⟩,some (position 0x46000c0060070605000000060000000000010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x46000c0060700605000000060000000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x46700c0060000605000000060000000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x700046000c0060000605000000060000000000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x7000046000c0060000605000000060000000000010000 .white)⟩]) (by decide) (.cons h4509 (.cons h4510 (.cons h4514 (.cons h4521 (.cons h4524 (.cons h4525 .nil))))))

theorem step4527 (h4526 : Safe .white (position 0x46070c0060000605000000060000000000010000 .black)) : Safe .white (position 0x46070c0060000600000005060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x46070c0060000605000000060000000000010000 .black)⟩]) (by decide) (.cons h4526 .nil)

theorem step4528 (h4510 : Safe .white (position 0x46000c0060070605000000060000000000010000 .white)) (h4514 : Safe .white (position 0x46000c0060700605000000060000000000010000 .white)) (h4517 : Safe .white (position 0x46070c0060000605000000060000000000010000 .white)) (h4525 : Safe .white (position 0x7000046000c0060000605000000060000000000010000 .white)) : Safe .white (position 0x46700c0060000605000000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x46000c0060070605000000060000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x46000c0060700605000000060000000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x46070c0060000605000000060000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000046000c0060000605000000060000000000010000 .white)⟩]) (by decide) (.cons h4510 (.cons h4514 (.cons h4517 (.cons h4525 .nil))))

theorem step4529 (h4528 : Safe .white (position 0x46700c0060000605000000060000000000010000 .black)) : Safe .white (position 0x46700c0060000600000005060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x46700c0060000605000000060000000000010000 .black)⟩]) (by decide) (.cons h4528 .nil)

theorem step4530 (h4512 : Safe .white (position 0x46000c0060000600000075060000000000010000 .white)) (h4516 : Safe .white (position 0x46000c0060000600000705060000000000010000 .white)) (h4519 : Safe .white (position 0x46000c0060007600000005060000000000010000 .white)) (h4523 : Safe .white (position 0x46000c0060700600000005060000000000010000 .white)) (h4527 : Safe .white (position 0x46070c0060000600000005060000000000010000 .white)) (h4529 : Safe .white (position 0x46700c0060000600000005060000000000010000 .white)) : Safe .white (position 0x46000c0060070600000005060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x46000c0060000600000075060000000000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x46000c0060000600000705060000000000010000 .white)⟩, ⟨⟨(4,3),(3,3),none⟩,some (position 0x46000c0060007600000005060000000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x46000c0060700600000005060000000000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x46070c0060000600000005060000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x46700c0060000600000005060000000000010000 .white)⟩]) (by decide) (.cons h4512 (.cons h4516 (.cons h4519 (.cons h4523 (.cons h4527 (.cons h4529 .nil))))))

theorem step4531 (h4530 : Safe .white (position 0x46000c0060070600000005060000000000010000 .black)) : Safe .white (position 0x46000c0060070600000000060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,2),none⟩,some (position 0x46000c0060070600000005060000000000010000 .black)⟩]) (by decide) (.cons h4530 .nil)

theorem step4532 (h4531 : Safe .white (position 0x46000c0060070600000000060005000000010000 .white)) (h4433 : Safe .white (position 0x46070c0060000600000000060005000000010000 .white)) (h4444 : Safe .white (position 0x7000046000c0060000600000000060005000000010000 .white)) : Safe .white (position 0x46700c0060000600000000060005000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x46000c0060070600000000060005000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x46070c0060000600000000060005000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000046000c0060000600000000060005000000010000 .white)⟩]) (by decide) (.cons h4531 (.cons h4433 (.cons h4444 .nil)))

theorem step4533 (h4532 : Safe .white (position 0x46700c0060000600000000060005000000010000 .black)) : Safe .white (position 0x46700c0060000600000000060000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(4,1),none⟩,some (position 0x46700c0060000600000000060005000000010000 .black)⟩]) (by decide) (.cons h4532 .nil)

theorem step4534 (h4487 : Safe .white (position 0x46070c0060000600000000060000000005010000 .white)) (h4533 : Safe .white (position 0x46700c0060000600000000060000000005010000 .white)) (h4452 : Safe .white (position 0x700046000c0060000600000000060000000005010000 .white)) (h4471 : Safe .white (position 0x70000000000046000c0060000600000000060000000005010000 .white)) (h4503 : Safe .white (position 0x700000000000046000c0060000600000000060000000005010000 .white)) : Safe .white (position 0x7000046000c0060000600000000060000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(4,4),none⟩,some (position 0x46070c0060000600000000060000000005010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x46700c0060000600000000060000000005010000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x700046000c0060000600000000060000000005010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x70000000000046000c0060000600000000060000000005010000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x700000000000046000c0060000600000000060000000005010000 .white)⟩]) (by decide) (.cons h4487 (.cons h4533 (.cons h4452 (.cons h4471 (.cons h4503 .nil)))))

theorem step4535 (h4534 : Safe .white (position 0x7000046000c0060000600000000060000000005010000 .black)) : Safe .white (position 0x7000046000c0060000000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(2,3),none⟩,some (position 0x7000046000c0060000600000000060000000005010000 .black)⟩]) (by decide) (.cons h4534 .nil)

theorem step4536  : Safe .white (position 0x600000060070c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4537  : Safe .white (position 0x600070060000c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4538  : Safe .white (position 0x607000060000c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4539  : Safe .white (position 0x7000600000060000c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4540  : Safe .white (position 0x70000600000060000c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4541  : Safe .white (position 0x700000600000060000c00000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4542 (h4536 : Safe .white (position 0x600000060070c00000006060004000005010000 .white)) (h4537 : Safe .white (position 0x600070060000c00000006060004000005010000 .white)) (h4538 : Safe .white (position 0x607000060000c00000006060004000005010000 .white)) (h4539 : Safe .white (position 0x7000600000060000c00000006060004000005010000 .white)) (h4540 : Safe .white (position 0x70000600000060000c00000006060004000005010000 .white)) (h4541 : Safe .white (position 0x700000600000060000c00000006060004000005010000 .white)) : Safe .white (position 0x600700060000c00000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0x600000060070c00000006060004000005010000 .white)⟩, ⟨⟨(3,4),(2,4),none⟩,some (position 0x600070060000c00000006060004000005010000 .white)⟩, ⟨⟨(3,4),(4,4),none⟩,some (position 0x607000060000c00000006060004000005010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x7000600000060000c00000006060004000005010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x70000600000060000c00000006060004000005010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x700000600000060000c00000006060004000005010000 .white)⟩]) (by decide) (.cons h4536 (.cons h4537 (.cons h4538 (.cons h4539 (.cons h4540 (.cons h4541 .nil))))))

theorem step4543 (h4542 : Safe .white (position 0x600700060000c00000006060004000005010000 .black)) : Safe .white (position 0x4600700060000c00000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x600700060000c00000006060004000005010000 .black)⟩]) (by decide) (.cons h4542 .nil)

theorem step4544 (h3856 : Safe .white (position 0x46000c0060000700000006060000000005010000 .white)) (h4056 : Safe .white (position 0x46000c0060070000000006060000000005010000 .white)) (h4382 : Safe .white (position 0x46070c0060000000000006060000000005010000 .white)) (h4473 : Safe .white (position 0x70046000c0060000000000006060000000005010000 .white)) (h4505 : Safe .white (position 0x700046000c0060000000000006060000000005010000 .white)) (h4535 : Safe .white (position 0x7000046000c0060000000000006060000000005010000 .white)) (h4543 : Safe .white (position 0x4600700060000c00000006060000000005010000 .white)) : Safe .white (position 0x46007c0060000000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x46000c0060000700000006060000000005010000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0x46000c0060070000000006060000000005010000 .white)⟩, ⟨⟨(3,4),(4,4),none⟩,some (position 0x46070c0060000000000006060000000005010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x70046000c0060000000000006060000000005010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700046000c0060000000000006060000000005010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x7000046000c0060000000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4600700060000c00000006060000000005010000 .white)⟩]) (by decide) (.cons h3856 (.cons h4056 (.cons h4382 (.cons h4473 (.cons h4505 (.cons h4535 (.cons h4543 .nil)))))))

theorem step4545 (h4544 : Safe .white (position 0x46007c0060000000000006060000000005010000 .black)) : Safe .white (position 0xc6007c0060000000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x46007c0060000000000006060000000005010000 .black)⟩]) (by decide) (.cons h4544 .nil)

theorem step4546  : Safe .white (position 0x46000c0060000600000050000000000000010007 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4547  : Safe .white (position 0x46000c0060000600000050000000000000010070 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4548  : Safe .white (position 0x46000c0060000600000050000000000700010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4549  : Safe .white (position 0x46000c0060000600000050000000070000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4550  : Safe .white (position 0x46000c0060000600000050700000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4551  : Safe .white (position 0x46000c0060000600000057000000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4552 (h4546 : Safe .white (position 0x46000c0060000600000050000000000000010007 .white)) (h4547 : Safe .white (position 0x46000c0060000600000050000000000000010070 .white)) (h4548 : Safe .white (position 0x46000c0060000600000050000000000700010000 .white)) (h4549 : Safe .white (position 0x46000c0060000600000050000000070000010000 .white)) (h4383 : Safe .white (position 0x46000c0060000600000050070000000000010000 .white)) (h4550 : Safe .white (position 0x46000c0060000600000050700000000000010000 .white)) (h4551 : Safe .white (position 0x46000c0060000600000057000000000000010000 .white)) : Safe .white (position 0x46000c0060000600000050000000007000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x46000c0060000600000050000000000000010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x46000c0060000600000050000000000000010070 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x46000c0060000600000050000000000700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x46000c0060000600000050000000070000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x46000c0060000600000050070000000000010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x46000c0060000600000050700000000000010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0x46000c0060000600000057000000000000010000 .white)⟩]) (by decide) (.cons h4546 (.cons h4547 (.cons h4548 (.cons h4549 (.cons h4383 (.cons h4550 (.cons h4551 .nil)))))))

theorem step4553 (h4552 : Safe .white (position 0x46000c0060000600000050000000007000010000 .black)) : Safe .white (position 0x46000c0060000600000000000000007000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(3,2),none⟩,some (position 0x46000c0060000600000050000000007000010000 .black)⟩]) (by decide) (.cons h4552 .nil)

theorem step4554  : Safe .white (position 0x46000c0760000600000050000000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4555 (h4383 : Safe .white (position 0x46000c0060000600000050070000000000010000 .white)) (h4550 : Safe .white (position 0x46000c0060000600000050700000000000010000 .white)) (h4554 : Safe .white (position 0x46000c0760000600000050000000000000010000 .white)) : Safe .white (position 0x46000c0060000607000050000000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0x46000c0060000600000050070000000000010000 .white)⟩, ⟨⟨(0,3),(1,2),none⟩,some (position 0x46000c0060000600000050700000000000010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0x46000c0760000600000050000000000000010000 .white)⟩]) (by decide) (.cons h4383 (.cons h4550 (.cons h4554 .nil)))

theorem step4556 (h4555 : Safe .white (position 0x46000c0060000607000050000000000000010000 .black)) : Safe .white (position 0x46000c0060000607000000000000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(3,2),none⟩,some (position 0x46000c0060000607000050000000000000010000 .black)⟩]) (by decide) (.cons h4555 .nil)

theorem step4557  : Safe .white (position 0x46000c0060000607000050000000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4558  : Safe .white (position 0x46000c0060000700000050000000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4559 (h4383 : Safe .white (position 0x46000c0060000600000050070000000000010000 .white)) (h4550 : Safe .white (position 0x46000c0060000600000050700000000000010000 .white)) (h4551 : Safe .white (position 0x46000c0060000600000057000000000000010000 .white)) (h4557 : Safe .white (position 0x46000c0060000607000050000000000000010000 .white)) (h4558 : Safe .white (position 0x46000c0060000700000050000000000000010000 .white)) (h4554 : Safe .white (position 0x46000c0760000600000050000000000000010000 .white)) : Safe .white (position 0x46000c0060000670000050000000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,3),(0,2),none⟩,some (position 0x46000c0060000600000050070000000000010000 .white)⟩, ⟨⟨(1,3),(1,2),none⟩,some (position 0x46000c0060000600000050700000000000010000 .white)⟩, ⟨⟨(1,3),(2,2),none⟩,some (position 0x46000c0060000600000057000000000000010000 .white)⟩, ⟨⟨(1,3),(0,3),none⟩,some (position 0x46000c0060000607000050000000000000010000 .white)⟩, ⟨⟨(1,3),(2,3),none⟩,some (position 0x46000c0060000700000050000000000000010000 .white)⟩, ⟨⟨(1,3),(0,4),none⟩,some (position 0x46000c0760000600000050000000000000010000 .white)⟩]) (by decide) (.cons h4383 (.cons h4550 (.cons h4551 (.cons h4557 (.cons h4558 (.cons h4554 .nil))))))

theorem step4560 (h4559 : Safe .white (position 0x46000c0060000670000050000000000000010000 .black)) : Safe .white (position 0x46000c0060000670000000000000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(3,2),none⟩,some (position 0x46000c0060000670000050000000000000010000 .black)⟩]) (by decide) (.cons h4559 .nil)

theorem step4561 (h4553 : Safe .white (position 0x46000c0060000600000000000000007000010500 .white)) (h4556 : Safe .white (position 0x46000c0060000607000000000000000000010500 .white)) (h4560 : Safe .white (position 0x46000c0060000670000000000000000000010500 .white)) : Safe .white (position 0x46000c0060000600000000070000000000010500 .black) :=
  node_sound (es := [⟨⟨(0,2),(1,1),none⟩,some (position 0x46000c0060000600000000000000007000010500 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0x46000c0060000607000000000000000000010500 .white)⟩, ⟨⟨(0,2),(1,3),none⟩,some (position 0x46000c0060000670000000000000000000010500 .white)⟩]) (by decide) (.cons h4553 (.cons h4556 (.cons h4560 .nil)))

theorem step4562 (h4561 : Safe .white (position 0x46000c0060000600000000070000000000010500 .black)) : Safe .white (position 0x46000c0060000600000000070005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,0),none⟩,some (position 0x46000c0060000600000000070000000000010500 .black)⟩]) (by decide) (.cons h4561 .nil)

theorem step4563  : Safe .white (position 0x46000c0060050600000000060000000000010007 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4564  : Safe .white (position 0x46000c0060050600000000060000000000010070 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4565  : Safe .white (position 0x46000c0060050600000000060000007000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4566  : Safe .white (position 0x46000c0060050600000000070000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4567  : Safe .white (position 0x46000c0060050600000000760000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4568 (h4563 : Safe .white (position 0x46000c0060050600000000060000000000010007 .white)) (h4564 : Safe .white (position 0x46000c0060050600000000060000000000010070 .white)) (h4565 : Safe .white (position 0x46000c0060050600000000060000007000010000 .white)) (h4566 : Safe .white (position 0x46000c0060050600000000070000000000010000 .white)) (h4567 : Safe .white (position 0x46000c0060050600000000760000000000010000 .white)) : Safe .white (position 0x46000c0060050600000000060000000700010000 .black) :=
  node_sound (es := [⟨⟨(0,1),(0,0),none⟩,some (position 0x46000c0060050600000000060000000000010007 .white)⟩, ⟨⟨(0,1),(1,0),none⟩,some (position 0x46000c0060050600000000060000000000010070 .white)⟩, ⟨⟨(0,1),(1,1),none⟩,some (position 0x46000c0060050600000000060000007000010000 .white)⟩, ⟨⟨(0,1),(0,2),none⟩,some (position 0x46000c0060050600000000070000000000010000 .white)⟩, ⟨⟨(0,1),(1,2),none⟩,some (position 0x46000c0060050600000000760000000000010000 .white)⟩]) (by decide) (.cons h4563 (.cons h4564 (.cons h4565 (.cons h4566 (.cons h4567 .nil)))))

theorem step4569 (h4568 : Safe .white (position 0x46000c0060050600000000060000000700010000 .black)) : Safe .white (position 0x46000c0060000600050000060000000700010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(4,3),none⟩,some (position 0x46000c0060050600000000060000000700010000 .black)⟩]) (by decide) (.cons h4568 .nil)

theorem step4570  : Safe .white (position 0x46000c0060050600000000060000000000010700 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4571  : Safe .white (position 0x46000c0060050600000000060000000700010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4572  : Safe .white (position 0x46000c0060050600000000060000070000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4573 (h4563 : Safe .white (position 0x46000c0060050600000000060000000000010007 .white)) (h4564 : Safe .white (position 0x46000c0060050600000000060000000000010070 .white)) (h4570 : Safe .white (position 0x46000c0060050600000000060000000000010700 .white)) (h4571 : Safe .white (position 0x46000c0060050600000000060000000700010000 .white)) (h4572 : Safe .white (position 0x46000c0060050600000000060000070000010000 .white)) (h4566 : Safe .white (position 0x46000c0060050600000000070000000000010000 .white)) (h4567 : Safe .white (position 0x46000c0060050600000000760000000000010000 .white)) : Safe .white (position 0x46000c0060050600000000060000007000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x46000c0060050600000000060000000000010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x46000c0060050600000000060000000000010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x46000c0060050600000000060000000000010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x46000c0060050600000000060000000700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x46000c0060050600000000060000070000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x46000c0060050600000000070000000000010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x46000c0060050600000000760000000000010000 .white)⟩]) (by decide) (.cons h4563 (.cons h4564 (.cons h4570 (.cons h4571 (.cons h4572 (.cons h4566 (.cons h4567 .nil)))))))

theorem step4574 (h4573 : Safe .white (position 0x46000c0060050600000000060000007000010000 .black)) : Safe .white (position 0x46000c0060000600050000060000007000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(4,3),none⟩,some (position 0x46000c0060050600000000060000007000010000 .black)⟩]) (by decide) (.cons h4573 .nil)

theorem step4575  : Safe .white (position 0x46000c0060050600000070060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4576 (h4564 : Safe .white (position 0x46000c0060050600000000060000000000010070 .white)) (h4570 : Safe .white (position 0x46000c0060050600000000060000000000010700 .white)) (h4565 : Safe .white (position 0x46000c0060050600000000060000007000010000 .white)) (h4567 : Safe .white (position 0x46000c0060050600000000760000000000010000 .white)) (h4575 : Safe .white (position 0x46000c0060050600000070060000000000010000 .white)) : Safe .white (position 0x46000c0060050600000000060000070000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x46000c0060050600000000060000000000010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x46000c0060050600000000060000000000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x46000c0060050600000000060000007000010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x46000c0060050600000000760000000000010000 .white)⟩, ⟨⟨(2,1),(3,2),none⟩,some (position 0x46000c0060050600000070060000000000010000 .white)⟩]) (by decide) (.cons h4564 (.cons h4570 (.cons h4565 (.cons h4567 (.cons h4575 .nil)))))

theorem step4577 (h4576 : Safe .white (position 0x46000c0060050600000000060000070000010000 .black)) : Safe .white (position 0x46000c0060000600050000060000070000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(4,3),none⟩,some (position 0x46000c0060050600000000060000070000010000 .black)⟩]) (by decide) (.cons h4576 .nil)

theorem step4578  : Safe .white (position 0x46000c0060050600000000000000000700010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4579  : Safe .white (position 0x46000c0060050600000000000000007000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4580  : Safe .white (position 0x46000c0060050600000000700000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4581  : Safe .white (position 0x46000c0060050607000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4582  : Safe .white (position 0x46000c0060050670000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4583 (h4578 : Safe .white (position 0x46000c0060050600000000000000000700010000 .white)) (h4579 : Safe .white (position 0x46000c0060050600000000000000007000010000 .white)) (h4580 : Safe .white (position 0x46000c0060050600000000700000000000010000 .white)) (h4581 : Safe .white (position 0x46000c0060050607000000000000000000010000 .white)) (h4582 : Safe .white (position 0x46000c0060050670000000000000000000010000 .white)) : Safe .white (position 0x46000c0060050600000000070000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0x46000c0060050600000000000000000700010000 .white)⟩, ⟨⟨(0,2),(1,1),none⟩,some (position 0x46000c0060050600000000000000007000010000 .white)⟩, ⟨⟨(0,2),(1,2),none⟩,some (position 0x46000c0060050600000000700000000000010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0x46000c0060050607000000000000000000010000 .white)⟩, ⟨⟨(0,2),(1,3),none⟩,some (position 0x46000c0060050670000000000000000000010000 .white)⟩]) (by decide) (.cons h4578 (.cons h4579 (.cons h4580 (.cons h4581 (.cons h4582 .nil)))))

theorem step4584 (h4583 : Safe .white (position 0x46000c0060050600000000070000000000010000 .black)) : Safe .white (position 0x46000c0060000600050000070000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(4,3),none⟩,some (position 0x46000c0060050600000000070000000000010000 .black)⟩]) (by decide) (.cons h4583 .nil)

theorem step4585  : Safe .white (position 0x46000c0060050700000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4586  : Safe .white (position 0x46000c0060057600000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4587 (h4565 : Safe .white (position 0x46000c0060050600000000060000007000010000 .white)) (h4572 : Safe .white (position 0x46000c0060050600000000060000070000010000 .white)) (h4567 : Safe .white (position 0x46000c0060050600000000760000000000010000 .white)) (h4575 : Safe .white (position 0x46000c0060050600000070060000000000010000 .white)) (h4585 : Safe .white (position 0x46000c0060050700000000060000000000010000 .white)) (h4586 : Safe .white (position 0x46000c0060057600000000060000000000010000 .white)) : Safe .white (position 0x46000c0060050600000007060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x46000c0060050600000000060000007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x46000c0060050600000000060000070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x46000c0060050600000000760000000000010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x46000c0060050600000070060000000000010000 .white)⟩, ⟨⟨(2,2),(2,3),none⟩,some (position 0x46000c0060050700000000060000000000010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0x46000c0060057600000000060000000000010000 .white)⟩]) (by decide) (.cons h4565 (.cons h4572 (.cons h4567 (.cons h4575 (.cons h4585 (.cons h4586 .nil))))))

theorem step4588 (h4587 : Safe .white (position 0x46000c0060050600000007060000000000010000 .black)) : Safe .white (position 0x46000c0060000600050007060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(4,3),none⟩,some (position 0x46000c0060050600000007060000000000010000 .black)⟩]) (by decide) (.cons h4587 .nil)

theorem step4589  : Safe .white (position 0x46000c0760050600000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4590 (h4566 : Safe .white (position 0x46000c0060050600000000070000000000010000 .white)) (h4567 : Safe .white (position 0x46000c0060050600000000760000000000010000 .white)) (h4589 : Safe .white (position 0x46000c0760050600000000060000000000010000 .white)) : Safe .white (position 0x46000c0060050607000000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0x46000c0060050600000000070000000000010000 .white)⟩, ⟨⟨(0,3),(1,2),none⟩,some (position 0x46000c0060050600000000760000000000010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0x46000c0760050600000000060000000000010000 .white)⟩]) (by decide) (.cons h4566 (.cons h4567 (.cons h4589 .nil)))

theorem step4591 (h4590 : Safe .white (position 0x46000c0060050607000000060000000000010000 .black)) : Safe .white (position 0x46000c0060000607050000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(4,3),none⟩,some (position 0x46000c0060050607000000060000000000010000 .black)⟩]) (by decide) (.cons h4590 .nil)

theorem step4592  : Safe .white (position 0x46000c0060050000000000760000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4593  : Safe .white (position 0x46000c0060050000000070060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4594  : Safe .white (position 0x46000c0060057000000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4595  : Safe .white (position 0x46000c7060050000000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4596  : Safe .white (position 0x46007c0060050000000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4597 (h4592 : Safe .white (position 0x46000c0060050000000000760000000000010000 .white)) (h4593 : Safe .white (position 0x46000c0060050000000070060000000000010000 .white)) (h4594 : Safe .white (position 0x46000c0060057000000000060000000000010000 .white)) (h4595 : Safe .white (position 0x46000c7060050000000000060000000000010000 .white)) (h4596 : Safe .white (position 0x46007c0060050000000000060000000000010000 .white)) : Safe .white (position 0x46000c0060050700000000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,3),(1,2),none⟩,some (position 0x46000c0060050000000000760000000000010000 .white)⟩, ⟨⟨(2,3),(3,2),none⟩,some (position 0x46000c0060050000000070060000000000010000 .white)⟩, ⟨⟨(2,3),(3,3),none⟩,some (position 0x46000c0060057000000000060000000000010000 .white)⟩, ⟨⟨(2,3),(1,4),none⟩,some (position 0x46000c7060050000000000060000000000010000 .white)⟩, ⟨⟨(2,3),(3,4),none⟩,some (position 0x46007c0060050000000000060000000000010000 .white)⟩]) (by decide) (.cons h4592 (.cons h4593 (.cons h4594 (.cons h4595 (.cons h4596 .nil)))))

theorem step4598 (h4597 : Safe .white (position 0x46000c0060050700000000060000000000010000 .black)) : Safe .white (position 0x46000c0060000700050000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(4,3),none⟩,some (position 0x46000c0060050700000000060000000000010000 .black)⟩]) (by decide) (.cons h4597 .nil)

theorem step4599 (h4569 : Safe .white (position 0x46000c0060000600050000060000000700010000 .white)) (h4574 : Safe .white (position 0x46000c0060000600050000060000007000010000 .white)) (h4577 : Safe .white (position 0x46000c0060000600050000060000070000010000 .white)) (h4584 : Safe .white (position 0x46000c0060000600050000070000000000010000 .white)) (h4588 : Safe .white (position 0x46000c0060000600050007060000000000010000 .white)) (h4591 : Safe .white (position 0x46000c0060000607050000060000000000010000 .white)) (h4598 : Safe .white (position 0x46000c0060000700050000060000000000010000 .white)) : Safe .white (position 0x46000c0060000600050000760000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0x46000c0060000600050000060000000700010000 .white)⟩, ⟨⟨(1,2),(1,1),none⟩,some (position 0x46000c0060000600050000060000007000010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0x46000c0060000600050000060000070000010000 .white)⟩, ⟨⟨(1,2),(0,2),none⟩,some (position 0x46000c0060000600050000070000000000010000 .white)⟩, ⟨⟨(1,2),(2,2),none⟩,some (position 0x46000c0060000600050007060000000000010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0x46000c0060000607050000060000000000010000 .white)⟩, ⟨⟨(1,2),(2,3),none⟩,some (position 0x46000c0060000700050000060000000000010000 .white)⟩]) (by decide) (.cons h4569 (.cons h4574 (.cons h4577 (.cons h4584 (.cons h4588 (.cons h4591 (.cons h4598 .nil)))))))

theorem step4600 (h4599 : Safe .white (position 0x46000c0060000600050000760000000000010000 .black)) : Safe .white (position 0x46000c0060000600000000760005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(6,2),none⟩,some (position 0x46000c0060000600050000760000000000010000 .black)⟩]) (by decide) (.cons h4599 .nil)

theorem step4601 (h4562 : Safe .white (position 0x46000c0060000600000000070005000000010000 .white)) (h4600 : Safe .white (position 0x46000c0060000600000000760005000000010000 .white)) (h4392 : Safe .white (position 0x46000c0760000600000000060005000000010000 .white)) : Safe .white (position 0x46000c0060000607000000060005000000010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0x46000c0060000600000000070005000000010000 .white)⟩, ⟨⟨(0,3),(1,2),none⟩,some (position 0x46000c0060000600000000760005000000010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0x46000c0760000600000000060005000000010000 .white)⟩]) (by decide) (.cons h4562 (.cons h4600 (.cons h4392 .nil)))

theorem step4602 (h4601 : Safe .white (position 0x46000c0060000607000000060005000000010000 .black)) : Safe .white (position 0x46000c0060000607000000060000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(4,1),none⟩,some (position 0x46000c0060000607000000060005000000010000 .black)⟩]) (by decide) (.cons h4601 .nil)

theorem step4603 (h4392 : Safe .white (position 0x46000c0760000600000000060005000000010000 .white)) (h4454 : Safe .white (position 0x7046000c0060000600000000060005000000010000 .white)) (h4412 : Safe .white (position 0x70000000046000c0060000600000000060005000000010000 .white)) (h4416 : Safe .white (position 0x700000000046000c0060000600000000060005000000010000 .white)) : Safe .white (position 0x746000c0060000600000000060005000000010000 .black) :=
  node_sound (es := [⟨⟨(0,5),(0,4),none⟩,some (position 0x46000c0760000600000000060005000000010000 .white)⟩, ⟨⟨(0,5),(1,5),none⟩,some (position 0x7046000c0060000600000000060005000000010000 .white)⟩, ⟨⟨(0,5),(0,6),none⟩,some (position 0x70000000046000c0060000600000000060005000000010000 .white)⟩, ⟨⟨(0,5),(1,6),none⟩,some (position 0x700000000046000c0060000600000000060005000000010000 .white)⟩]) (by decide) (.cons h4392 (.cons h4454 (.cons h4412 (.cons h4416 .nil))))

theorem step4604 (h4603 : Safe .white (position 0x746000c0060000600000000060005000000010000 .black)) : Safe .white (position 0x746000c0060000600000000060000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(4,1),none⟩,some (position 0x746000c0060000600000000060005000000010000 .black)⟩]) (by decide) (.cons h4603 .nil)

theorem step4605 (h4602 : Safe .white (position 0x46000c0060000607000000060000000005010000 .white)) (h4604 : Safe .white (position 0x746000c0060000600000000060000000005010000 .white)) (h4421 : Safe .white (position 0x7046000c0060000600000000060000000005010000 .white)) : Safe .white (position 0x46000c0760000600000000060000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,4),(0,3),none⟩,some (position 0x46000c0060000607000000060000000005010000 .white)⟩, ⟨⟨(0,4),(0,5),none⟩,some (position 0x746000c0060000600000000060000000005010000 .white)⟩, ⟨⟨(0,4),(1,5),none⟩,some (position 0x7046000c0060000600000000060000000005010000 .white)⟩]) (by decide) (.cons h4602 (.cons h4604 (.cons h4421 .nil)))

theorem step4606 (h4605 : Safe .white (position 0x46000c0760000600000000060000000005010000 .black)) : Safe .white (position 0x46000c0760000000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(2,3),none⟩,some (position 0x46000c0760000600000000060000000005010000 .black)⟩]) (by decide) (.cons h4605 .nil)

theorem step4607  : Safe .white (position 0x6000c0760050000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4608  : Safe .white (position 0x600000060050c07000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4609 (h3621 : Safe .white (position 0x6000c0060050000000006070004000000010000 .white)) (h3622 : Safe .white (position 0x6000c0060050000000006760004000000010000 .white)) (h4607 : Safe .white (position 0x6000c0760050000000006060004000000010000 .white)) (h4608 : Safe .white (position 0x600000060050c07000006060004000000010000 .white)) : Safe .white (position 0x6000c0060050007000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0x6000c0060050000000006070004000000010000 .white)⟩, ⟨⟨(0,3),(1,2),none⟩,some (position 0x6000c0060050000000006760004000000010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0x6000c0760050000000006060004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060050c07000006060004000000010000 .white)⟩]) (by decide) (.cons h3621 (.cons h3622 (.cons h4607 (.cons h4608 .nil))))

theorem step4610 (h4609 : Safe .white (position 0x6000c0060050007000006060004000000010000 .black)) : Safe .white (position 0x6000c0060000007000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x6000c0060050007000006060004000000010000 .black)⟩]) (by decide) (.cons h4609 .nil)

end ChessEarlierStrategy
