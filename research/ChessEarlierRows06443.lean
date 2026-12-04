import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step6443 (h6442 : Safe .white (position 0xc0060600100070006060000000005000000 .black)) : Safe .white (position 0xc0060600000070016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0xc0060600100070006060000000005000000 .black)⟩]) (by decide) (.cons h6442 .nil)

theorem step6444  : Safe .white (position 0xc0060000100000706060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6445  : Safe .white (position 0xc0060000100070006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6446  : Safe .white (position 0xc0060070100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6447  : Safe .white (position 0xc0067000100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6448  : Safe .white (position 0x70c0060000100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6449  : Safe .white (position 0x700c0060000100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6450 (h6444 : Safe .white (position 0xc0060000100000706060000000005000000 .white)) (h6445 : Safe .white (position 0xc0060000100070006060000000005000000 .white)) (h6446 : Safe .white (position 0xc0060070100000006060000000005000000 .white)) (h6447 : Safe .white (position 0xc0067000100000006060000000005000000 .white)) (h6448 : Safe .white (position 0x70c0060000100000006060000000005000000 .white)) (h6449 : Safe .white (position 0x700c0060000100000006060000000005000000 .white)) : Safe .white (position 0xc0060700100000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc0060000100000706060000000005000000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc0060000100070006060000000005000000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc0060070100000006060000000005000000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0xc0067000100000006060000000005000000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x70c0060000100000006060000000005000000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x700c0060000100000006060000000005000000 .white)⟩]) (by decide) (.cons h6444 (.cons h6445 (.cons h6446 (.cons h6447 (.cons h6448 (.cons h6449 .nil))))))

theorem step6451 (h6450 : Safe .white (position 0xc0060700100000006060000000005000000 .black)) : Safe .white (position 0xc0060700000000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0xc0060700100000006060000000005000000 .black)⟩]) (by decide) (.cons h6450 .nil)

theorem step6452  : Safe .white (position 0xc0000600100070006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6453  : Safe .white (position 0xc0007600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6454  : Safe .white (position 0x70000c0000600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6455 (h6452 : Safe .white (position 0xc0000600100070006060000000005000000 .white)) (h6453 : Safe .white (position 0xc0007600100000006060000000005000000 .white)) (h6454 : Safe .white (position 0x70000c0000600100000006060000000005000000 .white)) : Safe .white (position 0xc0070600100000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0xc0000600100070006060000000005000000 .white)⟩, ⟨⟨(7,3),(6,3),none⟩,some (position 0xc0007600100000006060000000005000000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x70000c0000600100000006060000000005000000 .white)⟩]) (by decide) (.cons h6452 (.cons h6453 (.cons h6454 .nil)))

theorem step6456 (h6455 : Safe .white (position 0xc0070600100000006060000000005000000 .black)) : Safe .white (position 0xc0070600000000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0xc0070600100000006060000000005000000 .black)⟩]) (by decide) (.cons h6455 .nil)

theorem step6457  : Safe .white (position 0xc0060670100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6458  : Safe .white (position 0x7000000000c0060600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6459  : Safe .white (position 0x70000000000c0060600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6460  : Safe .white (position 0x700000000000c0060600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6461 (h6457 : Safe .white (position 0xc0060670100000006060000000005000000 .white)) (h6439 : Safe .white (position 0xc0060700100000006060000000005000000 .white)) (h6440 : Safe .white (position 0xc0067600100000006060000000005000000 .white)) (h6458 : Safe .white (position 0x7000000000c0060600100000006060000000005000000 .white)) (h6459 : Safe .white (position 0x70000000000c0060600100000006060000000005000000 .white)) (h6460 : Safe .white (position 0x700000000000c0060600100000006060000000005000000 .white)) : Safe .white (position 0x700c0060600100000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc0060670100000006060000000005000000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc0060700100000006060000000005000000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0xc0067600100000006060000000005000000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x700000000000c0060600100000006060000000005000000 .white)⟩]) (by decide) (.cons h6457 (.cons h6439 (.cons h6440 (.cons h6458 (.cons h6459 (.cons h6460 .nil))))))

theorem step6462 (h6461 : Safe .white (position 0x700c0060600100000006060000000005000000 .black)) : Safe .white (position 0x700c0060600000000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x700c0060600100000006060000000005000000 .black)⟩]) (by decide) (.cons h6461 .nil)

theorem step6463  : Safe .white (position 0x7000000000000c0060600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6464 (h6440 : Safe .white (position 0xc0067600100000006060000000005000000 .white)) (h6441 : Safe .white (position 0xc0070600100000006060000000005000000 .white)) (h6460 : Safe .white (position 0x700000000000c0060600100000006060000000005000000 .white)) (h6463 : Safe .white (position 0x7000000000000c0060600100000006060000000005000000 .white)) : Safe .white (position 0x70000c0060600100000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0xc0067600100000006060000000005000000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0xc0070600100000006060000000005000000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x700000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x7000000000000c0060600100000006060000000005000000 .white)⟩]) (by decide) (.cons h6440 (.cons h6441 (.cons h6460 (.cons h6463 .nil))))

theorem step6465 (h6464 : Safe .white (position 0x70000c0060600100000006060000000005000000 .black)) : Safe .white (position 0x70000c0060600000000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x70000c0060600100000006060000000005000000 .black)⟩]) (by decide) (.cons h6464 .nil)

theorem step6466  : Safe .white (position 0x67600c00000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6467 (h6443 : Safe .white (position 0xc0060600000070016060000000005000000 .white)) (h6451 : Safe .white (position 0xc0060700000000016060000000005000000 .white)) (h6456 : Safe .white (position 0xc0070600000000016060000000005000000 .white)) (h6462 : Safe .white (position 0x700c0060600000000016060000000005000000 .white)) (h6465 : Safe .white (position 0x70000c0060600000000016060000000005000000 .white)) (h6466 : Safe .white (position 0x67600c00000016060000000005000000 .white)) : Safe .white (position 0xc0067600000000016060000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc0060600000070016060000000005000000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc0060700000000016060000000005000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc0070600000000016060000000005000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x700c0060600000000016060000000005000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x70000c0060600000000016060000000005000000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x67600c00000016060000000005000000 .white)⟩]) (by decide) (.cons h6443 (.cons h6451 (.cons h6456 (.cons h6462 (.cons h6465 (.cons h6466 .nil))))))

theorem step6468 (h6467 : Safe .white (position 0xc0067600000000016060000000005000000 .black)) : Safe .white (position 0xc0067600000000006060000100005000000 .white) :=
  node_sound (es := [⟨⟨(3,1),(3,2),none⟩,some (position 0xc0067600000000016060000000005000000 .black)⟩]) (by decide) (.cons h6467 .nil)

theorem step6469  : Safe .white (position 0xc0000600100000006060070000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6470  : Safe .white (position 0xc0000600100000006060700000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6471  : Safe .white (position 0xc0000600100000006067000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6472  : Safe .white (position 0xc0000700100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6473 (h6469 : Safe .white (position 0xc0000600100000006060070000005000000 .white)) (h6470 : Safe .white (position 0xc0000600100000006060700000005000000 .white)) (h6471 : Safe .white (position 0xc0000600100000006067000000005000000 .white)) (h6472 : Safe .white (position 0xc0000700100000006060000000005000000 .white)) (h6453 : Safe .white (position 0xc0007600100000006060000000005000000 .white)) (h6441 : Safe .white (position 0xc0070600100000006060000000005000000 .white)) : Safe .white (position 0xc0000600100070006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,2),(5,1),none⟩,some (position 0xc0000600100000006060070000005000000 .white)⟩, ⟨⟨(6,2),(6,1),none⟩,some (position 0xc0000600100000006060700000005000000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0xc0000600100000006067000000005000000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc0000700100000006060000000005000000 .white)⟩, ⟨⟨(6,2),(6,3),none⟩,some (position 0xc0007600100000006060000000005000000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc0070600100000006060000000005000000 .white)⟩]) (by decide) (.cons h6469 (.cons h6470 (.cons h6471 (.cons h6472 (.cons h6453 (.cons h6441 .nil))))))

theorem step6474 (h6473 : Safe .white (position 0xc0000600100070006060000000005000000 .black)) : Safe .white (position 0xc0000600000070016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0xc0000600100070006060000000005000000 .black)⟩]) (by decide) (.cons h6473 .nil)

theorem step6475  : Safe .white (position 0x700c0000600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6476 (h6452 : Safe .white (position 0xc0000600100070006060000000005000000 .white)) (h6472 : Safe .white (position 0xc0000700100000006060000000005000000 .white)) (h6441 : Safe .white (position 0xc0070600100000006060000000005000000 .white)) (h6475 : Safe .white (position 0x700c0000600100000006060000000005000000 .white)) (h6454 : Safe .white (position 0x70000c0000600100000006060000000005000000 .white)) : Safe .white (position 0xc0007600100000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc0000600100070006060000000005000000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc0000700100000006060000000005000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc0070600100000006060000000005000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x700c0000600100000006060000000005000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x70000c0000600100000006060000000005000000 .white)⟩]) (by decide) (.cons h6452 (.cons h6472 (.cons h6441 (.cons h6475 (.cons h6454 .nil)))))

theorem step6477 (h6476 : Safe .white (position 0xc0007600100000006060000000005000000 .black)) : Safe .white (position 0xc0007600000000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0xc0007600100000006060000000005000000 .black)⟩]) (by decide) (.cons h6476 .nil)

theorem step6478  : Safe .white (position 0x700000000000c0000600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6479  : Safe .white (position 0x7000000000000c0000600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6480 (h6453 : Safe .white (position 0xc0007600100000006060000000005000000 .white)) (h6441 : Safe .white (position 0xc0070600100000006060000000005000000 .white)) (h6478 : Safe .white (position 0x700000000000c0000600100000006060000000005000000 .white)) (h6479 : Safe .white (position 0x7000000000000c0000600100000006060000000005000000 .white)) : Safe .white (position 0x70000c0000600100000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0xc0007600100000006060000000005000000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0xc0070600100000006060000000005000000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x700000000000c0000600100000006060000000005000000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x7000000000000c0000600100000006060000000005000000 .white)⟩]) (by decide) (.cons h6453 (.cons h6441 (.cons h6478 (.cons h6479 .nil))))

theorem step6481 (h6480 : Safe .white (position 0x70000c0000600100000006060000000005000000 .black)) : Safe .white (position 0x70000c0000600000000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x70000c0000600100000006060000000005000000 .black)⟩]) (by decide) (.cons h6480 .nil)

theorem step6482  : Safe .white (position 0x70600c00000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6483 (h6474 : Safe .white (position 0xc0000600000070016060000000005000000 .white)) (h6477 : Safe .white (position 0xc0007600000000016060000000005000000 .white)) (h6481 : Safe .white (position 0x70000c0000600000000016060000000005000000 .white)) (h6482 : Safe .white (position 0x70600c00000016060000000005000000 .white)) : Safe .white (position 0xc0070600000000016060000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0xc0000600000070016060000000005000000 .white)⟩, ⟨⟨(7,3),(6,3),none⟩,some (position 0xc0007600000000016060000000005000000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x70000c0000600000000016060000000005000000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70600c00000016060000000005000000 .white)⟩]) (by decide) (.cons h6474 (.cons h6477 (.cons h6481 (.cons h6482 .nil))))

theorem step6484 (h6483 : Safe .white (position 0xc0070600000000016060000000005000000 .black)) : Safe .white (position 0xc0070600000000006060000100005000000 .white) :=
  node_sound (es := [⟨⟨(3,1),(3,2),none⟩,some (position 0xc0070600000000016060000000005000000 .black)⟩]) (by decide) (.cons h6483 .nil)

theorem step6485  : Safe .white (position 0x700c0060600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6486  : Safe .white (position 0x700000000000000000c0060600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6487  : Safe .white (position 0x7000000000000000000c0060600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6488  : Safe .white (position 0x70000000000000000000c0060600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6489 (h6485 : Safe .white (position 0x700c0060600100000006060000000005000000 .white)) (h6458 : Safe .white (position 0x7000000000c0060600100000006060000000005000000 .white)) (h6460 : Safe .white (position 0x700000000000c0060600100000006060000000005000000 .white)) (h6486 : Safe .white (position 0x700000000000000000c0060600100000006060000000005000000 .white)) (h6487 : Safe .white (position 0x7000000000000000000c0060600100000006060000000005000000 .white)) (h6488 : Safe .white (position 0x70000000000000000000c0060600100000006060000000005000000 .white)) : Safe .white (position 0x70000000000c0060600100000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,5),(5,4),none⟩,some (position 0x700c0060600100000006060000000005000000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x7000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(5,5),(6,5),none⟩,some (position 0x700000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x700000000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x7000000000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x70000000000000000000c0060600100000006060000000005000000 .white)⟩]) (by decide) (.cons h6485 (.cons h6458 (.cons h6460 (.cons h6486 (.cons h6487 (.cons h6488 .nil))))))

theorem step6490 (h6489 : Safe .white (position 0x70000000000c0060600100000006060000000005000000 .black)) : Safe .white (position 0x70000000000c0060600000000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x70000000000c0060600100000006060000000005000000 .black)⟩]) (by decide) (.cons h6489 .nil)

theorem step6491  : Safe .white (position 0x70000c0060600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6492  : Safe .white (position 0x700000000000000000000c0060600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6493 (h6491 : Safe .white (position 0x70000c0060600100000006060000000005000000 .white)) (h6460 : Safe .white (position 0x700000000000c0060600100000006060000000005000000 .white)) (h6488 : Safe .white (position 0x70000000000000000000c0060600100000006060000000005000000 .white)) (h6492 : Safe .white (position 0x700000000000000000000c0060600100000006060000000005000000 .white)) : Safe .white (position 0x7000000000000c0060600100000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,5),(7,4),none⟩,some (position 0x70000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(7,5),(6,5),none⟩,some (position 0x700000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(7,5),(6,6),none⟩,some (position 0x70000000000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x700000000000000000000c0060600100000006060000000005000000 .white)⟩]) (by decide) (.cons h6491 (.cons h6460 (.cons h6488 (.cons h6492 .nil))))

theorem step6494 (h6493 : Safe .white (position 0x7000000000000c0060600100000006060000000005000000 .black)) : Safe .white (position 0x7000000000000c0060600000000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x7000000000000c0060600100000006060000000005000000 .black)⟩]) (by decide) (.cons h6493 .nil)

theorem step6495  : Safe .white (position 0x70000000000000000000000000c0060600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6496  : Safe .white (position 0x700000000000000000000000000c0060600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6497  : Safe .white (position 0x7000000000000000000000000000c0060600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6498 (h6458 : Safe .white (position 0x7000000000c0060600100000006060000000005000000 .white)) (h6459 : Safe .white (position 0x70000000000c0060600100000006060000000005000000 .white)) (h6460 : Safe .white (position 0x700000000000c0060600100000006060000000005000000 .white)) (h6486 : Safe .white (position 0x700000000000000000c0060600100000006060000000005000000 .white)) (h6488 : Safe .white (position 0x70000000000000000000c0060600100000006060000000005000000 .white)) (h6495 : Safe .white (position 0x70000000000000000000000000c0060600100000006060000000005000000 .white)) (h6496 : Safe .white (position 0x700000000000000000000000000c0060600100000006060000000005000000 .white)) (h6497 : Safe .white (position 0x7000000000000000000000000000c0060600100000006060000000005000000 .white)) : Safe .white (position 0x7000000000000000000c0060600100000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,6),(4,5),none⟩,some (position 0x7000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(5,6),(5,5),none⟩,some (position 0x70000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(5,6),(6,5),none⟩,some (position 0x700000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(5,6),(4,6),none⟩,some (position 0x700000000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(5,6),(6,6),none⟩,some (position 0x70000000000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(5,6),(4,7),none⟩,some (position 0x70000000000000000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(5,6),(5,7),none⟩,some (position 0x700000000000000000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(5,6),(6,7),none⟩,some (position 0x7000000000000000000000000000c0060600100000006060000000005000000 .white)⟩]) (by decide) (.cons h6458 (.cons h6459 (.cons h6460 (.cons h6486 (.cons h6488 (.cons h6495 (.cons h6496 (.cons h6497 .nil))))))))

theorem step6499 (h6498 : Safe .white (position 0x7000000000000000000c0060600100000006060000000005000000 .black)) : Safe .white (position 0x7000000000000000000c0060600000000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x7000000000000000000c0060600100000006060000000005000000 .black)⟩]) (by decide) (.cons h6498 .nil)

theorem step6500  : Safe .white (position 0x70000000000000000000000000000c0060600100000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6501 (h6459 : Safe .white (position 0x70000000000c0060600100000006060000000005000000 .white)) (h6460 : Safe .white (position 0x700000000000c0060600100000006060000000005000000 .white)) (h6463 : Safe .white (position 0x7000000000000c0060600100000006060000000005000000 .white)) (h6487 : Safe .white (position 0x7000000000000000000c0060600100000006060000000005000000 .white)) (h6492 : Safe .white (position 0x700000000000000000000c0060600100000006060000000005000000 .white)) (h6496 : Safe .white (position 0x700000000000000000000000000c0060600100000006060000000005000000 .white)) (h6497 : Safe .white (position 0x7000000000000000000000000000c0060600100000006060000000005000000 .white)) (h6500 : Safe .white (position 0x70000000000000000000000000000c0060600100000006060000000005000000 .white)) : Safe .white (position 0x70000000000000000000c0060600100000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,6),(5,5),none⟩,some (position 0x70000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(6,6),(6,5),none⟩,some (position 0x700000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(6,6),(7,5),none⟩,some (position 0x7000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(6,6),(5,6),none⟩,some (position 0x7000000000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(6,6),(7,6),none⟩,some (position 0x700000000000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(6,6),(5,7),none⟩,some (position 0x700000000000000000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(6,6),(6,7),none⟩,some (position 0x7000000000000000000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(6,6),(7,7),none⟩,some (position 0x70000000000000000000000000000c0060600100000006060000000005000000 .white)⟩]) (by decide) (.cons h6459 (.cons h6460 (.cons h6463 (.cons h6487 (.cons h6492 (.cons h6496 (.cons h6497 (.cons h6500 .nil))))))))

theorem step6502 (h6501 : Safe .white (position 0x70000000000000000000c0060600100000006060000000005000000 .black)) : Safe .white (position 0x70000000000000000000c0060600000000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x70000000000000000000c0060600100000006060000000005000000 .black)⟩]) (by decide) (.cons h6501 .nil)

theorem step6503 (h6460 : Safe .white (position 0x700000000000c0060600100000006060000000005000000 .white)) (h6463 : Safe .white (position 0x7000000000000c0060600100000006060000000005000000 .white)) (h6488 : Safe .white (position 0x70000000000000000000c0060600100000006060000000005000000 .white)) (h6497 : Safe .white (position 0x7000000000000000000000000000c0060600100000006060000000005000000 .white)) (h6500 : Safe .white (position 0x70000000000000000000000000000c0060600100000006060000000005000000 .white)) : Safe .white (position 0x700000000000000000000c0060600100000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,6),(6,5),none⟩,some (position 0x700000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(7,6),(7,5),none⟩,some (position 0x7000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(7,6),(6,6),none⟩,some (position 0x70000000000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(7,6),(6,7),none⟩,some (position 0x7000000000000000000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(7,6),(7,7),none⟩,some (position 0x70000000000000000000000000000c0060600100000006060000000005000000 .white)⟩]) (by decide) (.cons h6460 (.cons h6463 (.cons h6488 (.cons h6497 (.cons h6500 .nil)))))

theorem step6504 (h6503 : Safe .white (position 0x700000000000000000000c0060600100000006060000000005000000 .black)) : Safe .white (position 0x700000000000000000000c0060600000000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x700000000000000000000c0060600100000006060000000005000000 .black)⟩]) (by decide) (.cons h6503 .nil)

theorem step6505  : Safe .white (position 0x70000000000000060600c00000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6506 (h6462 : Safe .white (position 0x700c0060600000000016060000000005000000 .white)) (h6465 : Safe .white (position 0x70000c0060600000000016060000000005000000 .white)) (h6490 : Safe .white (position 0x70000000000c0060600000000016060000000005000000 .white)) (h6494 : Safe .white (position 0x7000000000000c0060600000000016060000000005000000 .white)) (h6499 : Safe .white (position 0x7000000000000000000c0060600000000016060000000005000000 .white)) (h6502 : Safe .white (position 0x70000000000000000000c0060600000000016060000000005000000 .white)) (h6504 : Safe .white (position 0x700000000000000000000c0060600000000016060000000005000000 .white)) (h6505 : Safe .white (position 0x70000000000000060600c00000016060000000005000000 .white)) : Safe .white (position 0x700000000000c0060600000000016060000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x700c0060600000000016060000000005000000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x70000c0060600000000016060000000005000000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x70000000000c0060600000000016060000000005000000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x7000000000000c0060600000000016060000000005000000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x7000000000000000000c0060600000000016060000000005000000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x70000000000000000000c0060600000000016060000000005000000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x700000000000000000000c0060600000000016060000000005000000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000000000000060600c00000016060000000005000000 .white)⟩]) (by decide) (.cons h6462 (.cons h6465 (.cons h6490 (.cons h6494 (.cons h6499 (.cons h6502 (.cons h6504 (.cons h6505 .nil))))))))

theorem step6507 (h6506 : Safe .white (position 0x700000000000c0060600000000016060000000005000000 .black)) : Safe .white (position 0x700000000000c0060600000000006060000100005000000 .white) :=
  node_sound (es := [⟨⟨(3,1),(3,2),none⟩,some (position 0x700000000000c0060600000000016060000000005000000 .black)⟩]) (by decide) (.cons h6506 .nil)

theorem step6508 (h6485 : Safe .white (position 0x700c0060600100000006060000000005000000 .white)) (h6491 : Safe .white (position 0x70000c0060600100000006060000000005000000 .white)) (h6459 : Safe .white (position 0x70000000000c0060600100000006060000000005000000 .white)) (h6463 : Safe .white (position 0x7000000000000c0060600100000006060000000005000000 .white)) (h6487 : Safe .white (position 0x7000000000000000000c0060600100000006060000000005000000 .white)) (h6488 : Safe .white (position 0x70000000000000000000c0060600100000006060000000005000000 .white)) (h6492 : Safe .white (position 0x700000000000000000000c0060600100000006060000000005000000 .white)) : Safe .white (position 0x700000000000c0060600100000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x700c0060600100000006060000000005000000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x70000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x70000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x7000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x7000000000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x70000000000000000000c0060600100000006060000000005000000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x700000000000000000000c0060600100000006060000000005000000 .white)⟩]) (by decide) (.cons h6485 (.cons h6491 (.cons h6459 (.cons h6463 (.cons h6487 (.cons h6488 (.cons h6492 .nil)))))))

theorem step6509 (h6508 : Safe .white (position 0x700000000000c0060600100000006060000000005000000 .black)) : Safe .white (position 0x700000000000c0060600000000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x700000000000c0060600100000006060000000005000000 .black)⟩]) (by decide) (.cons h6508 .nil)

theorem step6510  : Safe .white (position 0x700000000000000060600c00000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6511 (h6465 : Safe .white (position 0x70000c0060600000000016060000000005000000 .white)) (h6509 : Safe .white (position 0x700000000000c0060600000000016060000000005000000 .white)) (h6502 : Safe .white (position 0x70000000000000000000c0060600000000016060000000005000000 .white)) (h6504 : Safe .white (position 0x700000000000000000000c0060600000000016060000000005000000 .white)) (h6510 : Safe .white (position 0x700000000000000060600c00000016060000000005000000 .white)) : Safe .white (position 0x7000000000000c0060600000000016060000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,5),(7,4),none⟩,some (position 0x70000c0060600000000016060000000005000000 .white)⟩, ⟨⟨(7,5),(6,5),none⟩,some (position 0x700000000000c0060600000000016060000000005000000 .white)⟩, ⟨⟨(7,5),(6,6),none⟩,some (position 0x70000000000000000000c0060600000000016060000000005000000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x700000000000000000000c0060600000000016060000000005000000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700000000000000060600c00000016060000000005000000 .white)⟩]) (by decide) (.cons h6465 (.cons h6509 (.cons h6502 (.cons h6504 (.cons h6510 .nil)))))

theorem step6512 (h6511 : Safe .white (position 0x7000000000000c0060600000000016060000000005000000 .black)) : Safe .white (position 0x7000000000000c0060600000000006060000100005000000 .white) :=
  node_sound (es := [⟨⟨(3,1),(3,2),none⟩,some (position 0x7000000000000c0060600000000016060000000005000000 .black)⟩]) (by decide) (.cons h6511 .nil)

theorem step6513  : Safe .white (position 0x60601c00070006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6514  : Safe .white (position 0x60701c00000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6515  : Safe .white (position 0x70601c00000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6516  : Safe .white (position 0x70000060601c00000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6517  : Safe .white (position 0x7000000060601c00000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6518 (h6513 : Safe .white (position 0x60601c00070006060000000005000000 .white)) (h6514 : Safe .white (position 0x60701c00000006060000000005000000 .white)) (h6515 : Safe .white (position 0x70601c00000006060000000005000000 .white)) (h6516 : Safe .white (position 0x70000060601c00000006060000000005000000 .white)) (h6517 : Safe .white (position 0x7000000060601c00000006060000000005000000 .white)) : Safe .white (position 0x67601c00000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x60601c00070006060000000005000000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x60701c00000006060000000005000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x70601c00000006060000000005000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x70000060601c00000006060000000005000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x7000000060601c00000006060000000005000000 .white)⟩]) (by decide) (.cons h6513 (.cons h6514 (.cons h6515 (.cons h6516 (.cons h6517 .nil)))))

theorem step6519 (h6518 : Safe .white (position 0x67601c00000006060000000005000000 .black)) : Safe .white (position 0x67600c00000106060000000005000000 .white) :=
  node_sound (es := [⟨⟨(4,2),(3,3),none⟩,some (position 0x67601c00000006060000000005000000 .black)⟩]) (by decide) (.cons h6518 .nil)

theorem step6520  : Safe .white (position 0x601c00070006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6521  : Safe .white (position 0x7601c00000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6522  : Safe .white (position 0x7000000000601c00000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6523 (h6520 : Safe .white (position 0x601c00070006060000000005000000 .white)) (h6521 : Safe .white (position 0x7601c00000006060000000005000000 .white)) (h6522 : Safe .white (position 0x7000000000601c00000006060000000005000000 .white)) : Safe .white (position 0x70601c00000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x601c00070006060000000005000000 .white)⟩, ⟨⟨(7,3),(6,3),none⟩,some (position 0x7601c00000006060000000005000000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x7000000000601c00000006060000000005000000 .white)⟩]) (by decide) (.cons h6520 (.cons h6521 (.cons h6522 .nil)))

theorem step6524 (h6523 : Safe .white (position 0x70601c00000006060000000005000000 .black)) : Safe .white (position 0x70600c00000106060000000005000000 .white) :=
  node_sound (es := [⟨⟨(4,2),(3,3),none⟩,some (position 0x70601c00000006060000000005000000 .black)⟩]) (by decide) (.cons h6523 .nil)

theorem step6525  : Safe .white (position 0x7000000000000060601c00000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6526  : Safe .white (position 0x700000000000000060601c00000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6527  : Safe .white (position 0x700000000000000000000060601c00000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6528  : Safe .white (position 0x7000000000000000000000060601c00000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6529  : Safe .white (position 0x70000000000000000000000060601c00000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6530 (h6516 : Safe .white (position 0x70000060601c00000006060000000005000000 .white)) (h6517 : Safe .white (position 0x7000000060601c00000006060000000005000000 .white)) (h6525 : Safe .white (position 0x7000000000000060601c00000006060000000005000000 .white)) (h6526 : Safe .white (position 0x700000000000000060601c00000006060000000005000000 .white)) (h6527 : Safe .white (position 0x700000000000000000000060601c00000006060000000005000000 .white)) (h6528 : Safe .white (position 0x7000000000000000000000060601c00000006060000000005000000 .white)) (h6529 : Safe .white (position 0x70000000000000000000000060601c00000006060000000005000000 .white)) : Safe .white (position 0x70000000000000060601c00000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x70000060601c00000006060000000005000000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x7000000060601c00000006060000000005000000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x7000000000000060601c00000006060000000005000000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x700000000000000060601c00000006060000000005000000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x700000000000000000000060601c00000006060000000005000000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x7000000000000000000000060601c00000006060000000005000000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x70000000000000000000000060601c00000006060000000005000000 .white)⟩]) (by decide) (.cons h6516 (.cons h6517 (.cons h6525 (.cons h6526 (.cons h6527 (.cons h6528 (.cons h6529 .nil)))))))

theorem step6531 (h6530 : Safe .white (position 0x70000000000000060601c00000006060000000005000000 .black)) : Safe .white (position 0x70000000000000060600c00000106060000000005000000 .white) :=
  node_sound (es := [⟨⟨(4,2),(3,3),none⟩,some (position 0x70000000000000060601c00000006060000000005000000 .black)⟩]) (by decide) (.cons h6530 .nil)

theorem step6532  : Safe .white (position 0x70000000000000060601c00000006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6533 (h6517 : Safe .white (position 0x7000000060601c00000006060000000005000000 .white)) (h6532 : Safe .white (position 0x70000000000000060601c00000006060000000005000000 .white)) (h6528 : Safe .white (position 0x7000000000000000000000060601c00000006060000000005000000 .white)) (h6529 : Safe .white (position 0x70000000000000000000000060601c00000006060000000005000000 .white)) : Safe .white (position 0x700000000000000060601c00000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,5),(7,4),none⟩,some (position 0x7000000060601c00000006060000000005000000 .white)⟩, ⟨⟨(7,5),(6,5),none⟩,some (position 0x70000000000000060601c00000006060000000005000000 .white)⟩, ⟨⟨(7,5),(6,6),none⟩,some (position 0x7000000000000000000000060601c00000006060000000005000000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x70000000000000000000000060601c00000006060000000005000000 .white)⟩]) (by decide) (.cons h6517 (.cons h6532 (.cons h6528 (.cons h6529 .nil))))

theorem step6534 (h6533 : Safe .white (position 0x700000000000000060601c00000006060000000005000000 .black)) : Safe .white (position 0x700000000000000060600c00000106060000000005000000 .white) :=
  node_sound (es := [⟨⟨(4,2),(3,3),none⟩,some (position 0x700000000000000060601c00000006060000000005000000 .black)⟩]) (by decide) (.cons h6533 .nil)

theorem step6535 (h6519 : Safe .white (position 0x67600c00000106060000000005000000 .white)) (h6524 : Safe .white (position 0x70600c00000106060000000005000000 .white)) (h6531 : Safe .white (position 0x70000000000000060600c00000106060000000005000000 .white)) (h6534 : Safe .white (position 0x700000000000000060600c00000106060000000005000000 .white)) : Safe .white (position 0x7000000060600c00000106060000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0x67600c00000106060000000005000000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0x70600c00000106060000000005000000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x70000000000000060600c00000106060000000005000000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x700000000000000060600c00000106060000000005000000 .white)⟩]) (by decide) (.cons h6519 (.cons h6524 (.cons h6531 (.cons h6534 .nil))))

theorem step6536 (h6535 : Safe .white (position 0x7000000060600c00000106060000000005000000 .black)) : Safe .white (position 0x7000000060600c00000006060000100005000000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,2),none⟩,some (position 0x7000000060600c00000106060000000005000000 .black)⟩]) (by decide) (.cons h6535 .nil)

theorem step6537 (h6468 : Safe .white (position 0xc0067600000000006060000100005000000 .white)) (h6484 : Safe .white (position 0xc0070600000000006060000100005000000 .white)) (h6507 : Safe .white (position 0x700000000000c0060600000000006060000100005000000 .white)) (h6512 : Safe .white (position 0x7000000000000c0060600000000006060000100005000000 .white)) (h6536 : Safe .white (position 0x7000000060600c00000006060000100005000000 .white)) : Safe .white (position 0x70000c0060600000000006060000100005000000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0xc0067600000000006060000100005000000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0xc0070600000000006060000100005000000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x700000000000c0060600000000006060000100005000000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x7000000000000c0060600000000006060000100005000000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7000000060600c00000006060000100005000000 .white)⟩]) (by decide) (.cons h6468 (.cons h6484 (.cons h6507 (.cons h6512 (.cons h6536 .nil)))))

theorem step6538 (h6537 : Safe .white (position 0x70000c0060600000000006060000100005000000 .black)) : Safe .white (position 0x70000c0060600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(4,0),(3,1),none⟩,some (position 0x70000c0060600000000006060000100005000000 .black)⟩]) (by decide) (.cons h6537 .nil)

theorem step6539  : Safe .white (position 0xc0060600100070006060000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6540 (h6539 : Safe .white (position 0xc0060600100070006060000000005000000 .white)) (h6439 : Safe .white (position 0xc0060700100000006060000000005000000 .white)) (h6441 : Safe .white (position 0xc0070600100000006060000000005000000 .white)) (h6485 : Safe .white (position 0x700c0060600100000006060000000005000000 .white)) (h6491 : Safe .white (position 0x70000c0060600100000006060000000005000000 .white)) : Safe .white (position 0xc0067600100000006060000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0xc0060600100070006060000000005000000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0xc0060700100000006060000000005000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0xc0070600100000006060000000005000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x700c0060600100000006060000000005000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x70000c0060600100000006060000000005000000 .white)⟩]) (by decide) (.cons h6539 (.cons h6439 (.cons h6441 (.cons h6485 (.cons h6491 .nil)))))

theorem step6541 (h6540 : Safe .white (position 0xc0067600100000006060000000005000000 .black)) : Safe .white (position 0xc0067600000000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0xc0067600100000006060000000005000000 .black)⟩]) (by decide) (.cons h6540 .nil)

theorem step6542  : Safe .white (position 0x7000000060600c00000016060000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessEarlierStrategy
