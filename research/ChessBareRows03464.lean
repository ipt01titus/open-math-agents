import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step3464  : Safe .white (position 0x2c60000006000000000004000705010000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3465  : Safe .white (position 0x2c60000006000000000004070005010000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3466 (h3462 : Safe .white (position 0x2c60000006000000000004000005010007 .white)) (h3463 : Safe .white (position 0x2c60000006000000000004000005010700 .white)) (h3464 : Safe .white (position 0x2c60000006000000000004000705010000 .white)) (h3465 : Safe .white (position 0x2c60000006000000000004070005010000 .white)) : Safe .white (position 0x2c60000006000000000004000005010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,0),none⟩,some (position 0x2c60000006000000000004000005010007 .white)⟩, ⟨⟨(1,0),(2,0),none⟩,some (position 0x2c60000006000000000004000005010700 .white)⟩, ⟨⟨(1,0),(0,1),none⟩,some (position 0x2c60000006000000000004000705010000 .white)⟩, ⟨⟨(1,0),(2,1),none⟩,some (position 0x2c60000006000000000004070005010000 .white)⟩]) (by decide) (.cons h3462 (.cons h3463 (.cons h3464 (.cons h3465 .nil))))

theorem step3467 (h3466 : Safe .white (position 0x2c60000006000000000004000005010070 .black)) : Safe .white (position 0xc60000206000000000004000005010070 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,4),none⟩,some (position 0x2c60000006000000000004000005010070 .black)⟩]) (by decide) (.cons h3466 .nil)

theorem step3468  : Safe .white (position 0x2c60000006000000070004000005010000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3469  : Safe .white (position 0x2c60000006000007000004000005010000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3470 (h3462 : Safe .white (position 0x2c60000006000000000004000005010007 .white)) (h3463 : Safe .white (position 0x2c60000006000000000004000005010700 .white)) (h3464 : Safe .white (position 0x2c60000006000000000004000705010000 .white)) (h3465 : Safe .white (position 0x2c60000006000000000004070005010000 .white)) (h3468 : Safe .white (position 0x2c60000006000000070004000005010000 .white)) (h3469 : Safe .white (position 0x2c60000006000007000004000005010000 .white)) : Safe .white (position 0x2c60000006000000000004007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x2c60000006000000000004000005010007 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x2c60000006000000000004000005010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x2c60000006000000000004000705010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x2c60000006000000000004070005010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x2c60000006000000070004000005010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0x2c60000006000007000004000005010000 .white)⟩]) (by decide) (.cons h3462 (.cons h3463 (.cons h3464 (.cons h3465 (.cons h3468 (.cons h3469 .nil))))))

theorem step3471 (h3470 : Safe .white (position 0x2c60000006000000000004007005010000 .black)) : Safe .white (position 0xc60000206000000000004007005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,4),none⟩,some (position 0x2c60000006000000000004007005010000 .black)⟩]) (by decide) (.cons h3470 .nil)

theorem step3472 (h3467 : Safe .white (position 0xc60000206000000000004000005010070 .white)) (h3471 : Safe .white (position 0xc60000206000000000004007005010000 .white)) : Safe .white (position 0xc60000206000000000004070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0xc60000206000000000004000005010070 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0xc60000206000000000004007005010000 .white)⟩]) (by decide) (.cons h3467 (.cons h3471 .nil))

theorem step3473 (h3472 : Safe .white (position 0xc60000206000000000004070005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60000c06000000000004070005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc60000206000000000004070005010000 .black)⟩]) (by decide) (.cons h3472 .nil)

theorem step3474  : Safe .white (position 0x200c60000406000000070000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3475 (h3441 : Safe .white (position 0x200c60000406000000000000000005010007 .white)) (h3437 : Safe .white (position 0x200c60000406000000000000000005010070 .white)) (h3442 : Safe .white (position 0x200c60000406000000000000000005010700 .white)) (h3443 : Safe .white (position 0x200c60000406000000000000070005010000 .white)) (h3474 : Safe .white (position 0x200c60000406000000070000000005010000 .white)) (h3451 : Safe .white (position 0x200c60000406000007000000000005010000 .white)) : Safe .white (position 0x200c60000406000000000000007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x200c60000406000000000000000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x200c60000406000000000000000005010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x200c60000406000000000000000005010700 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x200c60000406000000000000070005010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x200c60000406000000070000000005010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0x200c60000406000007000000000005010000 .white)⟩]) (by decide) (.cons h3441 (.cons h3437 (.cons h3442 (.cons h3443 (.cons h3474 (.cons h3451 .nil))))))

theorem step3476 (h3475 : Safe .white (position 0x200c60000406000000000000007005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60000406000000000000007005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,4),none⟩,some (position 0x200c60000406000000000000007005010000 .black)⟩]) (by decide) (.cons h3475 .nil)

theorem step3477  : Safe .white (position 0x200c60000400000000070000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3478  : Safe .white (position 0x200c60000470000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3479 (h3477 : Safe .white (position 0x200c60000400000000070000000005010000 .white)) (h3478 : Safe .white (position 0x200c60000470000000000000000005010000 .white)) : Safe .white (position 0x200c60000407000000000000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0x200c60000400000000070000000005010000 .white)⟩, ⟨⟨(0,3),(1,3),none⟩,some (position 0x200c60000470000000000000000005010000 .white)⟩]) (by decide) (.cons h3477 (.cons h3478 .nil))

theorem step3480 (h3479 : Safe .white (position 0x200c60000407000000000000000005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60000407000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,4),none⟩,some (position 0x200c60000407000000000000000005010000 .black)⟩]) (by decide) (.cons h3479 .nil)

theorem step3481 (h3474 : Safe .white (position 0x200c60000406000000070000000005010000 .white)) (h3451 : Safe .white (position 0x200c60000406000007000000000005010000 .white)) (h3454 : Safe .white (position 0x200c60000407000000000000000005010000 .white)) : Safe .white (position 0x200c60000476000000000000000005010000 .black) :=
  node_sound (es := [⟨⟨(1,3),(0,2),none⟩,some (position 0x200c60000406000000070000000005010000 .white)⟩, ⟨⟨(1,3),(2,2),none⟩,some (position 0x200c60000406000007000000000005010000 .white)⟩, ⟨⟨(1,3),(0,3),none⟩,some (position 0x200c60000407000000000000000005010000 .white)⟩]) (by decide) (.cons h3474 (.cons h3451 (.cons h3454 .nil)))

theorem step3482 (h3481 : Safe .white (position 0x200c60000476000000000000000005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60000476000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,4),none⟩,some (position 0x200c60000476000000000000000005010000 .black)⟩]) (by decide) (.cons h3481 .nil)

theorem step3483 (h3476 : Safe .white (position 0x200000000000000000000000000000c60000406000000000000007005010000 .white)) (h3453 : Safe .white (position 0x200000000000000000000000000000c60000406000000000000070005010000 .white)) (h3457 : Safe .white (position 0x200000000000000000000000000000c60000406000000070000000005010000 .white)) (h3459 : Safe .white (position 0x200000000000000000000000000000c60000406000007000000000005010000 .white)) (h3480 : Safe .white (position 0x200000000000000000000000000000c60000407000000000000000005010000 .white)) (h3482 : Safe .white (position 0x200000000000000000000000000000c60000476000000000000000005010000 .white)) : Safe .white (position 0x200000000000000000000000000000c60000406000000700000000005010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(1,1),none⟩,some (position 0x200000000000000000000000000000c60000406000000000000007005010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0x200000000000000000000000000000c60000406000000000000070005010000 .white)⟩, ⟨⟨(1,2),(0,2),none⟩,some (position 0x200000000000000000000000000000c60000406000000070000000005010000 .white)⟩, ⟨⟨(1,2),(2,2),none⟩,some (position 0x200000000000000000000000000000c60000406000007000000000005010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0x200000000000000000000000000000c60000407000000000000000005010000 .white)⟩, ⟨⟨(1,2),(1,3),none⟩,some (position 0x200000000000000000000000000000c60000476000000000000000005010000 .white)⟩]) (by decide) (.cons h3476 (.cons h3453 (.cons h3457 (.cons h3459 (.cons h3480 (.cons h3482 .nil))))))

theorem step3484 (h3483 : Safe .white (position 0x200000000000000000000000000000c60000406000000700000000005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60000c06000000700004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,some (position 0x200000000000000000000000000000c60000406000000700000000005010000 .black)⟩]) (by decide) (.cons h3483 .nil)

theorem step3485  : Safe .white (position 0xc60070006000002000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3486  : Safe .white (position 0xc60700006000002000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3487 (h3485 : Safe .white (position 0xc60070006000002000004000005010000 .white)) (h3486 : Safe .white (position 0xc60700006000002000004000005010000 .white)) : Safe .white (position 0xc60000006000702000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0xc60070006000002000004000005010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0xc60700006000002000004000005010000 .white)⟩]) (by decide) (.cons h3485 (.cons h3486 .nil))

theorem step3488 (h3487 : Safe .white (position 0xc60000006000702000004000005010000 .black)) : Safe .white (position 0xc60000206000700000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,2),none⟩,some (position 0xc60000006000702000004000005010000 .black)⟩]) (by decide) (.cons h3487 .nil)

theorem step3489  : Safe .white (position 0x700c60000006000002000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3490  : Safe .white (position 0x70000c60000006000002000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3491  : Safe .white (position 0x70000000000c60000006000002000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3492  : Safe .white (position 0x700000000000c60000006000002000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3493 (h3485 : Safe .white (position 0xc60070006000002000004000005010000 .white)) (h3486 : Safe .white (position 0xc60700006000002000004000005010000 .white)) (h3489 : Safe .white (position 0x700c60000006000002000004000005010000 .white)) (h3490 : Safe .white (position 0x70000c60000006000002000004000005010000 .white)) (h3491 : Safe .white (position 0x70000000000c60000006000002000004000005010000 .white)) (h3492 : Safe .white (position 0x700000000000c60000006000002000004000005010000 .white)) : Safe .white (position 0x7000c60000006000002000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0xc60070006000002000004000005010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0xc60700006000002000004000005010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0x700c60000006000002000004000005010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x70000c60000006000002000004000005010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x70000000000c60000006000002000004000005010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x700000000000c60000006000002000004000005010000 .white)⟩]) (by decide) (.cons h3485 (.cons h3486 (.cons h3489 (.cons h3490 (.cons h3491 (.cons h3492 .nil))))))

theorem step3494 (h3493 : Safe .white (position 0x7000c60000006000002000004000005010000 .black)) : Safe .white (position 0x7000c60000206000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,2),none⟩,some (position 0x7000c60000006000002000004000005010000 .black)⟩]) (by decide) (.cons h3493 .nil)

theorem step3495 (h3488 : Safe .white (position 0xc60000206000700000004000005010000 .white)) (h3494 : Safe .white (position 0x7000c60000206000000000004000005010000 .white)) : Safe .white (position 0xc60007206000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(4,2),none⟩,some (position 0xc60000206000700000004000005010000 .white)⟩, ⟨⟨(3,3),(4,4),none⟩,some (position 0x7000c60000206000000000004000005010000 .white)⟩]) (by decide) (.cons h3488 (.cons h3494 .nil))

theorem step3496 (h3495 : Safe .white (position 0xc60007206000000000004000005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60007c06000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc60007206000000000004000005010000 .black)⟩]) (by decide) (.cons h3495 .nil)

theorem step3497 (h3461 : Safe .white (position 0x200000000000000000000000000000c60000c06000000000004007005010000 .white)) (h3473 : Safe .white (position 0x200000000000000000000000000000c60000c06000000000004070005010000 .white)) (h3484 : Safe .white (position 0x200000000000000000000000000000c60000c06000000700004000005010000 .white)) (h3398 : Safe .white (position 0x200000000000000000000000000000c60000c76000000000004000005010000 .white)) (h3496 : Safe .white (position 0x200000000000000000000000000000c60007c06000000000004000005010000 .white)) : Safe .white (position 0x200000000000000000000000000000c60000c06000007000004000005010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x200000000000000000000000000000c60000c06000000000004007005010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x200000000000000000000000000000c60000c06000000000004070005010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x200000000000000000000000000000c60000c06000000700004000005010000 .white)⟩, ⟨⟨(2,2),(1,3),none⟩,some (position 0x200000000000000000000000000000c60000c76000000000004000005010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0x200000000000000000000000000000c60007c06000000000004000005010000 .white)⟩]) (by decide) (.cons h3461 (.cons h3473 (.cons h3484 (.cons h3398 (.cons h3496 .nil)))))

theorem step3498 (h3497 : Safe .white (position 0x200000000000000000000000000000c60000c06000007000004000005010000 .black)) : Safe .white (position 0x200000000000000000000004000000c60000c06000007000000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x200000000000000000000000000000c60000c06000007000004000005010000 .black)⟩]) (by decide) (.cons h3497 .nil)

theorem step3499 (h3367 : Safe .white (position 0x2000000000000000000000040000c0c60000006000000000000007005010000 .white)) (h3370 : Safe .white (position 0x2000000000000000000000040000c0c60000006000000000000070005010000 .white)) (h3378 : Safe .white (position 0x2000000000000000000000040000c0c60000006000070000000000005010000 .white)) (h3400 : Safe .white (position 0x2000000000000000000000040000c0c60000076000000000000000005010000 .white)) (h3436 : Safe .white (position 0x2000000000000000000000040000c0c60007006000000000000000005010000 .white)) (h3498 : Safe .white (position 0x200000000000000000000004000000c60000c06000007000000000005010000 .white)) : Safe .white (position 0x2000000000000000000000040000c0c60000006000007000000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x2000000000000000000000040000c0c60000006000000000000007005010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x2000000000000000000000040000c0c60000006000000000000070005010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x2000000000000000000000040000c0c60000006000070000000000005010000 .white)⟩, ⟨⟨(2,2),(1,3),none⟩,some (position 0x2000000000000000000000040000c0c60000076000000000000000005010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0x2000000000000000000000040000c0c60007006000000000000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x200000000000000000000004000000c60000c06000007000000000005010000 .white)⟩]) (by decide) (.cons h3367 (.cons h3370 (.cons h3378 (.cons h3400 (.cons h3436 (.cons h3498 .nil))))))

theorem step3500 (h3499 : Safe .white (position 0x2000000000000000000000040000c0c60000006000007000000000005010000 .black)) : Safe .white (position 0x60000000000000040000c0c60000006000007000000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,6),(6,7),some .queen⟩,some (position 0x2000000000000000000000040000c0c60000006000007000000000005010000 .black)⟩]) (by decide) (.cons h3499 .nil)

theorem step3501  : Safe .white (position 0x20c60000006000006000004000005010070 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3502  : Safe .white (position 0x20c60000006000006000004000705010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3503  : Safe .white (position 0x20c60000006000006000004007005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3504 (h3501 : Safe .white (position 0x20c60000006000006000004000005010070 .white)) (h3502 : Safe .white (position 0x20c60000006000006000004000705010000 .white)) (h3503 : Safe .white (position 0x20c60000006000006000004007005010000 .white)) : Safe .white (position 0x20c60000006000006000004000005010007 .black) :=
  node_sound (es := [⟨⟨(0,0),(1,0),none⟩,some (position 0x20c60000006000006000004000005010070 .white)⟩, ⟨⟨(0,0),(0,1),none⟩,some (position 0x20c60000006000006000004000705010000 .white)⟩, ⟨⟨(0,0),(1,1),none⟩,some (position 0x20c60000006000006000004007005010000 .white)⟩]) (by decide) (.cons h3501 (.cons h3502 (.cons h3503 .nil)))

theorem step3505 (h3504 : Safe .white (position 0x20c60000006000006000004000005010007 .black)) : Safe .white (position 0xc0c60000206000006000004000005010007 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x20c60000006000006000004000005010007 .black)⟩]) (by decide) (.cons h3504 .nil)

theorem step3506  : Safe .white (position 0x20c60000006000006000004070005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3507 (h3501 : Safe .white (position 0x20c60000006000006000004000005010070 .white)) (h3503 : Safe .white (position 0x20c60000006000006000004007005010000 .white)) (h3506 : Safe .white (position 0x20c60000006000006000004070005010000 .white)) : Safe .white (position 0x20c60000006000006000004000005010700 .black) :=
  node_sound (es := [⟨⟨(2,0),(1,0),none⟩,some (position 0x20c60000006000006000004000005010070 .white)⟩, ⟨⟨(2,0),(1,1),none⟩,some (position 0x20c60000006000006000004007005010000 .white)⟩, ⟨⟨(2,0),(2,1),none⟩,some (position 0x20c60000006000006000004070005010000 .white)⟩]) (by decide) (.cons h3501 (.cons h3503 (.cons h3506 .nil)))

theorem step3508 (h3507 : Safe .white (position 0x20c60000006000006000004000005010700 .black)) : Safe .white (position 0xc0c60000206000006000004000005010700 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x20c60000006000006000004000005010700 .black)⟩]) (by decide) (.cons h3507 .nil)

theorem step3509  : Safe .white (position 0x20c60000006000006000004000005010007 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3510  : Safe .white (position 0x20c60000006000006000004000005010700 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3511  : Safe .white (position 0x20c60000006000006700004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3512 (h3509 : Safe .white (position 0x20c60000006000006000004000005010007 .white)) (h3501 : Safe .white (position 0x20c60000006000006000004000005010070 .white)) (h3510 : Safe .white (position 0x20c60000006000006000004000005010700 .white)) (h3502 : Safe .white (position 0x20c60000006000006000004000705010000 .white)) (h3506 : Safe .white (position 0x20c60000006000006000004070005010000 .white)) (h3511 : Safe .white (position 0x20c60000006000006700004000005010000 .white)) : Safe .white (position 0x20c60000006000006000004007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x20c60000006000006000004000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x20c60000006000006000004000005010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x20c60000006000006000004000005010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x20c60000006000006000004000705010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x20c60000006000006000004070005010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x20c60000006000006700004000005010000 .white)⟩]) (by decide) (.cons h3509 (.cons h3501 (.cons h3510 (.cons h3502 (.cons h3506 (.cons h3511 .nil))))))

theorem step3513 (h3512 : Safe .white (position 0x20c60000006000006000004007005010000 .black)) : Safe .white (position 0xc0c60000206000006000004007005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x20c60000006000006000004007005010000 .black)⟩]) (by decide) (.cons h3512 .nil)

theorem step3514 (h3501 : Safe .white (position 0x20c60000006000006000004000005010070 .white)) (h3510 : Safe .white (position 0x20c60000006000006000004000005010700 .white)) (h3503 : Safe .white (position 0x20c60000006000006000004007005010000 .white)) (h3511 : Safe .white (position 0x20c60000006000006700004000005010000 .white)) : Safe .white (position 0x20c60000006000006000004070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x20c60000006000006000004000005010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x20c60000006000006000004000005010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x20c60000006000006000004007005010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x20c60000006000006700004000005010000 .white)⟩]) (by decide) (.cons h3501 (.cons h3510 (.cons h3503 (.cons h3511 .nil))))

theorem step3515 (h3514 : Safe .white (position 0x20c60000006000006000004070005010000 .black)) : Safe .white (position 0xc0c60000206000006000004070005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x20c60000006000006000004070005010000 .black)⟩]) (by decide) (.cons h3514 .nil)

theorem step3516 (h3505 : Safe .white (position 0xc0c60000206000006000004000005010007 .white)) (h3508 : Safe .white (position 0xc0c60000206000006000004000005010700 .white)) (h3513 : Safe .white (position 0xc0c60000206000006000004007005010000 .white)) (h3515 : Safe .white (position 0xc0c60000206000006000004070005010000 .white)) : Safe .white (position 0xc0c60000206000006000004000005010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,0),none⟩,some (position 0xc0c60000206000006000004000005010007 .white)⟩, ⟨⟨(1,0),(2,0),none⟩,some (position 0xc0c60000206000006000004000005010700 .white)⟩, ⟨⟨(1,0),(1,1),none⟩,some (position 0xc0c60000206000006000004007005010000 .white)⟩, ⟨⟨(1,0),(2,1),none⟩,some (position 0xc0c60000206000006000004070005010000 .white)⟩]) (by decide) (.cons h3505 (.cons h3508 (.cons h3513 (.cons h3515 .nil))))

theorem step3517 (h3516 : Safe .white (position 0xc0c60000206000006000004000005010070 .black)) : Safe .white (position 0x2000000000000000000000000000c0c60000006000006000004000005010070 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc0c60000206000006000004000005010070 .black)⟩]) (by decide) (.cons h3516 .nil)

theorem step3518 (h3509 : Safe .white (position 0x20c60000006000006000004000005010007 .white)) (h3510 : Safe .white (position 0x20c60000006000006000004000005010700 .white)) (h3502 : Safe .white (position 0x20c60000006000006000004000705010000 .white)) (h3503 : Safe .white (position 0x20c60000006000006000004007005010000 .white)) (h3506 : Safe .white (position 0x20c60000006000006000004070005010000 .white)) : Safe .white (position 0x20c60000006000006000004000005010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,0),none⟩,some (position 0x20c60000006000006000004000005010007 .white)⟩, ⟨⟨(1,0),(2,0),none⟩,some (position 0x20c60000006000006000004000005010700 .white)⟩, ⟨⟨(1,0),(0,1),none⟩,some (position 0x20c60000006000006000004000705010000 .white)⟩, ⟨⟨(1,0),(1,1),none⟩,some (position 0x20c60000006000006000004007005010000 .white)⟩, ⟨⟨(1,0),(2,1),none⟩,some (position 0x20c60000006000006000004070005010000 .white)⟩]) (by decide) (.cons h3509 (.cons h3510 (.cons h3502 (.cons h3503 (.cons h3506 .nil)))))

theorem step3519 (h3518 : Safe .white (position 0x20c60000006000006000004000005010070 .black)) : Safe .white (position 0x2000c0c60000006000006000004000005010070 .white) :=
  node_sound (es := [⟨⟨(6,4),(2,4),none⟩,some (position 0x20c60000006000006000004000005010070 .black)⟩]) (by decide) (.cons h3518 .nil)

theorem step3520 (h3512 : Safe .white (position 0x20c60000006000006000004007005010000 .black)) : Safe .white (position 0x2000c0c60000006000006000004007005010000 .white) :=
  node_sound (es := [⟨⟨(6,4),(2,4),none⟩,some (position 0x20c60000006000006000004007005010000 .black)⟩]) (by decide) (.cons h3512 .nil)

theorem step3521 (h3514 : Safe .white (position 0x20c60000006000006000004070005010000 .black)) : Safe .white (position 0x2000c0c60000006000006000004070005010000 .white) :=
  node_sound (es := [⟨⟨(6,4),(2,4),none⟩,some (position 0x20c60000006000006000004070005010000 .black)⟩]) (by decide) (.cons h3514 .nil)

theorem step3522 (h3519 : Safe .white (position 0x2000c0c60000006000006000004000005010070 .white)) (h3520 : Safe .white (position 0x2000c0c60000006000006000004007005010000 .white)) (h3521 : Safe .white (position 0x2000c0c60000006000006000004070005010000 .white)) : Safe .white (position 0x2000c0c60000006000006000004000005010700 .black) :=
  node_sound (es := [⟨⟨(2,0),(1,0),none⟩,some (position 0x2000c0c60000006000006000004000005010070 .white)⟩, ⟨⟨(2,0),(1,1),none⟩,some (position 0x2000c0c60000006000006000004007005010000 .white)⟩, ⟨⟨(2,0),(2,1),none⟩,some (position 0x2000c0c60000006000006000004070005010000 .white)⟩]) (by decide) (.cons h3519 (.cons h3520 (.cons h3521 .nil)))

theorem step3523 (h3522 : Safe .white (position 0x2000c0c60000006000006000004000005010700 .black)) : Safe .white (position 0x2000000000000000000000000000c0c60000006000006000004000005010700 .white) :=
  node_sound (es := [⟨⟨(6,7),(6,4),none⟩,some (position 0x2000c0c60000006000006000004000005010700 .black)⟩]) (by decide) (.cons h3522 .nil)

theorem step3524 (h3518 : Safe .white (position 0x20c60000006000006000004000005010070 .black)) : Safe .white (position 0xc0c60000206000006000004000005010070 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x20c60000006000006000004000005010070 .black)⟩]) (by decide) (.cons h3518 .nil)

theorem step3525  : Safe .white (position 0x20c60000007000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3526 (h3502 : Safe .white (position 0x20c60000006000006000004000705010000 .white)) (h3503 : Safe .white (position 0x20c60000006000006000004007005010000 .white)) (h3511 : Safe .white (position 0x20c60000006000006700004000005010000 .white)) (h3525 : Safe .white (position 0x20c60000007000006000004000005010000 .white)) : Safe .white (position 0x20c60000006000006070004000005010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0x20c60000006000006000004000705010000 .white)⟩, ⟨⟨(0,2),(1,1),none⟩,some (position 0x20c60000006000006000004007005010000 .white)⟩, ⟨⟨(0,2),(1,2),none⟩,some (position 0x20c60000006000006700004000005010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0x20c60000007000006000004000005010000 .white)⟩]) (by decide) (.cons h3502 (.cons h3503 (.cons h3511 (.cons h3525 .nil))))

theorem step3527 (h3526 : Safe .white (position 0x20c60000006000006070004000005010000 .black)) : Safe .white (position 0xc0c60000206000006070004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x20c60000006000006070004000005010000 .black)⟩]) (by decide) (.cons h3526 .nil)

theorem step3528 (h3505 : Safe .white (position 0xc0c60000206000006000004000005010007 .white)) (h3524 : Safe .white (position 0xc0c60000206000006000004000005010070 .white)) (h3508 : Safe .white (position 0xc0c60000206000006000004000005010700 .white)) (h3515 : Safe .white (position 0xc0c60000206000006000004070005010000 .white)) (h3527 : Safe .white (position 0xc0c60000206000006070004000005010000 .white)) : Safe .white (position 0xc0c60000206000006000004007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0xc0c60000206000006000004000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0xc0c60000206000006000004000005010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0xc0c60000206000006000004000005010700 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0xc0c60000206000006000004070005010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0xc0c60000206000006070004000005010000 .white)⟩]) (by decide) (.cons h3505 (.cons h3524 (.cons h3508 (.cons h3515 (.cons h3527 .nil)))))

theorem step3529 (h3528 : Safe .white (position 0xc0c60000206000006000004007005010000 .black)) : Safe .white (position 0x2000000000000000000000000000c0c60000006000006000004007005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc0c60000206000006000004007005010000 .black)⟩]) (by decide) (.cons h3528 .nil)

theorem step3530  : Safe .white (position 0x200c60000406000006000000000005010007 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3531  : Safe .white (position 0x200c60000406000006000000000005010700 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3532  : Safe .white (position 0x200c60000406000006000000007005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3533  : Safe .white (position 0x200c60000406000006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3534 (h3530 : Safe .white (position 0x200c60000406000006000000000005010007 .white)) (h3531 : Safe .white (position 0x200c60000406000006000000000005010700 .white)) (h3532 : Safe .white (position 0x200c60000406000006000000007005010000 .white)) (h3533 : Safe .white (position 0x200c60000406000006000000070005010000 .white)) : Safe .white (position 0x200c60000406000006000000000005010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,0),none⟩,some (position 0x200c60000406000006000000000005010007 .white)⟩, ⟨⟨(1,0),(2,0),none⟩,some (position 0x200c60000406000006000000000005010700 .white)⟩, ⟨⟨(1,0),(1,1),none⟩,some (position 0x200c60000406000006000000007005010000 .white)⟩, ⟨⟨(1,0),(2,1),none⟩,some (position 0x200c60000406000006000000070005010000 .white)⟩]) (by decide) (.cons h3530 (.cons h3531 (.cons h3532 (.cons h3533 .nil))))

theorem step3535 (h3534 : Safe .white (position 0x200c60000406000006000000000005010070 .black)) : Safe .white (position 0x200000000000000000000000000000c60000406000006000000000005010070 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,4),none⟩,some (position 0x200c60000406000006000000000005010070 .black)⟩]) (by decide) (.cons h3534 .nil)

theorem step3536  : Safe .white (position 0x200000c60000406000006000000000005010070 .white) :=
  node_sound (es := [⟨⟨(6,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3537  : Safe .white (position 0x200000c60000406000006000000007005010000 .white) :=
  node_sound (es := [⟨⟨(6,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3538  : Safe .white (position 0x200000c60000406000006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(6,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3539 (h3536 : Safe .white (position 0x200000c60000406000006000000000005010070 .white)) (h3537 : Safe .white (position 0x200000c60000406000006000000007005010000 .white)) (h3538 : Safe .white (position 0x200000c60000406000006000000070005010000 .white)) : Safe .white (position 0x200000c60000406000006000000000005010700 .black) :=
  node_sound (es := [⟨⟨(2,0),(1,0),none⟩,some (position 0x200000c60000406000006000000000005010070 .white)⟩, ⟨⟨(2,0),(1,1),none⟩,some (position 0x200000c60000406000006000000007005010000 .white)⟩, ⟨⟨(2,0),(2,1),none⟩,some (position 0x200000c60000406000006000000070005010000 .white)⟩]) (by decide) (.cons h3536 (.cons h3537 (.cons h3538 .nil)))

theorem step3540 (h3539 : Safe .white (position 0x200000c60000406000006000000000005010700 .black)) : Safe .white (position 0x200000000000000000000000000000c60000406000006000000000005010700 .white) :=
  node_sound (es := [⟨⟨(6,7),(6,4),none⟩,some (position 0x200000c60000406000006000000000005010700 .black)⟩]) (by decide) (.cons h3539 .nil)

theorem step3541  : Safe .white (position 0x200c60000406000006000000000005010070 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3542  : Safe .white (position 0x200c60000406000006070000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3543 (h3530 : Safe .white (position 0x200c60000406000006000000000005010007 .white)) (h3541 : Safe .white (position 0x200c60000406000006000000000005010070 .white)) (h3531 : Safe .white (position 0x200c60000406000006000000000005010700 .white)) (h3533 : Safe .white (position 0x200c60000406000006000000070005010000 .white)) (h3542 : Safe .white (position 0x200c60000406000006070000000005010000 .white)) (h3451 : Safe .white (position 0x200c60000406000007000000000005010000 .white)) : Safe .white (position 0x200c60000406000006000000007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x200c60000406000006000000000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x200c60000406000006000000000005010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x200c60000406000006000000000005010700 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x200c60000406000006000000070005010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x200c60000406000006070000000005010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0x200c60000406000007000000000005010000 .white)⟩]) (by decide) (.cons h3530 (.cons h3541 (.cons h3531 (.cons h3533 (.cons h3542 (.cons h3451 .nil))))))

theorem step3544 (h3543 : Safe .white (position 0x200c60000406000006000000007005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60000406000006000000007005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,4),none⟩,some (position 0x200c60000406000006000000007005010000 .black)⟩]) (by decide) (.cons h3543 .nil)

theorem step3545 (h3535 : Safe .white (position 0x200000000000000000000000000000c60000406000006000000000005010070 .white)) (h3540 : Safe .white (position 0x200000000000000000000000000000c60000406000006000000000005010700 .white)) (h3544 : Safe .white (position 0x200000000000000000000000000000c60000406000006000000007005010000 .white)) (h3459 : Safe .white (position 0x200000000000000000000000000000c60000406000007000000000005010000 .white)) : Safe .white (position 0x200000000000000000000000000000c60000406000006000000070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x200000000000000000000000000000c60000406000006000000000005010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x200000000000000000000000000000c60000406000006000000000005010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x200000000000000000000000000000c60000406000006000000007005010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0x200000000000000000000000000000c60000406000007000000000005010000 .white)⟩]) (by decide) (.cons h3535 (.cons h3540 (.cons h3544 (.cons h3459 .nil))))

theorem step3546 (h3545 : Safe .white (position 0x200000000000000000000000000000c60000406000006000000070005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60000c06000006000004070005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,some (position 0x200000000000000000000000000000c60000406000006000000070005010000 .black)⟩]) (by decide) (.cons h3545 .nil)

theorem step3547 (h3517 : Safe .white (position 0x2000000000000000000000000000c0c60000006000006000004000005010070 .white)) (h3523 : Safe .white (position 0x2000000000000000000000000000c0c60000006000006000004000005010700 .white)) (h3529 : Safe .white (position 0x2000000000000000000000000000c0c60000006000006000004007005010000 .white)) (h3386 : Safe .white (position 0x2000000000000000000000000000c0c60000006000007000004000005010000 .white)) (h3546 : Safe .white (position 0x200000000000000000000000000000c60000c06000006000004070005010000 .white)) : Safe .white (position 0x2000000000000000000000000000c0c60000006000006000004070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x2000000000000000000000000000c0c60000006000006000004000005010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x2000000000000000000000000000c0c60000006000006000004000005010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x2000000000000000000000000000c0c60000006000006000004007005010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0x2000000000000000000000000000c0c60000006000007000004000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x200000000000000000000000000000c60000c06000006000004070005010000 .white)⟩]) (by decide) (.cons h3517 (.cons h3523 (.cons h3529 (.cons h3386 (.cons h3546 .nil)))))

theorem step3548 (h3547 : Safe .white (position 0x2000000000000000000000000000c0c60000006000006000004070005010000 .black)) : Safe .white (position 0x60000000000000000000c0c60000006000006000004070005010000 .white) :=
  node_sound (es := [⟨⟨(6,6),(6,7),some .queen⟩,some (position 0x2000000000000000000000000000c0c60000006000006000004070005010000 .black)⟩]) (by decide) (.cons h3547 .nil)

theorem step3549 (h3380 : Safe .white (position 0x20c60000006000000000004000005010070 .white)) (h3261 : Safe .white (position 0x20c60000006000000000004000705010000 .white)) (h3262 : Safe .white (position 0x20c60000006000000000004007005010000 .white)) : Safe .white (position 0x20c60000006000000000004000005010007 .black) :=
  node_sound (es := [⟨⟨(0,0),(1,0),none⟩,some (position 0x20c60000006000000000004000005010070 .white)⟩, ⟨⟨(0,0),(0,1),none⟩,some (position 0x20c60000006000000000004000705010000 .white)⟩, ⟨⟨(0,0),(1,1),none⟩,some (position 0x20c60000006000000000004007005010000 .white)⟩]) (by decide) (.cons h3380 (.cons h3261 (.cons h3262 .nil)))

theorem step3550 (h3549 : Safe .white (position 0x20c60000006000000000004000005010007 .black)) : Safe .white (position 0xc0c60000206000000000004000005010007 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x20c60000006000000000004000005010007 .black)⟩]) (by decide) (.cons h3549 .nil)

theorem step3551 (h3379 : Safe .white (position 0x20c60000006000000000004000005010007 .white)) (h3261 : Safe .white (position 0x20c60000006000000000004000705010000 .white)) (h3262 : Safe .white (position 0x20c60000006000000000004007005010000 .white)) : Safe .white (position 0x20c60000006000000000004000005010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,0),none⟩,some (position 0x20c60000006000000000004000005010007 .white)⟩, ⟨⟨(1,0),(0,1),none⟩,some (position 0x20c60000006000000000004000705010000 .white)⟩, ⟨⟨(1,0),(1,1),none⟩,some (position 0x20c60000006000000000004007005010000 .white)⟩]) (by decide) (.cons h3379 (.cons h3261 (.cons h3262 .nil)))

theorem step3552 (h3551 : Safe .white (position 0x20c60000006000000000004000005010070 .black)) : Safe .white (position 0xc0c60000206000000000004000005010070 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x20c60000006000000000004000005010070 .black)⟩]) (by decide) (.cons h3551 .nil)

theorem step3553 (h3265 : Safe .white (position 0x20c60000006000000070004000005010000 .black)) : Safe .white (position 0xc0c60000206000000070004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x20c60000006000000070004000005010000 .black)⟩]) (by decide) (.cons h3265 .nil)

theorem step3554 (h3550 : Safe .white (position 0xc0c60000206000000000004000005010007 .white)) (h3552 : Safe .white (position 0xc0c60000206000000000004000005010070 .white)) (h3553 : Safe .white (position 0xc0c60000206000000070004000005010000 .white)) : Safe .white (position 0xc0c60000206000000000004007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0xc0c60000206000000000004000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0xc0c60000206000000000004000005010070 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0xc0c60000206000000070004000005010000 .white)⟩]) (by decide) (.cons h3550 (.cons h3552 (.cons h3553 .nil)))

theorem step3555 (h3554 : Safe .white (position 0xc0c60000206000000000004007005010000 .black)) : Safe .white (position 0x2000000000000000000000000000c0c60000006000000000004007005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc0c60000206000000000004007005010000 .black)⟩]) (by decide) (.cons h3554 .nil)

theorem step3556 (h3552 : Safe .white (position 0xc0c60000206000000000004000005010070 .white)) (h3382 : Safe .white (position 0xc0c60000206000000000004007005010000 .white)) : Safe .white (position 0xc0c60000206000000000004070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0xc0c60000206000000000004000005010070 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0xc0c60000206000000000004007005010000 .white)⟩]) (by decide) (.cons h3552 (.cons h3382 .nil))

theorem step3557 (h3556 : Safe .white (position 0xc0c60000206000000000004070005010000 .black)) : Safe .white (position 0x2000000000000000000000000000c0c60000006000000000004070005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc0c60000206000000000004070005010000 .black)⟩]) (by decide) (.cons h3556 .nil)

theorem step3558 (h3553 : Safe .white (position 0xc0c60000206000000070004000005010000 .white)) : Safe .white (position 0xc0c60000276000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(1,3),(0,2),none⟩,some (position 0xc0c60000206000000070004000005010000 .white)⟩]) (by decide) (.cons h3553 .nil)

theorem step3559 (h3558 : Safe .white (position 0xc0c60000276000000000004000005010000 .black)) : Safe .white (position 0x2000000000000000000000000000c0c60000076000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc0c60000276000000000004000005010000 .black)⟩]) (by decide) (.cons h3558 .nil)

theorem step3560  : Safe .white (position 0x20c60070006000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3561  : Safe .white (position 0x20c60700006000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3562 (h3560 : Safe .white (position 0x20c60070006000000000004000005010000 .white)) (h3561 : Safe .white (position 0x20c60700006000000000004000005010000 .white)) : Safe .white (position 0x20c60000006000700000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0x20c60070006000000000004000005010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x20c60700006000000000004000005010000 .white)⟩]) (by decide) (.cons h3560 (.cons h3561 .nil))

theorem step3563 (h3562 : Safe .white (position 0x20c60000006000700000004000005010000 .black)) : Safe .white (position 0xc0c60000206000700000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x20c60000006000700000004000005010000 .black)⟩]) (by decide) (.cons h3562 .nil)

theorem step3564  : Safe .white (position 0x700000000020c60000006000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3565  : Safe .white (position 0x7000000000020c60000006000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3566 (h3560 : Safe .white (position 0x20c60070006000000000004000005010000 .white)) (h3561 : Safe .white (position 0x20c60700006000000000004000005010000 .white)) (h3564 : Safe .white (position 0x700000000020c60000006000000000004000005010000 .white)) (h3565 : Safe .white (position 0x7000000000020c60000006000000000004000005010000 .white)) : Safe .white (position 0x7020c60000006000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x20c60070006000000000004000005010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x20c60700006000000000004000005010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x700000000020c60000006000000000004000005010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x7000000000020c60000006000000000004000005010000 .white)⟩]) (by decide) (.cons h3560 (.cons h3561 (.cons h3564 (.cons h3565 .nil))))

theorem step3567 (h3566 : Safe .white (position 0x7020c60000006000000000004000005010000 .black)) : Safe .white (position 0x70c0c60000206000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x7020c60000006000000000004000005010000 .black)⟩]) (by decide) (.cons h3566 .nil)

theorem step3568 (h3563 : Safe .white (position 0xc0c60000206000700000004000005010000 .white)) (h3567 : Safe .white (position 0x70c0c60000206000000000004000005010000 .white)) : Safe .white (position 0xc0c60007206000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(4,2),none⟩,some (position 0xc0c60000206000700000004000005010000 .white)⟩, ⟨⟨(3,3),(4,4),none⟩,some (position 0x70c0c60000206000000000004000005010000 .white)⟩]) (by decide) (.cons h3563 (.cons h3567 .nil))

theorem step3569 (h3568 : Safe .white (position 0xc0c60007206000000000004000005010000 .black)) : Safe .white (position 0x2000000000000000000000000000c0c60007006000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc0c60007206000000000004000005010000 .black)⟩]) (by decide) (.cons h3568 .nil)

theorem step3570 (h3471 : Safe .white (position 0xc60000206000000000004007005010000 .white)) : Safe .white (position 0xc60000206000007000004000005010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0xc60000206000000000004007005010000 .white)⟩]) (by decide) (.cons h3471 .nil)

theorem step3571 (h3570 : Safe .white (position 0xc60000206000007000004000005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60000c06000007000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc60000206000007000004000005010000 .black)⟩]) (by decide) (.cons h3570 .nil)

theorem step3572 (h3555 : Safe .white (position 0x2000000000000000000000000000c0c60000006000000000004007005010000 .white)) (h3557 : Safe .white (position 0x2000000000000000000000000000c0c60000006000000000004070005010000 .white)) (h3559 : Safe .white (position 0x2000000000000000000000000000c0c60000076000000000004000005010000 .white)) (h3569 : Safe .white (position 0x2000000000000000000000000000c0c60007006000000000004000005010000 .white)) (h3571 : Safe .white (position 0x200000000000000000000000000000c60000c06000007000004000005010000 .white)) : Safe .white (position 0x2000000000000000000000000000c0c60000006000007000004000005010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x2000000000000000000000000000c0c60000006000000000004007005010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x2000000000000000000000000000c0c60000006000000000004070005010000 .white)⟩, ⟨⟨(2,2),(1,3),none⟩,some (position 0x2000000000000000000000000000c0c60000076000000000004000005010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0x2000000000000000000000000000c0c60007006000000000004000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x200000000000000000000000000000c60000c06000007000004000005010000 .white)⟩]) (by decide) (.cons h3555 (.cons h3557 (.cons h3559 (.cons h3569 (.cons h3571 .nil)))))

theorem step3573 (h3572 : Safe .white (position 0x2000000000000000000000000000c0c60000006000007000004000005010000 .black)) : Safe .white (position 0x60000000000000000000c0c60000006000007000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,6),(6,7),some .queen⟩,some (position 0x2000000000000000000000000000c0c60000006000007000004000005010000 .black)⟩]) (by decide) (.cons h3572 .nil)

theorem step3574  : Safe .white (position 0x20c60070006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3575  : Safe .white (position 0x20c60700006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3576 (h3574 : Safe .white (position 0x20c60070006000006000004000005010000 .white)) (h3575 : Safe .white (position 0x20c60700006000006000004000005010000 .white)) : Safe .white (position 0x20c60000006000706000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0x20c60070006000006000004000005010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x20c60700006000006000004000005010000 .white)⟩]) (by decide) (.cons h3574 (.cons h3575 .nil))

theorem step3577 (h3576 : Safe .white (position 0x20c60000006000706000004000005010000 .black)) : Safe .white (position 0xc0c60000206000706000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x20c60000006000706000004000005010000 .black)⟩]) (by decide) (.cons h3576 .nil)

theorem step3578  : Safe .white (position 0x700000000020c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3579  : Safe .white (position 0x7000000000020c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3580 (h3574 : Safe .white (position 0x20c60070006000006000004000005010000 .white)) (h3575 : Safe .white (position 0x20c60700006000006000004000005010000 .white)) (h3578 : Safe .white (position 0x700000000020c60000006000006000004000005010000 .white)) (h3579 : Safe .white (position 0x7000000000020c60000006000006000004000005010000 .white)) : Safe .white (position 0x7020c60000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x20c60070006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x20c60700006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x700000000020c60000006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x7000000000020c60000006000006000004000005010000 .white)⟩]) (by decide) (.cons h3574 (.cons h3575 (.cons h3578 (.cons h3579 .nil))))

theorem step3581 (h3580 : Safe .white (position 0x7020c60000006000006000004000005010000 .black)) : Safe .white (position 0x70c0c60000206000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x7020c60000006000006000004000005010000 .black)⟩]) (by decide) (.cons h3580 .nil)

theorem step3582  : Safe .white (position 0x70000000000020c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3583 (h3574 : Safe .white (position 0x20c60070006000006000004000005010000 .white)) (h3575 : Safe .white (position 0x20c60700006000006000004000005010000 .white)) (h3578 : Safe .white (position 0x700000000020c60000006000006000004000005010000 .white)) (h3579 : Safe .white (position 0x7000000000020c60000006000006000004000005010000 .white)) (h3582 : Safe .white (position 0x70000000000020c60000006000006000004000005010000 .white)) : Safe .white (position 0x70020c60000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x20c60070006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x20c60700006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700000000020c60000006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000000000020c60000006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x70000000000020c60000006000006000004000005010000 .white)⟩]) (by decide) (.cons h3574 (.cons h3575 (.cons h3578 (.cons h3579 (.cons h3582 .nil)))))

end ChessBareStrategy
