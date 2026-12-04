import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step3584 (h3583 : Safe .white (position 0x70020c60000006000006000004000005010000 .black)) : Safe .white (position 0x700c0c60000206000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x70020c60000006000006000004000005010000 .black)⟩]) (by decide) (.cons h3583 .nil)

theorem step3585 (h3577 : Safe .white (position 0xc0c60000206000706000004000005010000 .white)) (h3581 : Safe .white (position 0x70c0c60000206000006000004000005010000 .white)) (h3584 : Safe .white (position 0x700c0c60000206000006000004000005010000 .white)) : Safe .white (position 0xc0c60070206000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0xc0c60000206000706000004000005010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x70c0c60000206000006000004000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x700c0c60000206000006000004000005010000 .white)⟩]) (by decide) (.cons h3577 (.cons h3581 (.cons h3584 .nil)))

theorem step3586 (h3585 : Safe .white (position 0xc0c60070206000006000004000005010000 .black)) : Safe .white (position 0x2000000000000000000000000000c0c60070006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc0c60070206000006000004000005010000 .black)⟩]) (by decide) (.cons h3585 .nil)

theorem step3587  : Safe .white (position 0x20c60000006000006000704000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3588  : Safe .white (position 0x20c60000006000006007004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3589  : Safe .white (position 0x20c70000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3590 (h3587 : Safe .white (position 0x20c60000006000006000704000005010000 .white)) (h3588 : Safe .white (position 0x20c60000006000006007004000005010000 .white)) (h3575 : Safe .white (position 0x20c60700006000006000004000005010000 .white)) (h3589 : Safe .white (position 0x20c70000006000006000004000005010000 .white)) : Safe .white (position 0x20c60000006070006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x20c60000006000006000704000005010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x20c60000006000006007004000005010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x20c60700006000006000004000005010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x20c70000006000006000004000005010000 .white)⟩]) (by decide) (.cons h3587 (.cons h3588 (.cons h3575 (.cons h3589 .nil))))

theorem step3591 (h3590 : Safe .white (position 0x20c60000006070006000004000005010000 .black)) : Safe .white (position 0xc0c60000206070006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x20c60000006070006000004000005010000 .black)⟩]) (by decide) (.cons h3590 .nil)

theorem step3592 (h3577 : Safe .white (position 0xc0c60000206000706000004000005010000 .white)) (h3591 : Safe .white (position 0xc0c60000206070006000004000005010000 .white)) (h3581 : Safe .white (position 0x70c0c60000206000006000004000005010000 .white)) (h3584 : Safe .white (position 0x700c0c60000206000006000004000005010000 .white)) : Safe .white (position 0xc0c60700206000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc0c60000206000706000004000005010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc0c60000206070006000004000005010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x70c0c60000206000006000004000005010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x700c0c60000206000006000004000005010000 .white)⟩]) (by decide) (.cons h3577 (.cons h3591 (.cons h3581 (.cons h3584 .nil))))

theorem step3593 (h3592 : Safe .white (position 0xc0c60700206000006000004000005010000 .black)) : Safe .white (position 0x2000000000000000000000000000c0c60700006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc0c60700206000006000004000005010000 .black)⟩]) (by decide) (.cons h3592 .nil)

theorem step3594  : Safe .white (position 0x200c60000406000706000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3595  : Safe .white (position 0x200c60700406000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3596 (h3594 : Safe .white (position 0x200c60000406000706000000000005010000 .white)) (h3595 : Safe .white (position 0x200c60700406000006000000000005010000 .white)) : Safe .white (position 0x200c60070406000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x200c60000406000706000000000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x200c60700406000006000000000005010000 .white)⟩]) (by decide) (.cons h3594 (.cons h3595 .nil))

theorem step3597 (h3596 : Safe .white (position 0x200c60070406000006000000000005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60070406000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,4),none⟩,some (position 0x200c60070406000006000000000005010000 .black)⟩]) (by decide) (.cons h3596 .nil)

theorem step3598  : Safe .white (position 0x200000c60070406000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3599 (h3598 : Safe .white (position 0x200000c60070406000006000000000005010000 .white)) : Safe .white (position 0x200000c60700406000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,3),none⟩,some (position 0x200000c60070406000006000000000005010000 .white)⟩]) (by decide) (.cons h3598 .nil)

theorem step3600 (h3599 : Safe .white (position 0x200000c60700406000006000000000005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60700406000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(6,4),none⟩,some (position 0x200000c60700406000006000000000005010000 .black)⟩]) (by decide) (.cons h3599 .nil)

theorem step3601 (h3597 : Safe .white (position 0x200000000000000000000000000000c60070406000006000000000005010000 .white)) (h3600 : Safe .white (position 0x200000000000000000000000000000c60700406000006000000000005010000 .white)) : Safe .white (position 0x200000000000000000000000000000c60000406000706000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0x200000000000000000000000000000c60070406000006000000000005010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x200000000000000000000000000000c60700406000006000000000005010000 .white)⟩]) (by decide) (.cons h3597 (.cons h3600 .nil))

theorem step3602 (h3601 : Safe .white (position 0x200000000000000000000000000000c60000406000706000000000005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60000c06000706000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,some (position 0x200000000000000000000000000000c60000406000706000000000005010000 .black)⟩]) (by decide) (.cons h3601 .nil)

theorem step3603 (h3586 : Safe .white (position 0x2000000000000000000000000000c0c60070006000006000004000005010000 .white)) (h3593 : Safe .white (position 0x2000000000000000000000000000c0c60700006000006000004000005010000 .white)) (h3602 : Safe .white (position 0x200000000000000000000000000000c60000c06000706000004000005010000 .white)) : Safe .white (position 0x2000000000000000000000000000c0c60000006000706000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0x2000000000000000000000000000c0c60070006000006000004000005010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x2000000000000000000000000000c0c60700006000006000004000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x200000000000000000000000000000c60000c06000706000004000005010000 .white)⟩]) (by decide) (.cons h3586 (.cons h3593 (.cons h3602 .nil)))

theorem step3604 (h3603 : Safe .white (position 0x2000000000000000000000000000c0c60000006000706000004000005010000 .black)) : Safe .white (position 0x60000000000000000000c0c60000006000706000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,6),(6,7),some .queen⟩,some (position 0x2000000000000000000000000000c0c60000006000706000004000005010000 .black)⟩]) (by decide) (.cons h3603 .nil)

theorem step3605 (h3575 : Safe .white (position 0x20c60700006000006000004000005010000 .white)) : Safe .white (position 0x20c60070006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(5,3),none⟩,some (position 0x20c60700006000006000004000005010000 .white)⟩]) (by decide) (.cons h3575 .nil)

theorem step3606 (h3605 : Safe .white (position 0x20c60070006000006000004000005010000 .black)) : Safe .white (position 0x2000c0c60070006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,4),(2,4),none⟩,some (position 0x20c60070006000006000004000005010000 .black)⟩]) (by decide) (.cons h3605 .nil)

theorem step3607 (h3606 : Safe .white (position 0x2000c0c60070006000006000004000005010000 .white)) : Safe .white (position 0x2000c0c60000006000706000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0x2000c0c60070006000006000004000005010000 .white)⟩]) (by decide) (.cons h3606 .nil)

theorem step3608 (h3607 : Safe .white (position 0x2000c0c60000006000706000004000005010000 .black)) : Safe .white (position 0x2000000000000000000000000000c0c60000006000706000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(6,4),none⟩,some (position 0x2000c0c60000006000706000004000005010000 .black)⟩]) (by decide) (.cons h3607 .nil)

theorem step3609  : Safe .white (position 0xc0260000006000706000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3610  : Safe .white (position 0xc0260000006070006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3611  : Safe .white (position 0xc0260070006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3612  : Safe .white (position 0x70c0260000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3613  : Safe .white (position 0x700c0260000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3614  : Safe .white (position 0x260700c06000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3615 (h3609 : Safe .white (position 0xc0260000006000706000004000005010000 .white)) (h3610 : Safe .white (position 0xc0260000006070006000004000005010000 .white)) (h3611 : Safe .white (position 0xc0260070006000006000004000005010000 .white)) (h3612 : Safe .white (position 0x70c0260000006000006000004000005010000 .white)) (h3613 : Safe .white (position 0x700c0260000006000006000004000005010000 .white)) (h3614 : Safe .white (position 0x260700c06000006000004000005010000 .white)) : Safe .white (position 0xc0260700006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc0260000006000706000004000005010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc0260000006070006000004000005010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc0260070006000006000004000005010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x70c0260000006000006000004000005010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x700c0260000006000006000004000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x260700c06000006000004000005010000 .white)⟩]) (by decide) (.cons h3609 (.cons h3610 (.cons h3611 (.cons h3612 (.cons h3613 (.cons h3614 .nil))))))

theorem step3616 (h3615 : Safe .white (position 0xc0260700006000006000004000005010000 .black)) : Safe .white (position 0x2000000000000000000000c0c60700006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,7),(0,4),none⟩,some (position 0xc0260700006000006000004000005010000 .black)⟩]) (by decide) (.cons h3615 .nil)

theorem step3617  : Safe .white (position 0xc0260700006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3618  : Safe .white (position 0x7000000000c0260000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3619  : Safe .white (position 0x70000000000c0260000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3620  : Safe .white (position 0x700000000000c0260000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3621 (h3611 : Safe .white (position 0xc0260070006000006000004000005010000 .white)) (h3617 : Safe .white (position 0xc0260700006000006000004000005010000 .white)) (h3612 : Safe .white (position 0x70c0260000006000006000004000005010000 .white)) (h3618 : Safe .white (position 0x7000000000c0260000006000006000004000005010000 .white)) (h3619 : Safe .white (position 0x70000000000c0260000006000006000004000005010000 .white)) (h3620 : Safe .white (position 0x700000000000c0260000006000006000004000005010000 .white)) : Safe .white (position 0x700c0260000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc0260070006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc0260700006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x70c0260000006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x700000000000c0260000006000006000004000005010000 .white)⟩]) (by decide) (.cons h3611 (.cons h3617 (.cons h3612 (.cons h3618 (.cons h3619 (.cons h3620 .nil))))))

theorem step3622 (h3621 : Safe .white (position 0x700c0260000006000006000004000005010000 .black)) : Safe .white (position 0x2000000000000000000700c0c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,7),(0,4),none⟩,some (position 0x700c0260000006000006000004000005010000 .black)⟩]) (by decide) (.cons h3621 .nil)

theorem step3623  : Safe .white (position 0x7c0260000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3624  : Safe .white (position 0x70000000c0260000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3625  : Safe .white (position 0x70000000000000000c0260000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3626  : Safe .white (position 0x700000000000000000c0260000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3627  : Safe .white (position 0x70000000000260000c06000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3628 (h3623 : Safe .white (position 0x7c0260000006000006000004000005010000 .white)) (h3612 : Safe .white (position 0x70c0260000006000006000004000005010000 .white)) (h3624 : Safe .white (position 0x70000000c0260000006000006000004000005010000 .white)) (h3618 : Safe .white (position 0x7000000000c0260000006000006000004000005010000 .white)) (h3625 : Safe .white (position 0x70000000000000000c0260000006000006000004000005010000 .white)) (h3626 : Safe .white (position 0x700000000000000000c0260000006000006000004000005010000 .white)) (h3627 : Safe .white (position 0x70000000000260000c06000006000004000005010000 .white)) : Safe .white (position 0x700000000c0260000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0x7c0260000006000006000004000005010000 .white)⟩, ⟨⟨(3,5),(4,4),none⟩,some (position 0x70c0260000006000006000004000005010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x70000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x7000000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700000000000000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000000000260000c06000006000004000005010000 .white)⟩]) (by decide) (.cons h3623 (.cons h3612 (.cons h3624 (.cons h3618 (.cons h3625 (.cons h3626 (.cons h3627 .nil)))))))

theorem step3629 (h3628 : Safe .white (position 0x700000000c0260000006000006000004000005010000 .black)) : Safe .white (position 0x2000000000000700000000c0c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,7),(0,4),none⟩,some (position 0x700000000c0260000006000006000004000005010000 .black)⟩]) (by decide) (.cons h3628 .nil)

theorem step3630  : Safe .white (position 0x700000000c0260000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3631  : Safe .white (position 0x7000000000000000000c0260000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3632  : Safe .white (position 0x700000000000260000c06000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3633 (h3623 : Safe .white (position 0x7c0260000006000006000004000005010000 .white)) (h3612 : Safe .white (position 0x70c0260000006000006000004000005010000 .white)) (h3613 : Safe .white (position 0x700c0260000006000006000004000005010000 .white)) (h3630 : Safe .white (position 0x700000000c0260000006000006000004000005010000 .white)) (h3619 : Safe .white (position 0x70000000000c0260000006000006000004000005010000 .white)) (h3625 : Safe .white (position 0x70000000000000000c0260000006000006000004000005010000 .white)) (h3626 : Safe .white (position 0x700000000000000000c0260000006000006000004000005010000 .white)) (h3631 : Safe .white (position 0x7000000000000000000c0260000006000006000004000005010000 .white)) (h3632 : Safe .white (position 0x700000000000260000c06000006000004000005010000 .white)) : Safe .white (position 0x7000000000c0260000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0x7c0260000006000006000004000005010000 .white)⟩, ⟨⟨(4,5),(4,4),none⟩,some (position 0x70c0260000006000006000004000005010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x700c0260000006000006000004000005010000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x700000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x70000000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x70000000000000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x700000000000000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x7000000000000000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700000000000260000c06000006000004000005010000 .white)⟩]) (by decide) (.cons h3623 (.cons h3612 (.cons h3613 (.cons h3630 (.cons h3619 (.cons h3625 (.cons h3626 (.cons h3631 (.cons h3632 .nil)))))))))

theorem step3634 (h3633 : Safe .white (position 0x7000000000c0260000006000006000004000005010000 .black)) : Safe .white (position 0x2000000000007000000000c0c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,7),(0,4),none⟩,some (position 0x7000000000c0260000006000006000004000005010000 .black)⟩]) (by decide) (.cons h3633 .nil)

theorem step3635  : Safe .white (position 0x70000000000000000000c0260000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3636  : Safe .white (position 0x7000000000000260000c06000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3637 (h3612 : Safe .white (position 0x70c0260000006000006000004000005010000 .white)) (h3613 : Safe .white (position 0x700c0260000006000006000004000005010000 .white)) (h3618 : Safe .white (position 0x7000000000c0260000006000006000004000005010000 .white)) (h3620 : Safe .white (position 0x700000000000c0260000006000006000004000005010000 .white)) (h3626 : Safe .white (position 0x700000000000000000c0260000006000006000004000005010000 .white)) (h3631 : Safe .white (position 0x7000000000000000000c0260000006000006000004000005010000 .white)) (h3635 : Safe .white (position 0x70000000000000000000c0260000006000006000004000005010000 .white)) (h3636 : Safe .white (position 0x7000000000000260000c06000006000004000005010000 .white)) : Safe .white (position 0x70000000000c0260000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(4,4),none⟩,some (position 0x70c0260000006000006000004000005010000 .white)⟩, ⟨⟨(5,5),(5,4),none⟩,some (position 0x700c0260000006000006000004000005010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x7000000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(5,5),(6,5),none⟩,some (position 0x700000000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x700000000000000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x7000000000000000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x70000000000000000000c0260000006000006000004000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7000000000000260000c06000006000004000005010000 .white)⟩]) (by decide) (.cons h3612 (.cons h3613 (.cons h3618 (.cons h3620 (.cons h3626 (.cons h3631 (.cons h3635 (.cons h3636 .nil))))))))

theorem step3638 (h3637 : Safe .white (position 0x70000000000c0260000006000006000004000005010000 .black)) : Safe .white (position 0x2000000000070000000000c0c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,7),(0,4),none⟩,some (position 0x70000000000c0260000006000006000004000005010000 .black)⟩]) (by decide) (.cons h3637 .nil)

theorem step3639  : Safe .white (position 0x260070c06000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3640 (h3639 : Safe .white (position 0x260070c06000006000004000005010000 .white)) (h3614 : Safe .white (position 0x260700c06000006000004000005010000 .white)) (h3627 : Safe .white (position 0x70000000000260000c06000006000004000005010000 .white)) (h3632 : Safe .white (position 0x700000000000260000c06000006000004000005010000 .white)) (h3636 : Safe .white (position 0x7000000000000260000c06000006000004000005010000 .white)) : Safe .white (position 0x7000260000c06000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x260070c06000006000004000005010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x260700c06000006000004000005010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x70000000000260000c06000006000004000005010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x700000000000260000c06000006000004000005010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x7000000000000260000c06000006000004000005010000 .white)⟩]) (by decide) (.cons h3639 (.cons h3614 (.cons h3627 (.cons h3632 (.cons h3636 .nil)))))

theorem step3641 (h3640 : Safe .white (position 0x7000260000c06000006000004000005010000 .black)) : Safe .white (position 0x200000000000000000007000c60000c06000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,7),(0,4),none⟩,some (position 0x7000260000c06000006000004000005010000 .black)⟩]) (by decide) (.cons h3640 .nil)

theorem step3642 (h3616 : Safe .white (position 0x2000000000000000000000c0c60700006000006000004000005010000 .white)) (h3622 : Safe .white (position 0x2000000000000000000700c0c60000006000006000004000005010000 .white)) (h3629 : Safe .white (position 0x2000000000000700000000c0c60000006000006000004000005010000 .white)) (h3634 : Safe .white (position 0x2000000000007000000000c0c60000006000006000004000005010000 .white)) (h3638 : Safe .white (position 0x2000000000070000000000c0c60000006000006000004000005010000 .white)) (h3641 : Safe .white (position 0x200000000000000000007000c60000c06000006000004000005010000 .white)) : Safe .white (position 0x2000000000000000000070c0c60000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(5,3),none⟩,some (position 0x2000000000000000000000c0c60700006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x2000000000000000000700c0c60000006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x2000000000000700000000c0c60000006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x2000000000007000000000c0c60000006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x2000000000070000000000c0c60000006000006000004000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x200000000000000000007000c60000c06000006000004000005010000 .white)⟩]) (by decide) (.cons h3616 (.cons h3622 (.cons h3629 (.cons h3634 (.cons h3638 (.cons h3641 .nil))))))

theorem step3643 (h3642 : Safe .white (position 0x2000000000000000000070c0c60000006000006000004000005010000 .black)) : Safe .white (position 0x2000000000000000000000000070c0c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(0,7),none⟩,some (position 0x2000000000000000000070c0c60000006000006000004000005010000 .black)⟩]) (by decide) (.cons h3642 .nil)

theorem step3644  : Safe .white (position 0x20c60000006070006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3645 (h3644 : Safe .white (position 0x20c60000006070006000004000005010000 .white)) (h3574 : Safe .white (position 0x20c60070006000006000004000005010000 .white)) : Safe .white (position 0x20c60700006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(6,2),none⟩,some (position 0x20c60000006070006000004000005010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x20c60070006000006000004000005010000 .white)⟩]) (by decide) (.cons h3644 (.cons h3574 .nil))

theorem step3646 (h3645 : Safe .white (position 0x20c60700006000006000004000005010000 .black)) : Safe .white (position 0x2c0c60700006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x20c60700006000006000004000005010000 .black)⟩]) (by decide) (.cons h3645 .nil)

theorem step3647  : Safe .white (position 0x700000000000000000020c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3648  : Safe .white (position 0x7000000000000000000020c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3649 (h3578 : Safe .white (position 0x700000000020c60000006000006000004000005010000 .white)) (h3582 : Safe .white (position 0x70000000000020c60000006000006000004000005010000 .white)) (h3647 : Safe .white (position 0x700000000000000000020c60000006000006000004000005010000 .white)) (h3648 : Safe .white (position 0x7000000000000000000020c60000006000006000004000005010000 .white)) : Safe .white (position 0x7000000000020c60000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(4,5),none⟩,some (position 0x700000000020c60000006000006000004000005010000 .white)⟩, ⟨⟨(5,5),(6,5),none⟩,some (position 0x70000000000020c60000006000006000004000005010000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x700000000000000000020c60000006000006000004000005010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x7000000000000000000020c60000006000006000004000005010000 .white)⟩]) (by decide) (.cons h3578 (.cons h3582 (.cons h3647 (.cons h3648 .nil))))

theorem step3650 (h3649 : Safe .white (position 0x7000000000020c60000006000006000004000005010000 .black)) : Safe .white (position 0x70000000002c0c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x7000000000020c60000006000006000004000005010000 .black)⟩]) (by decide) (.cons h3649 .nil)

theorem step3651  : Safe .white (position 0x700000000000020c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3652  : Safe .white (position 0x70000000000000000000020c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3653 (h3579 : Safe .white (position 0x7000000000020c60000006000006000004000005010000 .white)) (h3651 : Safe .white (position 0x700000000000020c60000006000006000004000005010000 .white)) (h3647 : Safe .white (position 0x700000000000000000020c60000006000006000004000005010000 .white)) (h3648 : Safe .white (position 0x7000000000000000000020c60000006000006000004000005010000 .white)) (h3652 : Safe .white (position 0x70000000000000000000020c60000006000006000004000005010000 .white)) : Safe .white (position 0x70000000000020c60000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,5),none⟩,some (position 0x7000000000020c60000006000006000004000005010000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x700000000000020c60000006000006000004000005010000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x700000000000000000020c60000006000006000004000005010000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x7000000000000000000020c60000006000006000004000005010000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x70000000000000000000020c60000006000006000004000005010000 .white)⟩]) (by decide) (.cons h3579 (.cons h3651 (.cons h3647 (.cons h3648 (.cons h3652 .nil)))))

theorem step3654 (h3653 : Safe .white (position 0x70000000000020c60000006000006000004000005010000 .black)) : Safe .white (position 0x700000000002c0c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x70000000000020c60000006000006000004000005010000 .black)⟩]) (by decide) (.cons h3653 .nil)

theorem step3655 (h3646 : Safe .white (position 0x2c0c60700006000006000004000005010000 .white)) (h3650 : Safe .white (position 0x70000000002c0c60000006000006000004000005010000 .white)) (h3654 : Safe .white (position 0x700000000002c0c60000006000006000004000005010000 .white)) : Safe .white (position 0x702c0c60000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(5,3),none⟩,some (position 0x2c0c60700006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000000002c0c60000006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x700000000002c0c60000006000006000004000005010000 .white)⟩]) (by decide) (.cons h3646 (.cons h3650 (.cons h3654 .nil)))

theorem step3656 (h3655 : Safe .white (position 0x702c0c60000006000006000004000005010000 .black)) : Safe .white (position 0x2000000000000000000000000700c0c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,4),none⟩,some (position 0x702c0c60000006000006000004000005010000 .black)⟩]) (by decide) (.cons h3655 .nil)

theorem step3657 (h3576 : Safe .white (position 0x20c60000006000706000004000005010000 .black)) : Safe .white (position 0xc60000206000706000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x20c60000006000706000004000005010000 .black)⟩]) (by decide) (.cons h3576 .nil)

theorem step3658  : Safe .white (position 0x2c60070006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3659  : Safe .white (position 0x2c60700006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3660  : Safe .white (position 0x70000000002c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3661  : Safe .white (position 0x700000000002c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3662  : Safe .white (position 0x7000000000002c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3663 (h3658 : Safe .white (position 0x2c60070006000006000004000005010000 .white)) (h3659 : Safe .white (position 0x2c60700006000006000004000005010000 .white)) (h3660 : Safe .white (position 0x70000000002c60000006000006000004000005010000 .white)) (h3661 : Safe .white (position 0x700000000002c60000006000006000004000005010000 .white)) (h3662 : Safe .white (position 0x7000000000002c60000006000006000004000005010000 .white)) : Safe .white (position 0x7002c60000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x2c60070006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x2c60700006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x70000000002c60000006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x700000000002c60000006000006000004000005010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x7000000000002c60000006000006000004000005010000 .white)⟩]) (by decide) (.cons h3658 (.cons h3659 (.cons h3660 (.cons h3661 (.cons h3662 .nil)))))

theorem step3664 (h3663 : Safe .white (position 0x7002c60000006000006000004000005010000 .black)) : Safe .white (position 0x7000c60000206000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,4),none⟩,some (position 0x7002c60000006000006000004000005010000 .black)⟩]) (by decide) (.cons h3663 .nil)

theorem step3665  : Safe .white (position 0x70000000000002c60000006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3666 (h3658 : Safe .white (position 0x2c60070006000006000004000005010000 .white)) (h3659 : Safe .white (position 0x2c60700006000006000004000005010000 .white)) (h3661 : Safe .white (position 0x700000000002c60000006000006000004000005010000 .white)) (h3662 : Safe .white (position 0x7000000000002c60000006000006000004000005010000 .white)) (h3665 : Safe .white (position 0x70000000000002c60000006000006000004000005010000 .white)) : Safe .white (position 0x70002c60000006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x2c60070006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x2c60700006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700000000002c60000006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000000000002c60000006000006000004000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x70000000000002c60000006000006000004000005010000 .white)⟩]) (by decide) (.cons h3658 (.cons h3659 (.cons h3661 (.cons h3662 (.cons h3665 .nil)))))

theorem step3667 (h3666 : Safe .white (position 0x70002c60000006000006000004000005010000 .black)) : Safe .white (position 0x70000c60000206000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,4),none⟩,some (position 0x70002c60000006000006000004000005010000 .black)⟩]) (by decide) (.cons h3666 .nil)

theorem step3668 (h3657 : Safe .white (position 0xc60000206000706000004000005010000 .white)) (h3664 : Safe .white (position 0x7000c60000206000006000004000005010000 .white)) (h3667 : Safe .white (position 0x70000c60000206000006000004000005010000 .white)) : Safe .white (position 0xc60070206000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0xc60000206000706000004000005010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x7000c60000206000006000004000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x70000c60000206000006000004000005010000 .white)⟩]) (by decide) (.cons h3657 (.cons h3664 (.cons h3667 .nil)))

theorem step3669 (h3668 : Safe .white (position 0xc60070206000006000004000005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60070c06000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc60070206000006000004000005010000 .black)⟩]) (by decide) (.cons h3668 .nil)

theorem step3670 (h3608 : Safe .white (position 0x2000000000000000000000000000c0c60000006000706000004000005010000 .white)) (h3593 : Safe .white (position 0x2000000000000000000000000000c0c60700006000006000004000005010000 .white)) (h3643 : Safe .white (position 0x2000000000000000000000000070c0c60000006000006000004000005010000 .white)) (h3656 : Safe .white (position 0x2000000000000000000000000700c0c60000006000006000004000005010000 .white)) (h3669 : Safe .white (position 0x200000000000000000000000000000c60070c06000006000004000005010000 .white)) : Safe .white (position 0x2000000000000000000000000000c0c60070006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x2000000000000000000000000000c0c60000006000706000004000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x2000000000000000000000000000c0c60700006000006000004000005010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x2000000000000000000000000070c0c60000006000006000004000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x2000000000000000000000000700c0c60000006000006000004000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x200000000000000000000000000000c60070c06000006000004000005010000 .white)⟩]) (by decide) (.cons h3608 (.cons h3593 (.cons h3643 (.cons h3656 (.cons h3669 .nil)))))

theorem step3671 (h3670 : Safe .white (position 0x2000000000000000000000000000c0c60070006000006000004000005010000 .black)) : Safe .white (position 0x60000000000000000000c0c60070006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,6),(6,7),some .queen⟩,some (position 0x2000000000000000000000000000c0c60070006000006000004000005010000 .black)⟩]) (by decide) (.cons h3670 .nil)

theorem step3672 (h3548 : Safe .white (position 0x60000000000000000000c0c60000006000006000004070005010000 .white)) (h3573 : Safe .white (position 0x60000000000000000000c0c60000006000007000004000005010000 .white)) (h3604 : Safe .white (position 0x60000000000000000000c0c60000006000706000004000005010000 .white)) (h3671 : Safe .white (position 0x60000000000000000000c0c60070006000006000004000005010000 .white)) : Safe .white (position 0x60000000000000000000c0c60000006000076000004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x60000000000000000000c0c60000006000006000004070005010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x60000000000000000000c0c60000006000007000004000005010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x60000000000000000000c0c60000006000706000004000005010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x60000000000000000000c0c60070006000006000004000005010000 .white)⟩]) (by decide) (.cons h3548 (.cons h3573 (.cons h3604 (.cons h3671 .nil))))

theorem step3673 (h3672 : Safe .white (position 0x60000000000000000000c0c60000006000076000004000005010000 .black)) : Safe .white (position 0x60000000000000040000c0c60000006000076000000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x60000000000000000000c0c60000006000076000004000005010000 .black)⟩]) (by decide) (.cons h3672 .nil)

theorem step3674  : Safe .white (position 0x4000020c60070006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3675  : Safe .white (position 0x4000020c60700006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3676 (h3237 : Safe .white (position 0x4000020c60000006000076000000000005010000 .white)) (h3674 : Safe .white (position 0x4000020c60070006000006000000000005010000 .white)) (h3675 : Safe .white (position 0x4000020c60700006000006000000000005010000 .white)) : Safe .white (position 0x4000020c60000006000706000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x4000020c60000006000076000000000005010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x4000020c60070006000006000000000005010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x4000020c60700006000006000000000005010000 .white)⟩]) (by decide) (.cons h3237 (.cons h3674 (.cons h3675 .nil)))

theorem step3677 (h3676 : Safe .white (position 0x4000020c60000006000706000000000005010000 .black)) : Safe .white (position 0x40000c0c60000206000706000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x4000020c60000006000706000000000005010000 .black)⟩]) (by decide) (.cons h3676 .nil)

theorem step3678  : Safe .white (position 0x700004000020c60000006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3679  : Safe .white (position 0x7000004000020c60000006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3680 (h3674 : Safe .white (position 0x4000020c60070006000006000000000005010000 .white)) (h3675 : Safe .white (position 0x4000020c60700006000006000000000005010000 .white)) (h3678 : Safe .white (position 0x700004000020c60000006000006000000000005010000 .white)) (h3679 : Safe .white (position 0x7000004000020c60000006000006000000000005010000 .white)) : Safe .white (position 0x4007020c60000006000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x4000020c60070006000006000000000005010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x4000020c60700006000006000000000005010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x700004000020c60000006000006000000000005010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x7000004000020c60000006000006000000000005010000 .white)⟩]) (by decide) (.cons h3674 (.cons h3675 (.cons h3678 (.cons h3679 .nil))))

theorem step3681 (h3680 : Safe .white (position 0x4007020c60000006000006000000000005010000 .black)) : Safe .white (position 0x40070c0c60000206000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x4007020c60000006000006000000000005010000 .black)⟩]) (by decide) (.cons h3680 .nil)

theorem step3682 (h3674 : Safe .white (position 0x4000020c60070006000006000000000005010000 .white)) (h3675 : Safe .white (position 0x4000020c60700006000006000000000005010000 .white)) (h3678 : Safe .white (position 0x700004000020c60000006000006000000000005010000 .white)) (h3679 : Safe .white (position 0x7000004000020c60000006000006000000000005010000 .white)) : Safe .white (position 0x4070020c60000006000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x4000020c60070006000006000000000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x4000020c60700006000006000000000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700004000020c60000006000006000000000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000004000020c60000006000006000000000005010000 .white)⟩]) (by decide) (.cons h3674 (.cons h3675 (.cons h3678 (.cons h3679 .nil))))

theorem step3683 (h3682 : Safe .white (position 0x4070020c60000006000006000000000005010000 .black)) : Safe .white (position 0x40700c0c60000206000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x4070020c60000006000006000000000005010000 .black)⟩]) (by decide) (.cons h3682 .nil)

theorem step3684 (h3677 : Safe .white (position 0x40000c0c60000206000706000000000005010000 .white)) (h3681 : Safe .white (position 0x40070c0c60000206000006000000000005010000 .white)) (h3683 : Safe .white (position 0x40700c0c60000206000006000000000005010000 .white)) : Safe .white (position 0x40000c0c60070206000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0c60000206000706000000000005010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x40070c0c60000206000006000000000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0c60000206000006000000000005010000 .white)⟩]) (by decide) (.cons h3677 (.cons h3681 (.cons h3683 .nil)))

theorem step3685 (h3684 : Safe .white (position 0x40000c0c60070206000006000000000005010000 .black)) : Safe .white (position 0x2000000000000000000000040000c0c60070006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0x40000c0c60070206000006000000000005010000 .black)⟩]) (by decide) (.cons h3684 .nil)

theorem step3686  : Safe .white (position 0x20c60700006004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3687  : Safe .white (position 0x700000000020c60000006004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3688  : Safe .white (position 0x7000000000020c60000006004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3689 (h3686 : Safe .white (position 0x20c60700006004006000000000005010000 .white)) (h3687 : Safe .white (position 0x700000000020c60000006004006000000000005010000 .white)) (h3688 : Safe .white (position 0x7000000000020c60000006004006000000000005010000 .white)) : Safe .white (position 0x7020c60000006004006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(5,3),none⟩,some (position 0x20c60700006004006000000000005010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x700000000020c60000006004006000000000005010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x7000000000020c60000006004006000000000005010000 .white)⟩]) (by decide) (.cons h3686 (.cons h3687 (.cons h3688 .nil)))

theorem step3690 (h3689 : Safe .white (position 0x7020c60000006004006000000000005010000 .black)) : Safe .white (position 0x70c0c60000206004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x7020c60000006004006000000000005010000 .black)⟩]) (by decide) (.cons h3689 .nil)

theorem step3691  : Safe .white (position 0x7000000000000000020c60000006004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3692  : Safe .white (position 0x7000000000000000000000020c60000006004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3693  : Safe .white (position 0x700000000000000000000000020c60000006004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3694 (h3691 : Safe .white (position 0x7000000000000000020c60000006004006000000000005010000 .white)) (h3692 : Safe .white (position 0x7000000000000000000000020c60000006004006000000000005010000 .white)) (h3693 : Safe .white (position 0x700000000000000000000000020c60000006004006000000000005010000 .white)) : Safe .white (position 0x700000000000000020c60000006004006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(3,6),none⟩,some (position 0x7000000000000000020c60000006004006000000000005010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x7000000000000000000000020c60000006004006000000000005010000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x700000000000000000000000020c60000006004006000000000005010000 .white)⟩]) (by decide) (.cons h3691 (.cons h3692 (.cons h3693 .nil)))

theorem step3695 (h3694 : Safe .white (position 0x700000000000000020c60000006004006000000000005010000 .black)) : Safe .white (position 0x7000000000000000c0c60000206004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x700000000000000020c60000006004006000000000005010000 .black)⟩]) (by decide) (.cons h3694 .nil)

theorem step3696  : Safe .white (position 0x7000000000000000000000000020c60000006004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3697 (h3687 : Safe .white (position 0x700000000020c60000006004006000000000005010000 .white)) (h3693 : Safe .white (position 0x700000000000000000000000020c60000006004006000000000005010000 .white)) (h3696 : Safe .white (position 0x7000000000000000000000000020c60000006004006000000000005010000 .white)) : Safe .white (position 0x7000000000000000020c60000006004006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,6),(4,5),none⟩,some (position 0x700000000020c60000006004006000000000005010000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x700000000000000000000000020c60000006004006000000000005010000 .white)⟩, ⟨⟨(3,6),(4,7),none⟩,some (position 0x7000000000000000000000000020c60000006004006000000000005010000 .white)⟩]) (by decide) (.cons h3687 (.cons h3693 (.cons h3696 .nil)))

theorem step3698 (h3697 : Safe .white (position 0x7000000000000000020c60000006004006000000000005010000 .black)) : Safe .white (position 0x70000000000000000c0c60000206004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x7000000000000000020c60000006004006000000000005010000 .black)⟩]) (by decide) (.cons h3697 .nil)

theorem step3699  : Safe .white (position 0x700000000000000000020c60000006004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3700 (h3687 : Safe .white (position 0x700000000020c60000006004006000000000005010000 .white)) (h3688 : Safe .white (position 0x7000000000020c60000006004006000000000005010000 .white)) (h3691 : Safe .white (position 0x7000000000000000020c60000006004006000000000005010000 .white)) (h3699 : Safe .white (position 0x700000000000000000020c60000006004006000000000005010000 .white)) (h3693 : Safe .white (position 0x700000000000000000000000020c60000006004006000000000005010000 .white)) (h3696 : Safe .white (position 0x7000000000000000000000000020c60000006004006000000000005010000 .white)) : Safe .white (position 0x70000000000000000020c60000006004006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,6),(4,5),none⟩,some (position 0x700000000020c60000006004006000000000005010000 .white)⟩, ⟨⟨(4,6),(5,5),none⟩,some (position 0x7000000000020c60000006004006000000000005010000 .white)⟩, ⟨⟨(4,6),(3,6),none⟩,some (position 0x7000000000000000020c60000006004006000000000005010000 .white)⟩, ⟨⟨(4,6),(5,6),none⟩,some (position 0x700000000000000000020c60000006004006000000000005010000 .white)⟩, ⟨⟨(4,6),(3,7),none⟩,some (position 0x700000000000000000000000020c60000006004006000000000005010000 .white)⟩, ⟨⟨(4,6),(4,7),none⟩,some (position 0x7000000000000000000000000020c60000006004006000000000005010000 .white)⟩]) (by decide) (.cons h3687 (.cons h3688 (.cons h3691 (.cons h3699 (.cons h3693 (.cons h3696 .nil))))))

theorem step3701 (h3700 : Safe .white (position 0x70000000000000000020c60000006004006000000000005010000 .black)) : Safe .white (position 0x700000000000000000c0c60000206004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x70000000000000000020c60000006004006000000000005010000 .black)⟩]) (by decide) (.cons h3700 .nil)

theorem step3702 (h3690 : Safe .white (position 0x70c0c60000206004006000000000005010000 .white)) (h3695 : Safe .white (position 0x7000000000000000c0c60000206004006000000000005010000 .white)) (h3698 : Safe .white (position 0x70000000000000000c0c60000206004006000000000005010000 .white)) (h3701 : Safe .white (position 0x700000000000000000c0c60000206004006000000000005010000 .white)) : Safe .white (position 0x700000000c0c60000206004006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(4,4),none⟩,some (position 0x70c0c60000206004006000000000005010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000000000000000c0c60000206004006000000000005010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000000000c0c60000206004006000000000005010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700000000000000000c0c60000206004006000000000005010000 .white)⟩]) (by decide) (.cons h3690 (.cons h3695 (.cons h3698 (.cons h3701 .nil))))

theorem step3703 (h3702 : Safe .white (position 0x700000000c0c60000206004006000000000005010000 .black)) : Safe .white (position 0x700040000c0c60000206000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(5,2),none⟩,some (position 0x700000000c0c60000206004006000000000005010000 .black)⟩]) (by decide) (.cons h3702 .nil)

end ChessBareStrategy
