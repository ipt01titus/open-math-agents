import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step3611  : Safe .white (position 0x6000c0060000000000006560004000000010070 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3612  : Safe .white (position 0x6000c0060000000000006560004000700010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3613  : Safe .white (position 0x6000c0060000000000006560004007000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3614 (h3611 : Safe .white (position 0x6000c0060000000000006560004000000010070 .white)) (h3612 : Safe .white (position 0x6000c0060000000000006560004000700010000 .white)) (h3613 : Safe .white (position 0x6000c0060000000000006560004007000010000 .white)) : Safe .white (position 0x6000c0060000000000006560004000000010007 .black) :=
  node_sound (es := [⟨⟨(0,0),(1,0),none⟩,some (position 0x6000c0060000000000006560004000000010070 .white)⟩, ⟨⟨(0,0),(0,1),none⟩,some (position 0x6000c0060000000000006560004000700010000 .white)⟩, ⟨⟨(0,0),(1,1),none⟩,some (position 0x6000c0060000000000006560004007000010000 .white)⟩]) (by decide) (.cons h3611 (.cons h3612 (.cons h3613 .nil)))

theorem step3615 (h3614 : Safe .white (position 0x6000c0060000000000006560004000000010007 .black)) : Safe .white (position 0x6000c0060000000000006060004500000010007 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x6000c0060000000000006560004000000010007 .black)⟩]) (by decide) (.cons h3614 .nil)

theorem step3616  : Safe .white (position 0x6000c0060050000000006060004000000010007 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3617  : Safe .white (position 0x6000c0060050000000006060004000000010070 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3618  : Safe .white (position 0x6000c0060050000000006060004000000010700 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3619  : Safe .white (position 0x6000c0060050000000006060004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3620  : Safe .white (position 0x6000c0060050000000006060004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3621  : Safe .white (position 0x6000c0060050000000006070004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3622  : Safe .white (position 0x6000c0060050000000006760004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3623  : Safe .white (position 0x600000060050c00000006060004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3624 (h3616 : Safe .white (position 0x6000c0060050000000006060004000000010007 .white)) (h3617 : Safe .white (position 0x6000c0060050000000006060004000000010070 .white)) (h3618 : Safe .white (position 0x6000c0060050000000006060004000000010700 .white)) (h3619 : Safe .white (position 0x6000c0060050000000006060004000700010000 .white)) (h3620 : Safe .white (position 0x6000c0060050000000006060004070000010000 .white)) (h3621 : Safe .white (position 0x6000c0060050000000006070004000000010000 .white)) (h3622 : Safe .white (position 0x6000c0060050000000006760004000000010000 .white)) (h3623 : Safe .white (position 0x600000060050c00000006060004007000010000 .white)) : Safe .white (position 0x6000c0060050000000006060004007000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x6000c0060050000000006060004000000010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x6000c0060050000000006060004000000010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x6000c0060050000000006060004000000010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x6000c0060050000000006060004000700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x6000c0060050000000006060004070000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x6000c0060050000000006070004000000010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x6000c0060050000000006760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060050c00000006060004007000010000 .white)⟩]) (by decide) (.cons h3616 (.cons h3617 (.cons h3618 (.cons h3619 (.cons h3620 (.cons h3621 (.cons h3622 (.cons h3623 .nil))))))))

theorem step3625 (h3624 : Safe .white (position 0x6000c0060050000000006060004007000010000 .black)) : Safe .white (position 0x6000c0060000000000006060004507000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x6000c0060050000000006060004007000010000 .black)⟩]) (by decide) (.cons h3624 .nil)

theorem step3626  : Safe .white (position 0x6000c0060050000000006000004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3627  : Safe .white (position 0x6000c0060050000000006000004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3628  : Safe .white (position 0x6000c0060050000000006700004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3629  : Safe .white (position 0x6000c0060050007000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3630  : Safe .white (position 0x600000060050c00000006070004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3631 (h3626 : Safe .white (position 0x6000c0060050000000006000004000700010000 .white)) (h3627 : Safe .white (position 0x6000c0060050000000006000004007000010000 .white)) (h3628 : Safe .white (position 0x6000c0060050000000006700004000000010000 .white)) (h3629 : Safe .white (position 0x6000c0060050007000006000004000000010000 .white)) (h3630 : Safe .white (position 0x600000060050c00000006070004000000010000 .white)) : Safe .white (position 0x6000c0060050000000006070004000000010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0x6000c0060050000000006000004000700010000 .white)⟩, ⟨⟨(0,2),(1,1),none⟩,some (position 0x6000c0060050000000006000004007000010000 .white)⟩, ⟨⟨(0,2),(1,2),none⟩,some (position 0x6000c0060050000000006700004000000010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0x6000c0060050007000006000004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060050c00000006070004000000010000 .white)⟩]) (by decide) (.cons h3626 (.cons h3627 (.cons h3628 (.cons h3629 (.cons h3630 .nil)))))

theorem step3632 (h3631 : Safe .white (position 0x6000c0060050000000006070004000000010000 .black)) : Safe .white (position 0x6000c0060000000000006070004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x6000c0060050000000006070004000000010000 .black)⟩]) (by decide) (.cons h3631 .nil)

theorem step3633  : Safe .white (position 0x600000060000c00000006060004500700010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3634 (h3615 : Safe .white (position 0x6000c0060000000000006060004500000010007 .white)) (h3625 : Safe .white (position 0x6000c0060000000000006060004507000010000 .white)) (h3632 : Safe .white (position 0x6000c0060000000000006070004500000010000 .white)) (h3633 : Safe .white (position 0x600000060000c00000006060004500700010000 .white)) : Safe .white (position 0x6000c0060000000000006060004500700010000 .black) :=
  node_sound (es := [⟨⟨(0,1),(0,0),none⟩,some (position 0x6000c0060000000000006060004500000010007 .white)⟩, ⟨⟨(0,1),(1,1),none⟩,some (position 0x6000c0060000000000006060004507000010000 .white)⟩, ⟨⟨(0,1),(0,2),none⟩,some (position 0x6000c0060000000000006070004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060000c00000006060004500700010000 .white)⟩]) (by decide) (.cons h3615 (.cons h3625 (.cons h3632 (.cons h3633 .nil))))

theorem step3635 (h3634 : Safe .white (position 0x6000c0060000000000006060004500700010000 .black)) : Safe .white (position 0x6000c0060000000005006060004000700010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x6000c0060000000000006060004500700010000 .black)⟩]) (by decide) (.cons h3634 .nil)

theorem step3636  : Safe .white (position 0x6000c0060000000000006560004070000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3637 (h3611 : Safe .white (position 0x6000c0060000000000006560004000000010070 .white)) (h3613 : Safe .white (position 0x6000c0060000000000006560004007000010000 .white)) (h3636 : Safe .white (position 0x6000c0060000000000006560004070000010000 .white)) : Safe .white (position 0x6000c0060000000000006560004000000010700 .black) :=
  node_sound (es := [⟨⟨(2,0),(1,0),none⟩,some (position 0x6000c0060000000000006560004000000010070 .white)⟩, ⟨⟨(2,0),(1,1),none⟩,some (position 0x6000c0060000000000006560004007000010000 .white)⟩, ⟨⟨(2,0),(2,1),none⟩,some (position 0x6000c0060000000000006560004070000010000 .white)⟩]) (by decide) (.cons h3611 (.cons h3613 (.cons h3636 .nil)))

theorem step3638 (h3637 : Safe .white (position 0x6000c0060000000000006560004000000010700 .black)) : Safe .white (position 0x6000c0060000000000006060004500000010700 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x6000c0060000000000006560004000000010700 .black)⟩]) (by decide) (.cons h3637 .nil)

theorem step3639  : Safe .white (position 0x6000c0060050000000006060004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3640  : Safe .white (position 0x600000060050c00000006060004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3641 (h3616 : Safe .white (position 0x6000c0060050000000006060004000000010007 .white)) (h3617 : Safe .white (position 0x6000c0060050000000006060004000000010070 .white)) (h3639 : Safe .white (position 0x6000c0060050000000006060004007000010000 .white)) (h3621 : Safe .white (position 0x6000c0060050000000006070004000000010000 .white)) (h3622 : Safe .white (position 0x6000c0060050000000006760004000000010000 .white)) (h3640 : Safe .white (position 0x600000060050c00000006060004000700010000 .white)) : Safe .white (position 0x6000c0060050000000006060004000700010000 .black) :=
  node_sound (es := [⟨⟨(0,1),(0,0),none⟩,some (position 0x6000c0060050000000006060004000000010007 .white)⟩, ⟨⟨(0,1),(1,0),none⟩,some (position 0x6000c0060050000000006060004000000010070 .white)⟩, ⟨⟨(0,1),(1,1),none⟩,some (position 0x6000c0060050000000006060004007000010000 .white)⟩, ⟨⟨(0,1),(0,2),none⟩,some (position 0x6000c0060050000000006070004000000010000 .white)⟩, ⟨⟨(0,1),(1,2),none⟩,some (position 0x6000c0060050000000006760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060050c00000006060004000700010000 .white)⟩]) (by decide) (.cons h3616 (.cons h3617 (.cons h3639 (.cons h3621 (.cons h3622 (.cons h3640 .nil))))))

theorem step3642 (h3641 : Safe .white (position 0x6000c0060050000000006060004000700010000 .black)) : Safe .white (position 0x6000c0060000000000006060004500700010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x6000c0060050000000006060004000700010000 .black)⟩]) (by decide) (.cons h3641 .nil)

theorem step3643  : Safe .white (position 0x600000060050c00000006060004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3644 (h3617 : Safe .white (position 0x6000c0060050000000006060004000000010070 .white)) (h3618 : Safe .white (position 0x6000c0060050000000006060004000000010700 .white)) (h3639 : Safe .white (position 0x6000c0060050000000006060004007000010000 .white)) (h3622 : Safe .white (position 0x6000c0060050000000006760004000000010000 .white)) (h3643 : Safe .white (position 0x600000060050c00000006060004070000010000 .white)) : Safe .white (position 0x6000c0060050000000006060004070000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x6000c0060050000000006060004000000010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x6000c0060050000000006060004000000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x6000c0060050000000006060004007000010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x6000c0060050000000006760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060050c00000006060004070000010000 .white)⟩]) (by decide) (.cons h3617 (.cons h3618 (.cons h3639 (.cons h3622 (.cons h3643 .nil)))))

theorem step3645 (h3644 : Safe .white (position 0x6000c0060050000000006060004070000010000 .black)) : Safe .white (position 0x6000c0060000000000006060004570000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x6000c0060050000000006060004070000010000 .black)⟩]) (by decide) (.cons h3644 .nil)

theorem step3646  : Safe .white (position 0x6000c0060050000000000060004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3647  : Safe .white (position 0x6000c0060050000000000060004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3648  : Safe .white (position 0x6000c0060050000000000760004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3649  : Safe .white (position 0x6000c0060057000000000060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3650 (h3646 : Safe .white (position 0x6000c0060050000000000060004007000010000 .white)) (h3647 : Safe .white (position 0x6000c0060050000000000060004070000010000 .white)) (h3648 : Safe .white (position 0x6000c0060050000000000760004000000010000 .white)) (h3649 : Safe .white (position 0x6000c0060057000000000060004000000010000 .white)) : Safe .white (position 0x6000c0060050000000007060004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x6000c0060050000000000060004007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x6000c0060050000000000060004070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x6000c0060050000000000760004000000010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0x6000c0060057000000000060004000000010000 .white)⟩]) (by decide) (.cons h3646 (.cons h3647 (.cons h3648 (.cons h3649 .nil))))

theorem step3651 (h3650 : Safe .white (position 0x6000c0060050000000007060004000000010000 .black)) : Safe .white (position 0x6000c0060000000000007060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x6000c0060050000000007060004000000010000 .black)⟩]) (by decide) (.cons h3650 .nil)

theorem step3652  : Safe .white (position 0x600000060000c00000006060004507000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3653 (h3615 : Safe .white (position 0x6000c0060000000000006060004500000010007 .white)) (h3638 : Safe .white (position 0x6000c0060000000000006060004500000010700 .white)) (h3642 : Safe .white (position 0x6000c0060000000000006060004500700010000 .white)) (h3645 : Safe .white (position 0x6000c0060000000000006060004570000010000 .white)) (h3632 : Safe .white (position 0x6000c0060000000000006070004500000010000 .white)) (h3651 : Safe .white (position 0x6000c0060000000000007060004500000010000 .white)) (h3652 : Safe .white (position 0x600000060000c00000006060004507000010000 .white)) : Safe .white (position 0x6000c0060000000000006060004507000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x6000c0060000000000006060004500000010007 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x6000c0060000000000006060004500000010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x6000c0060000000000006060004500700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x6000c0060000000000006060004570000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x6000c0060000000000006070004500000010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0x6000c0060000000000007060004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060000c00000006060004507000010000 .white)⟩]) (by decide) (.cons h3615 (.cons h3638 (.cons h3642 (.cons h3645 (.cons h3632 (.cons h3651 (.cons h3652 .nil)))))))

theorem step3654 (h3653 : Safe .white (position 0x6000c0060000000000006060004507000010000 .black)) : Safe .white (position 0x6000c0060000000005006060004007000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x6000c0060000000000006060004507000010000 .black)⟩]) (by decide) (.cons h3653 .nil)

theorem step3655  : Safe .white (position 0x600000060000c00000006560004000000010070 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3656 (h3612 : Safe .white (position 0x6000c0060000000000006560004000700010000 .white)) (h3613 : Safe .white (position 0x6000c0060000000000006560004007000010000 .white)) (h3636 : Safe .white (position 0x6000c0060000000000006560004070000010000 .white)) (h3655 : Safe .white (position 0x600000060000c00000006560004000000010070 .white)) : Safe .white (position 0x6000c0060000000000006560004000000010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,1),none⟩,some (position 0x6000c0060000000000006560004000700010000 .white)⟩, ⟨⟨(1,0),(1,1),none⟩,some (position 0x6000c0060000000000006560004007000010000 .white)⟩, ⟨⟨(1,0),(2,1),none⟩,some (position 0x6000c0060000000000006560004070000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060000c00000006560004000000010070 .white)⟩]) (by decide) (.cons h3612 (.cons h3613 (.cons h3636 (.cons h3655 .nil))))

theorem step3657 (h3656 : Safe .white (position 0x6000c0060000000000006560004000000010070 .black)) : Safe .white (position 0x6000c0060005000000006060004000000010070 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x6000c0060000000000006560004000000010070 .black)⟩]) (by decide) (.cons h3656 .nil)

theorem step3658 (h3637 : Safe .white (position 0x6000c0060000000000006560004000000010700 .black)) : Safe .white (position 0x6000c0060005000000006060004000000010700 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x6000c0060000000000006560004000000010700 .black)⟩]) (by decide) (.cons h3637 .nil)

theorem step3659  : Safe .white (position 0x5000006000c0060000000000006060004000000010007 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3660  : Safe .white (position 0x5000006000c0060000000000006060004000000010070 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3661  : Safe .white (position 0x5000006000c0060000000000006060004000000010700 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3662  : Safe .white (position 0x5000006000c0060000000000006060004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3663  : Safe .white (position 0x5000006000c0060000000000006060004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3664  : Safe .white (position 0x5000006000c0060000000000006070004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3665  : Safe .white (position 0x5000006000c0060000000000006760004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3666  : Safe .white (position 0x5000006000c0060000000000007060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3667  : Safe .white (position 0x500000600000060000c00000006060004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3668 (h3659 : Safe .white (position 0x5000006000c0060000000000006060004000000010007 .white)) (h3660 : Safe .white (position 0x5000006000c0060000000000006060004000000010070 .white)) (h3661 : Safe .white (position 0x5000006000c0060000000000006060004000000010700 .white)) (h3662 : Safe .white (position 0x5000006000c0060000000000006060004000700010000 .white)) (h3663 : Safe .white (position 0x5000006000c0060000000000006060004070000010000 .white)) (h3664 : Safe .white (position 0x5000006000c0060000000000006070004000000010000 .white)) (h3665 : Safe .white (position 0x5000006000c0060000000000006760004000000010000 .white)) (h3666 : Safe .white (position 0x5000006000c0060000000000007060004000000010000 .white)) (h3667 : Safe .white (position 0x500000600000060000c00000006060004007000010000 .white)) : Safe .white (position 0x5000006000c0060000000000006060004007000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x5000006000c0060000000000006060004000000010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x5000006000c0060000000000006060004000000010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x5000006000c0060000000000006060004000000010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x5000006000c0060000000000006060004000700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x5000006000c0060000000000006060004070000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x5000006000c0060000000000006070004000000010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x5000006000c0060000000000006760004000000010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0x5000006000c0060000000000007060004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x500000600000060000c00000006060004007000010000 .white)⟩]) (by decide) (.cons h3659 (.cons h3660 (.cons h3661 (.cons h3662 (.cons h3663 (.cons h3664 (.cons h3665 (.cons h3666 (.cons h3667 .nil)))))))))

theorem step3669 (h3668 : Safe .white (position 0x5000006000c0060000000000006060004007000010000 .black)) : Safe .white (position 0x6000c0060005000000006060004007000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(4,5),none⟩,some (position 0x5000006000c0060000000000006060004007000010000 .black)⟩]) (by decide) (.cons h3668 .nil)

theorem step3670  : Safe .white (position 0x5000006000c0060000000000000060004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3671  : Safe .white (position 0x5000006000c0060000000000000060004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3672  : Safe .white (position 0x5000006000c0060000000000000760004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3673  : Safe .white (position 0x500000600000060000c00000007060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3674 (h3670 : Safe .white (position 0x5000006000c0060000000000000060004007000010000 .white)) (h3671 : Safe .white (position 0x5000006000c0060000000000000060004070000010000 .white)) (h3672 : Safe .white (position 0x5000006000c0060000000000000760004000000010000 .white)) (h3673 : Safe .white (position 0x500000600000060000c00000007060004000000010000 .white)) : Safe .white (position 0x5000006000c0060000000000007060004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x5000006000c0060000000000000060004007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x5000006000c0060000000000000060004070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x5000006000c0060000000000000760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x500000600000060000c00000007060004000000010000 .white)⟩]) (by decide) (.cons h3670 (.cons h3671 (.cons h3672 (.cons h3673 .nil))))

theorem step3675 (h3674 : Safe .white (position 0x5000006000c0060000000000007060004000000010000 .black)) : Safe .white (position 0x6000c0060005000000007060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(4,5),none⟩,some (position 0x5000006000c0060000000000007060004000000010000 .black)⟩]) (by decide) (.cons h3674 .nil)

theorem step3676  : Safe .white (position 0x60000006000c000000006060004070000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3677 (h3657 : Safe .white (position 0x6000c0060005000000006060004000000010070 .white)) (h3658 : Safe .white (position 0x6000c0060005000000006060004000000010700 .white)) (h3669 : Safe .white (position 0x6000c0060005000000006060004007000010000 .white)) (h3675 : Safe .white (position 0x6000c0060005000000007060004000000010000 .white)) (h3676 : Safe .white (position 0x60000006000c000000006060004070000010000 .white)) : Safe .white (position 0x6000c0060005000000006060004070000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x6000c0060005000000006060004000000010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x6000c0060005000000006060004000000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x6000c0060005000000006060004007000010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0x6000c0060005000000007060004000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x60000006000c000000006060004070000010000 .white)⟩]) (by decide) (.cons h3657 (.cons h3658 (.cons h3669 (.cons h3675 (.cons h3676 .nil)))))

theorem step3678 (h3677 : Safe .white (position 0x6000c0060005000000006060004070000010000 .black)) : Safe .white (position 0x6000c0060000000005006060004070000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,3),none⟩,some (position 0x6000c0060005000000006060004070000010000 .black)⟩]) (by decide) (.cons h3677 .nil)

theorem step3679  : Safe .white (position 0x6000c0060050000000006000004000000010007 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3680  : Safe .white (position 0x6000c0060050000000006000004000000010070 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3681  : Safe .white (position 0x600000060050c00000006000004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3682 (h3679 : Safe .white (position 0x6000c0060050000000006000004000000010007 .white)) (h3680 : Safe .white (position 0x6000c0060050000000006000004000000010070 .white)) (h3627 : Safe .white (position 0x6000c0060050000000006000004007000010000 .white)) (h3621 : Safe .white (position 0x6000c0060050000000006070004000000010000 .white)) (h3628 : Safe .white (position 0x6000c0060050000000006700004000000010000 .white)) (h3681 : Safe .white (position 0x600000060050c00000006000004000700010000 .white)) : Safe .white (position 0x6000c0060050000000006000004000700010000 .black) :=
  node_sound (es := [⟨⟨(0,1),(0,0),none⟩,some (position 0x6000c0060050000000006000004000000010007 .white)⟩, ⟨⟨(0,1),(1,0),none⟩,some (position 0x6000c0060050000000006000004000000010070 .white)⟩, ⟨⟨(0,1),(1,1),none⟩,some (position 0x6000c0060050000000006000004007000010000 .white)⟩, ⟨⟨(0,1),(0,2),none⟩,some (position 0x6000c0060050000000006070004000000010000 .white)⟩, ⟨⟨(0,1),(1,2),none⟩,some (position 0x6000c0060050000000006700004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060050c00000006000004000700010000 .white)⟩]) (by decide) (.cons h3679 (.cons h3680 (.cons h3627 (.cons h3621 (.cons h3628 (.cons h3681 .nil))))))

theorem step3683 (h3682 : Safe .white (position 0x6000c0060050000000006000004000700010000 .black)) : Safe .white (position 0x6000c0060000000000006000004500700010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x6000c0060050000000006000004000700010000 .black)⟩]) (by decide) (.cons h3682 .nil)

theorem step3684  : Safe .white (position 0x6000c0060050000000006000004000000010700 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3685  : Safe .white (position 0x6000c0060050000000006000004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3686  : Safe .white (position 0x600000060050c00000006000004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3687 (h3679 : Safe .white (position 0x6000c0060050000000006000004000000010007 .white)) (h3680 : Safe .white (position 0x6000c0060050000000006000004000000010070 .white)) (h3684 : Safe .white (position 0x6000c0060050000000006000004000000010700 .white)) (h3626 : Safe .white (position 0x6000c0060050000000006000004000700010000 .white)) (h3685 : Safe .white (position 0x6000c0060050000000006000004070000010000 .white)) (h3621 : Safe .white (position 0x6000c0060050000000006070004000000010000 .white)) (h3628 : Safe .white (position 0x6000c0060050000000006700004000000010000 .white)) (h3686 : Safe .white (position 0x600000060050c00000006000004007000010000 .white)) : Safe .white (position 0x6000c0060050000000006000004007000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x6000c0060050000000006000004000000010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x6000c0060050000000006000004000000010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x6000c0060050000000006000004000000010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x6000c0060050000000006000004000700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x6000c0060050000000006000004070000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x6000c0060050000000006070004000000010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x6000c0060050000000006700004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060050c00000006000004007000010000 .white)⟩]) (by decide) (.cons h3679 (.cons h3680 (.cons h3684 (.cons h3626 (.cons h3685 (.cons h3621 (.cons h3628 (.cons h3686 .nil))))))))

theorem step3688 (h3687 : Safe .white (position 0x6000c0060050000000006000004007000010000 .black)) : Safe .white (position 0x6000c0060000000000006000004507000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x6000c0060050000000006000004007000010000 .black)⟩]) (by decide) (.cons h3687 .nil)

theorem step3689  : Safe .white (position 0x6000c0760050000000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3690  : Safe .white (position 0x600000060050c07000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3691 (h3621 : Safe .white (position 0x6000c0060050000000006070004000000010000 .white)) (h3628 : Safe .white (position 0x6000c0060050000000006700004000000010000 .white)) (h3689 : Safe .white (position 0x6000c0760050000000006000004000000010000 .white)) (h3690 : Safe .white (position 0x600000060050c07000006000004000000010000 .white)) : Safe .white (position 0x6000c0060050007000006000004000000010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0x6000c0060050000000006070004000000010000 .white)⟩, ⟨⟨(0,3),(1,2),none⟩,some (position 0x6000c0060050000000006700004000000010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0x6000c0760050000000006000004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060050c07000006000004000000010000 .white)⟩]) (by decide) (.cons h3621 (.cons h3628 (.cons h3689 (.cons h3690 .nil))))

theorem step3692 (h3691 : Safe .white (position 0x6000c0060050007000006000004000000010000 .black)) : Safe .white (position 0x6000c0060000007000006000004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x6000c0060050007000006000004000000010000 .black)⟩]) (by decide) (.cons h3691 .nil)

theorem step3693  : Safe .white (position 0x600000060000c00000006070004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3694 (h3683 : Safe .white (position 0x6000c0060000000000006000004500700010000 .white)) (h3688 : Safe .white (position 0x6000c0060000000000006000004507000010000 .white)) (h3692 : Safe .white (position 0x6000c0060000007000006000004500000010000 .white)) (h3693 : Safe .white (position 0x600000060000c00000006070004500000010000 .white)) : Safe .white (position 0x6000c0060000000000006070004500000010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0x6000c0060000000000006000004500700010000 .white)⟩, ⟨⟨(0,2),(1,1),none⟩,some (position 0x6000c0060000000000006000004507000010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0x6000c0060000007000006000004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060000c00000006070004500000010000 .white)⟩]) (by decide) (.cons h3683 (.cons h3688 (.cons h3692 (.cons h3693 .nil))))

theorem step3695 (h3694 : Safe .white (position 0x6000c0060000000000006070004500000010000 .black)) : Safe .white (position 0x6000c0060000000005006070004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x6000c0060000000000006070004500000010000 .black)⟩]) (by decide) (.cons h3694 .nil)

theorem step3696  : Safe .white (position 0x6000c0060050000000000060004000000010007 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3697  : Safe .white (position 0x6000c0060050000000000060004000000010070 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3698  : Safe .white (position 0x6000c0060050000000000060004000000010700 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3699  : Safe .white (position 0x6000c0060050000000000060004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3700  : Safe .white (position 0x6000c0060050000000000070004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3701  : Safe .white (position 0x600000060050c00000000060004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3702 (h3696 : Safe .white (position 0x6000c0060050000000000060004000000010007 .white)) (h3697 : Safe .white (position 0x6000c0060050000000000060004000000010070 .white)) (h3698 : Safe .white (position 0x6000c0060050000000000060004000000010700 .white)) (h3699 : Safe .white (position 0x6000c0060050000000000060004000700010000 .white)) (h3647 : Safe .white (position 0x6000c0060050000000000060004070000010000 .white)) (h3700 : Safe .white (position 0x6000c0060050000000000070004000000010000 .white)) (h3648 : Safe .white (position 0x6000c0060050000000000760004000000010000 .white)) (h3701 : Safe .white (position 0x600000060050c00000000060004007000010000 .white)) : Safe .white (position 0x6000c0060050000000000060004007000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x6000c0060050000000000060004000000010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x6000c0060050000000000060004000000010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x6000c0060050000000000060004000000010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x6000c0060050000000000060004000700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x6000c0060050000000000060004070000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x6000c0060050000000000070004000000010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x6000c0060050000000000760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060050c00000000060004007000010000 .white)⟩]) (by decide) (.cons h3696 (.cons h3697 (.cons h3698 (.cons h3699 (.cons h3647 (.cons h3700 (.cons h3648 (.cons h3701 .nil))))))))

theorem step3703 (h3702 : Safe .white (position 0x6000c0060050000000000060004007000010000 .black)) : Safe .white (position 0x6000c0060000000000000060004507000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x6000c0060050000000000060004007000010000 .black)⟩]) (by decide) (.cons h3702 .nil)

theorem step3704  : Safe .white (position 0x600000060050c00000000060004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3705 (h3697 : Safe .white (position 0x6000c0060050000000000060004000000010070 .white)) (h3698 : Safe .white (position 0x6000c0060050000000000060004000000010700 .white)) (h3646 : Safe .white (position 0x6000c0060050000000000060004007000010000 .white)) (h3648 : Safe .white (position 0x6000c0060050000000000760004000000010000 .white)) (h3704 : Safe .white (position 0x600000060050c00000000060004070000010000 .white)) : Safe .white (position 0x6000c0060050000000000060004070000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x6000c0060050000000000060004000000010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x6000c0060050000000000060004000000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x6000c0060050000000000060004007000010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x6000c0060050000000000760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060050c00000000060004070000010000 .white)⟩]) (by decide) (.cons h3697 (.cons h3698 (.cons h3646 (.cons h3648 (.cons h3704 .nil)))))

theorem step3706 (h3705 : Safe .white (position 0x6000c0060050000000000060004070000010000 .black)) : Safe .white (position 0x6000c0060000000000000060004570000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x6000c0060050000000000060004070000010000 .black)⟩]) (by decide) (.cons h3705 .nil)

theorem step3707  : Safe .white (position 0x6000c0060000000000007560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3708  : Safe .white (position 0x6000c0060000000000700560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3709  : Safe .white (position 0x6000c0060070000000000560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3710  : Safe .white (position 0x6007c0060000000000000560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessEarlierStrategy
