import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step3711  : Safe .white (position 0x6070c0060000000000000560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3712 (h3707 : Safe .white (position 0x6000c0060000000000007560004000000010000 .white)) (h3708 : Safe .white (position 0x6000c0060000000000700560004000000010000 .white)) (h3709 : Safe .white (position 0x6000c0060070000000000560004000000010000 .white)) (h3710 : Safe .white (position 0x6007c0060000000000000560004000000010000 .white)) (h3711 : Safe .white (position 0x6070c0060000000000000560004000000010000 .white)) : Safe .white (position 0x6000c0060007000000000560004000000010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(2,2),none⟩,some (position 0x6000c0060000000000007560004000000010000 .white)⟩, ⟨⟨(3,3),(4,2),none⟩,some (position 0x6000c0060000000000700560004000000010000 .white)⟩, ⟨⟨(3,3),(4,3),none⟩,some (position 0x6000c0060070000000000560004000000010000 .white)⟩, ⟨⟨(3,3),(3,4),none⟩,some (position 0x6007c0060000000000000560004000000010000 .white)⟩, ⟨⟨(3,3),(4,4),none⟩,some (position 0x6070c0060000000000000560004000000010000 .white)⟩]) (by decide) (.cons h3707 (.cons h3708 (.cons h3709 (.cons h3710 (.cons h3711 .nil)))))

theorem step3713 (h3712 : Safe .white (position 0x6000c0060007000000000560004000000010000 .black)) : Safe .white (position 0x6000c0060007000000000060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x6000c0060007000000000560004000000010000 .black)⟩]) (by decide) (.cons h3712 .nil)

theorem step3714  : Safe .white (position 0x600000060000c00000007060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3715 (h3703 : Safe .white (position 0x6000c0060000000000000060004507000010000 .white)) (h3706 : Safe .white (position 0x6000c0060000000000000060004570000010000 .white)) (h3713 : Safe .white (position 0x6000c0060007000000000060004500000010000 .white)) (h3714 : Safe .white (position 0x600000060000c00000007060004500000010000 .white)) : Safe .white (position 0x6000c0060000000000007060004500000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x6000c0060000000000000060004507000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x6000c0060000000000000060004570000010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0x6000c0060007000000000060004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060000c00000007060004500000010000 .white)⟩]) (by decide) (.cons h3703 (.cons h3706 (.cons h3713 (.cons h3714 .nil))))

theorem step3716 (h3715 : Safe .white (position 0x6000c0060000000000007060004500000010000 .black)) : Safe .white (position 0x6000c0060000000005007060004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x6000c0060000000000007060004500000010000 .black)⟩]) (by decide) (.cons h3715 .nil)

theorem step3717  : Safe .white (position 0x6000c0060000007000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3718  : Safe .white (position 0x7006000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3719 (h3717 : Safe .white (position 0x6000c0060000007000006560004000000010000 .white)) (h3718 : Safe .white (position 0x7006000c0060000000000006560004000000010000 .white)) : Safe .white (position 0x6000c0760000000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(0,4),(0,3),none⟩,some (position 0x6000c0060000007000006560004000000010000 .white)⟩, ⟨⟨(0,4),(1,5),none⟩,some (position 0x7006000c0060000000000006560004000000010000 .white)⟩]) (by decide) (.cons h3717 (.cons h3718 .nil))

theorem step3720 (h3719 : Safe .white (position 0x6000c0760000000000006560004000000010000 .black)) : Safe .white (position 0x6000c0760000000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x6000c0760000000000006560004000000010000 .black)⟩]) (by decide) (.cons h3719 .nil)

theorem step3721  : Safe .white (position 0x600000060000c07000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3722 (h3632 : Safe .white (position 0x6000c0060000000000006070004500000010000 .white)) (h3720 : Safe .white (position 0x6000c0760000000000006060004500000010000 .white)) (h3721 : Safe .white (position 0x600000060000c07000006060004500000010000 .white)) : Safe .white (position 0x6000c0060000007000006060004500000010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0x6000c0060000000000006070004500000010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0x6000c0760000000000006060004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060000c07000006060004500000010000 .white)⟩]) (by decide) (.cons h3632 (.cons h3720 (.cons h3721 .nil)))

theorem step3723 (h3722 : Safe .white (position 0x6000c0060000007000006060004500000010000 .black)) : Safe .white (position 0x6000c0060000007005006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x6000c0060000007000006060004500000010000 .black)⟩]) (by decide) (.cons h3722 .nil)

theorem step3724  : Safe .white (position 0x600000060000c00005006760004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3725 (h3635 : Safe .white (position 0x6000c0060000000005006060004000700010000 .white)) (h3654 : Safe .white (position 0x6000c0060000000005006060004007000010000 .white)) (h3678 : Safe .white (position 0x6000c0060000000005006060004070000010000 .white)) (h3695 : Safe .white (position 0x6000c0060000000005006070004000000010000 .white)) (h3716 : Safe .white (position 0x6000c0060000000005007060004000000010000 .white)) (h3723 : Safe .white (position 0x6000c0060000007005006060004000000010000 .white)) (h3724 : Safe .white (position 0x600000060000c00005006760004000000010000 .white)) : Safe .white (position 0x6000c0060000000005006760004000000010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0x6000c0060000000005006060004000700010000 .white)⟩, ⟨⟨(1,2),(1,1),none⟩,some (position 0x6000c0060000000005006060004007000010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0x6000c0060000000005006060004070000010000 .white)⟩, ⟨⟨(1,2),(0,2),none⟩,some (position 0x6000c0060000000005006070004000000010000 .white)⟩, ⟨⟨(1,2),(2,2),none⟩,some (position 0x6000c0060000000005007060004000000010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0x6000c0060000007005006060004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060000c00005006760004000000010000 .white)⟩]) (by decide) (.cons h3635 (.cons h3654 (.cons h3678 (.cons h3695 (.cons h3716 (.cons h3723 (.cons h3724 .nil)))))))

theorem step3726 (h3725 : Safe .white (position 0x6000c0060000000005006760004000000010000 .black)) : Safe .white (position 0x6000c0060000000000006760004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(5,2),none⟩,some (position 0x6000c0060000000005006760004000000010000 .black)⟩]) (by decide) (.cons h3725 .nil)

theorem step3727  : Safe .white (position 0x6000c0060000000000000560004000000010070 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3728  : Safe .white (position 0x6000c0060000000000000560004000700010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3729  : Safe .white (position 0x6000c0060000000000000560004007000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3730 (h3727 : Safe .white (position 0x6000c0060000000000000560004000000010070 .white)) (h3728 : Safe .white (position 0x6000c0060000000000000560004000700010000 .white)) (h3729 : Safe .white (position 0x6000c0060000000000000560004007000010000 .white)) : Safe .white (position 0x6000c0060000000000000560004000000010007 .black) :=
  node_sound (es := [⟨⟨(0,0),(1,0),none⟩,some (position 0x6000c0060000000000000560004000000010070 .white)⟩, ⟨⟨(0,0),(0,1),none⟩,some (position 0x6000c0060000000000000560004000700010000 .white)⟩, ⟨⟨(0,0),(1,1),none⟩,some (position 0x6000c0060000000000000560004007000010000 .white)⟩]) (by decide) (.cons h3727 (.cons h3728 (.cons h3729 .nil)))

theorem step3731 (h3730 : Safe .white (position 0x6000c0060000000000000560004000000010007 .black)) : Safe .white (position 0x6000c0060000000000000060004500000010007 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x6000c0060000000000000560004000000010007 .black)⟩]) (by decide) (.cons h3730 .nil)

theorem step3732  : Safe .white (position 0x6000c0060000000000000560004070000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3733 (h3727 : Safe .white (position 0x6000c0060000000000000560004000000010070 .white)) (h3729 : Safe .white (position 0x6000c0060000000000000560004007000010000 .white)) (h3732 : Safe .white (position 0x6000c0060000000000000560004070000010000 .white)) : Safe .white (position 0x6000c0060000000000000560004000000010700 .black) :=
  node_sound (es := [⟨⟨(2,0),(1,0),none⟩,some (position 0x6000c0060000000000000560004000000010070 .white)⟩, ⟨⟨(2,0),(1,1),none⟩,some (position 0x6000c0060000000000000560004007000010000 .white)⟩, ⟨⟨(2,0),(2,1),none⟩,some (position 0x6000c0060000000000000560004070000010000 .white)⟩]) (by decide) (.cons h3727 (.cons h3729 (.cons h3732 .nil)))

theorem step3734 (h3733 : Safe .white (position 0x6000c0060000000000000560004000000010700 .black)) : Safe .white (position 0x6000c0060000000000000060004500000010700 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x6000c0060000000000000560004000000010700 .black)⟩]) (by decide) (.cons h3733 .nil)

theorem step3735  : Safe .white (position 0x600000060050c00000000060004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3736 (h3696 : Safe .white (position 0x6000c0060050000000000060004000000010007 .white)) (h3697 : Safe .white (position 0x6000c0060050000000000060004000000010070 .white)) (h3646 : Safe .white (position 0x6000c0060050000000000060004007000010000 .white)) (h3700 : Safe .white (position 0x6000c0060050000000000070004000000010000 .white)) (h3648 : Safe .white (position 0x6000c0060050000000000760004000000010000 .white)) (h3735 : Safe .white (position 0x600000060050c00000000060004000700010000 .white)) : Safe .white (position 0x6000c0060050000000000060004000700010000 .black) :=
  node_sound (es := [⟨⟨(0,1),(0,0),none⟩,some (position 0x6000c0060050000000000060004000000010007 .white)⟩, ⟨⟨(0,1),(1,0),none⟩,some (position 0x6000c0060050000000000060004000000010070 .white)⟩, ⟨⟨(0,1),(1,1),none⟩,some (position 0x6000c0060050000000000060004007000010000 .white)⟩, ⟨⟨(0,1),(0,2),none⟩,some (position 0x6000c0060050000000000070004000000010000 .white)⟩, ⟨⟨(0,1),(1,2),none⟩,some (position 0x6000c0060050000000000760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060050c00000000060004000700010000 .white)⟩]) (by decide) (.cons h3696 (.cons h3697 (.cons h3646 (.cons h3700 (.cons h3648 (.cons h3735 .nil))))))

theorem step3737 (h3736 : Safe .white (position 0x6000c0060050000000000060004000700010000 .black)) : Safe .white (position 0x6000c0060000000000000060004500700010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x6000c0060050000000000060004000700010000 .black)⟩]) (by decide) (.cons h3736 .nil)

theorem step3738  : Safe .white (position 0x6000c0060050000000000000004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3739  : Safe .white (position 0x6000c0060050000000000000004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3740  : Safe .white (position 0x6000c0060050000000000700004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3741  : Safe .white (position 0x6000c0060050007000000000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3742  : Safe .white (position 0x6000c0060050070000000000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3743  : Safe .white (position 0x600000060050c00000000070004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3744 (h3738 : Safe .white (position 0x6000c0060050000000000000004000700010000 .white)) (h3739 : Safe .white (position 0x6000c0060050000000000000004007000010000 .white)) (h3740 : Safe .white (position 0x6000c0060050000000000700004000000010000 .white)) (h3741 : Safe .white (position 0x6000c0060050007000000000004000000010000 .white)) (h3742 : Safe .white (position 0x6000c0060050070000000000004000000010000 .white)) (h3743 : Safe .white (position 0x600000060050c00000000070004000000010000 .white)) : Safe .white (position 0x6000c0060050000000000070004000000010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0x6000c0060050000000000000004000700010000 .white)⟩, ⟨⟨(0,2),(1,1),none⟩,some (position 0x6000c0060050000000000000004007000010000 .white)⟩, ⟨⟨(0,2),(1,2),none⟩,some (position 0x6000c0060050000000000700004000000010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0x6000c0060050007000000000004000000010000 .white)⟩, ⟨⟨(0,2),(1,3),none⟩,some (position 0x6000c0060050070000000000004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060050c00000000070004000000010000 .white)⟩]) (by decide) (.cons h3738 (.cons h3739 (.cons h3740 (.cons h3741 (.cons h3742 (.cons h3743 .nil))))))

theorem step3745 (h3744 : Safe .white (position 0x6000c0060050000000000070004000000010000 .black)) : Safe .white (position 0x6000c0060000000000000070004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x6000c0060050000000000070004000000010000 .black)⟩]) (by decide) (.cons h3744 .nil)

theorem step3746  : Safe .white (position 0x600000060000c00000000060004507000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3747 (h3731 : Safe .white (position 0x6000c0060000000000000060004500000010007 .white)) (h3734 : Safe .white (position 0x6000c0060000000000000060004500000010700 .white)) (h3737 : Safe .white (position 0x6000c0060000000000000060004500700010000 .white)) (h3706 : Safe .white (position 0x6000c0060000000000000060004570000010000 .white)) (h3745 : Safe .white (position 0x6000c0060000000000000070004500000010000 .white)) (h3651 : Safe .white (position 0x6000c0060000000000007060004500000010000 .white)) (h3746 : Safe .white (position 0x600000060000c00000000060004507000010000 .white)) : Safe .white (position 0x6000c0060000000000000060004507000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x6000c0060000000000000060004500000010007 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x6000c0060000000000000060004500000010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x6000c0060000000000000060004500700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x6000c0060000000000000060004570000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x6000c0060000000000000070004500000010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0x6000c0060000000000007060004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060000c00000000060004507000010000 .white)⟩]) (by decide) (.cons h3731 (.cons h3734 (.cons h3737 (.cons h3706 (.cons h3745 (.cons h3651 (.cons h3746 .nil)))))))

theorem step3748 (h3747 : Safe .white (position 0x6000c0060000000000000060004507000010000 .black)) : Safe .white (position 0x6000c0060000000005000060004007000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x6000c0060000000000000060004507000010000 .black)⟩]) (by decide) (.cons h3747 .nil)

theorem step3749  : Safe .white (position 0x600000060000c00000000060004570000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3750 (h3734 : Safe .white (position 0x6000c0060000000000000060004500000010700 .white)) (h3703 : Safe .white (position 0x6000c0060000000000000060004507000010000 .white)) (h3651 : Safe .white (position 0x6000c0060000000000007060004500000010000 .white)) (h3749 : Safe .white (position 0x600000060000c00000000060004570000010000 .white)) : Safe .white (position 0x6000c0060000000000000060004570000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(2,0),none⟩,some (position 0x6000c0060000000000000060004500000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x6000c0060000000000000060004507000010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0x6000c0060000000000007060004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060000c00000000060004570000010000 .white)⟩]) (by decide) (.cons h3734 (.cons h3703 (.cons h3651 (.cons h3749 .nil))))

theorem step3751 (h3750 : Safe .white (position 0x6000c0060000000000000060004570000010000 .black)) : Safe .white (position 0x6000c0060000000005000060004070000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x6000c0060000000000000060004570000010000 .black)⟩]) (by decide) (.cons h3750 .nil)

theorem step3752  : Safe .white (position 0x6000c0760050000000000060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3753  : Safe .white (position 0x600000060050c07000000060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3754 (h3700 : Safe .white (position 0x6000c0060050000000000070004000000010000 .white)) (h3648 : Safe .white (position 0x6000c0060050000000000760004000000010000 .white)) (h3752 : Safe .white (position 0x6000c0760050000000000060004000000010000 .white)) (h3753 : Safe .white (position 0x600000060050c07000000060004000000010000 .white)) : Safe .white (position 0x6000c0060050007000000060004000000010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0x6000c0060050000000000070004000000010000 .white)⟩, ⟨⟨(0,3),(1,2),none⟩,some (position 0x6000c0060050000000000760004000000010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0x6000c0760050000000000060004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060050c07000000060004000000010000 .white)⟩]) (by decide) (.cons h3700 (.cons h3648 (.cons h3752 (.cons h3753 .nil))))

theorem step3755 (h3754 : Safe .white (position 0x6000c0060050007000000060004000000010000 .black)) : Safe .white (position 0x6000c0060000007000000060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x6000c0060050007000000060004000000010000 .black)⟩]) (by decide) (.cons h3754 .nil)

theorem step3756 (h3737 : Safe .white (position 0x6000c0060000000000000060004500700010000 .white)) (h3703 : Safe .white (position 0x6000c0060000000000000060004507000010000 .white)) (h3706 : Safe .white (position 0x6000c0060000000000000060004570000010000 .white)) (h3745 : Safe .white (position 0x6000c0060000000000000070004500000010000 .white)) (h3651 : Safe .white (position 0x6000c0060000000000007060004500000010000 .white)) (h3755 : Safe .white (position 0x6000c0060000007000000060004500000010000 .white)) : Safe .white (position 0x6000c0060000000000000760004500000010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0x6000c0060000000000000060004500700010000 .white)⟩, ⟨⟨(1,2),(1,1),none⟩,some (position 0x6000c0060000000000000060004507000010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0x6000c0060000000000000060004570000010000 .white)⟩, ⟨⟨(1,2),(0,2),none⟩,some (position 0x6000c0060000000000000070004500000010000 .white)⟩, ⟨⟨(1,2),(2,2),none⟩,some (position 0x6000c0060000000000007060004500000010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0x6000c0060000007000000060004500000010000 .white)⟩]) (by decide) (.cons h3737 (.cons h3703 (.cons h3706 (.cons h3745 (.cons h3651 (.cons h3755 .nil))))))

theorem step3757 (h3756 : Safe .white (position 0x6000c0060000000000000760004500000010000 .black)) : Safe .white (position 0x6000c0060000000005000760004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x6000c0060000000000000760004500000010000 .black)⟩]) (by decide) (.cons h3756 .nil)

theorem step3758  : Safe .white (position 0x600000060000c00005007060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3759 (h3748 : Safe .white (position 0x6000c0060000000005000060004007000010000 .white)) (h3751 : Safe .white (position 0x6000c0060000000005000060004070000010000 .white)) (h3757 : Safe .white (position 0x6000c0060000000005000760004000000010000 .white)) (h3758 : Safe .white (position 0x600000060000c00005007060004000000010000 .white)) : Safe .white (position 0x6000c0060000000005007060004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x6000c0060000000005000060004007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x6000c0060000000005000060004070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x6000c0060000000005000760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060000c00005007060004000000010000 .white)⟩]) (by decide) (.cons h3748 (.cons h3751 (.cons h3757 (.cons h3758 .nil))))

theorem step3760 (h3759 : Safe .white (position 0x6000c0060000000005007060004000000010000 .black)) : Safe .white (position 0x6000c0060000000000007060004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(5,2),none⟩,some (position 0x6000c0060000000005007060004000000010000 .black)⟩]) (by decide) (.cons h3759 .nil)

theorem step3761  : Safe .white (position 0x6000c0060070000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3762  : Safe .white (position 0x6000c0060700000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3763  : Safe .white (position 0x600000060000c00000706560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3764 (h3761 : Safe .white (position 0x6000c0060070000000006560004000000010000 .white)) (h3762 : Safe .white (position 0x6000c0060700000000006560004000000010000 .white)) (h3763 : Safe .white (position 0x600000060000c00000706560004000000010000 .white)) : Safe .white (position 0x6000c0060000000000706560004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0x6000c0060070000000006560004000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x6000c0060700000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060000c00000706560004000000010000 .white)⟩]) (by decide) (.cons h3761 (.cons h3762 (.cons h3763 .nil)))

theorem step3765 (h3764 : Safe .white (position 0x6000c0060000000000706560004000000010000 .black)) : Safe .white (position 0x6000c0060000000000706060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x6000c0060000000000706560004000000010000 .black)⟩]) (by decide) (.cons h3764 .nil)

theorem step3766  : Safe .white (position 0x6000c0060000000000706560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3767  : Safe .white (position 0x6000c0060000000070006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3768  : Safe .white (position 0x6070c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3769  : Safe .white (position 0x6700c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3770  : Safe .white (position 0x600000060700c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3771 (h3766 : Safe .white (position 0x6000c0060000000000706560004000000010000 .white)) (h3767 : Safe .white (position 0x6000c0060000000070006560004000000010000 .white)) (h3761 : Safe .white (position 0x6000c0060070000000006560004000000010000 .white)) (h3768 : Safe .white (position 0x6070c0060000000000006560004000000010000 .white)) (h3769 : Safe .white (position 0x6700c0060000000000006560004000000010000 .white)) (h3770 : Safe .white (position 0x600000060700c00000006560004000000010000 .white)) : Safe .white (position 0x6000c0060700000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x6000c0060000000000706560004000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x6000c0060000000070006560004000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x6000c0060070000000006560004000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x6070c0060000000000006560004000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x6700c0060000000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000060700c00000006560004000000010000 .white)⟩]) (by decide) (.cons h3766 (.cons h3767 (.cons h3761 (.cons h3768 (.cons h3769 (.cons h3770 .nil))))))

theorem step3772 (h3771 : Safe .white (position 0x6000c0060700000000006560004000000010000 .black)) : Safe .white (position 0x6000c0060700000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x6000c0060700000000006560004000000010000 .black)⟩]) (by decide) (.cons h3771 .nil)

theorem step3773  : Safe .white (position 0x70006000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3774  : Safe .white (position 0x700006000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3775  : Safe .white (position 0x7000006000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3776  : Safe .white (position 0x600700060000c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3777 (h3761 : Safe .white (position 0x6000c0060070000000006560004000000010000 .white)) (h3768 : Safe .white (position 0x6070c0060000000000006560004000000010000 .white)) (h3773 : Safe .white (position 0x70006000c0060000000000006560004000000010000 .white)) (h3774 : Safe .white (position 0x700006000c0060000000000006560004000000010000 .white)) (h3775 : Safe .white (position 0x7000006000c0060000000000006560004000000010000 .white)) (h3776 : Safe .white (position 0x600700060000c00000006560004000000010000 .white)) : Safe .white (position 0x6007c0060000000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0x6000c0060070000000006560004000000010000 .white)⟩, ⟨⟨(3,4),(4,4),none⟩,some (position 0x6070c0060000000000006560004000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x70006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x7000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600700060000c00000006560004000000010000 .white)⟩]) (by decide) (.cons h3761 (.cons h3768 (.cons h3773 (.cons h3774 (.cons h3775 (.cons h3776 .nil))))))

theorem step3778 (h3777 : Safe .white (position 0x6007c0060000000000006560004000000010000 .black)) : Safe .white (position 0x6007c0060000000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x6007c0060000000000006560004000000010000 .black)⟩]) (by decide) (.cons h3777 .nil)

theorem step3779  : Safe .white (position 0x6007c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3780  : Safe .white (position 0x607000060000c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3781 (h3761 : Safe .white (position 0x6000c0060070000000006560004000000010000 .white)) (h3762 : Safe .white (position 0x6000c0060700000000006560004000000010000 .white)) (h3779 : Safe .white (position 0x6007c0060000000000006560004000000010000 .white)) (h3769 : Safe .white (position 0x6700c0060000000000006560004000000010000 .white)) (h3774 : Safe .white (position 0x700006000c0060000000000006560004000000010000 .white)) (h3775 : Safe .white (position 0x7000006000c0060000000000006560004000000010000 .white)) (h3780 : Safe .white (position 0x607000060000c00000006560004000000010000 .white)) : Safe .white (position 0x6070c0060000000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x6000c0060070000000006560004000000010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x6000c0060700000000006560004000000010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0x6007c0060000000000006560004000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x6700c0060000000000006560004000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x700006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x7000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x607000060000c00000006560004000000010000 .white)⟩]) (by decide) (.cons h3761 (.cons h3762 (.cons h3779 (.cons h3769 (.cons h3774 (.cons h3775 (.cons h3780 .nil)))))))

theorem step3782 (h3781 : Safe .white (position 0x6070c0060000000000006560004000000010000 .black)) : Safe .white (position 0x6070c0060000000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x6070c0060000000000006560004000000010000 .black)⟩]) (by decide) (.cons h3781 .nil)

theorem step3783  : Safe .white (position 0x700000006000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3784  : Safe .white (position 0x670000060000c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3785 (h3761 : Safe .white (position 0x6000c0060070000000006560004000000010000 .white)) (h3762 : Safe .white (position 0x6000c0060700000000006560004000000010000 .white)) (h3768 : Safe .white (position 0x6070c0060000000000006560004000000010000 .white)) (h3775 : Safe .white (position 0x7000006000c0060000000000006560004000000010000 .white)) (h3783 : Safe .white (position 0x700000006000c0060000000000006560004000000010000 .white)) (h3784 : Safe .white (position 0x670000060000c00000006560004000000010000 .white)) : Safe .white (position 0x6700c0060000000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x6000c0060070000000006560004000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x6000c0060700000000006560004000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x6070c0060000000000006560004000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x700000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x670000060000c00000006560004000000010000 .white)⟩]) (by decide) (.cons h3761 (.cons h3762 (.cons h3768 (.cons h3775 (.cons h3783 (.cons h3784 .nil))))))

theorem step3786 (h3785 : Safe .white (position 0x6700c0060000000000006560004000000010000 .black)) : Safe .white (position 0x6700c0060000000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x6700c0060000000000006560004000000010000 .black)⟩]) (by decide) (.cons h3785 .nil)

theorem step3787 (h3765 : Safe .white (position 0x6000c0060000000000706060004500000010000 .white)) (h3772 : Safe .white (position 0x6000c0060700000000006060004500000010000 .white)) (h3778 : Safe .white (position 0x6007c0060000000000006060004500000010000 .white)) (h3782 : Safe .white (position 0x6070c0060000000000006060004500000010000 .white)) (h3786 : Safe .white (position 0x6700c0060000000000006060004500000010000 .white)) : Safe .white (position 0x6000c0060070000000006060004500000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x6000c0060000000000706060004500000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x6000c0060700000000006060004500000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x6007c0060000000000006060004500000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x6070c0060000000000006060004500000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x6700c0060000000000006060004500000010000 .white)⟩]) (by decide) (.cons h3765 (.cons h3772 (.cons h3778 (.cons h3782 (.cons h3786 .nil)))))

theorem step3788 (h3787 : Safe .white (position 0x6000c0060070000000006060004500000010000 .black)) : Safe .white (position 0x6000c0060070000005006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x6000c0060070000000006060004500000010000 .black)⟩]) (by decide) (.cons h3787 .nil)

theorem step3789 (h3777 : Safe .white (position 0x6007c0060000000000006560004000000010000 .black)) : Safe .white (position 0x6007c0060005000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x6007c0060000000000006560004000000010000 .black)⟩]) (by decide) (.cons h3777 .nil)

theorem step3790  : Safe .white (position 0x70000000006000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3791  : Safe .white (position 0x700000000006000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3792  : Safe .white (position 0x7000000000006000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3793  : Safe .white (position 0x700600000060000c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3794 (h3773 : Safe .white (position 0x70006000c0060000000000006560004000000010000 .white)) (h3790 : Safe .white (position 0x70000000006000c0060000000000006560004000000010000 .white)) (h3791 : Safe .white (position 0x700000000006000c0060000000000006560004000000010000 .white)) (h3792 : Safe .white (position 0x7000000000006000c0060000000000006560004000000010000 .white)) (h3793 : Safe .white (position 0x700600000060000c00000006560004000000010000 .white)) : Safe .white (position 0x7006000c0060000000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(2,5),none⟩,some (position 0x70006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x70000000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(1,5),(1,6),none⟩,some (position 0x700000000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x7000000000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700600000060000c00000006560004000000010000 .white)⟩]) (by decide) (.cons h3773 (.cons h3790 (.cons h3791 (.cons h3792 (.cons h3793 .nil)))))

theorem step3795 (h3794 : Safe .white (position 0x7006000c0060000000000006560004000000010000 .black)) : Safe .white (position 0x7006000c0060005000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x7006000c0060000000000006560004000000010000 .black)⟩]) (by decide) (.cons h3794 .nil)

theorem step3796  : Safe .white (position 0x70000000000006000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3797  : Safe .white (position 0x700000000000006000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3798  : Safe .white (position 0x70000600000060000c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3799 (h3779 : Safe .white (position 0x6007c0060000000000006560004000000010000 .white)) (h3768 : Safe .white (position 0x6070c0060000000000006560004000000010000 .white)) (h3773 : Safe .white (position 0x70006000c0060000000000006560004000000010000 .white)) (h3775 : Safe .white (position 0x7000006000c0060000000000006560004000000010000 .white)) (h3792 : Safe .white (position 0x7000000000006000c0060000000000006560004000000010000 .white)) (h3796 : Safe .white (position 0x70000000000006000c0060000000000006560004000000010000 .white)) (h3797 : Safe .white (position 0x700000000000006000c0060000000000006560004000000010000 .white)) (h3798 : Safe .white (position 0x70000600000060000c00000006560004000000010000 .white)) : Safe .white (position 0x700006000c0060000000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0x6007c0060000000000006560004000000010000 .white)⟩, ⟨⟨(3,5),(4,4),none⟩,some (position 0x6070c0060000000000006560004000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x70006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x7000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000000000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700000000000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000600000060000c00000006560004000000010000 .white)⟩]) (by decide) (.cons h3779 (.cons h3768 (.cons h3773 (.cons h3775 (.cons h3792 (.cons h3796 (.cons h3797 (.cons h3798 .nil))))))))

theorem step3800 (h3799 : Safe .white (position 0x700006000c0060000000000006560004000000010000 .black)) : Safe .white (position 0x700006000c0060005000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x700006000c0060000000000006560004000000010000 .black)⟩]) (by decide) (.cons h3799 .nil)

theorem step3801  : Safe .white (position 0x7000000000000000006000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3802  : Safe .white (position 0x70000000000000000006000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3803  : Safe .white (position 0x700000000000000000006000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3804  : Safe .white (position 0x70000000000600000060000c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3805 (h3718 : Safe .white (position 0x7006000c0060000000000006560004000000010000 .white)) (h3773 : Safe .white (position 0x70006000c0060000000000006560004000000010000 .white)) (h3790 : Safe .white (position 0x70000000006000c0060000000000006560004000000010000 .white)) (h3792 : Safe .white (position 0x7000000000006000c0060000000000006560004000000010000 .white)) (h3801 : Safe .white (position 0x7000000000000000006000c0060000000000006560004000000010000 .white)) (h3802 : Safe .white (position 0x70000000000000000006000c0060000000000006560004000000010000 .white)) (h3803 : Safe .white (position 0x700000000000000000006000c0060000000000006560004000000010000 .white)) (h3804 : Safe .white (position 0x70000000000600000060000c00000006560004000000010000 .white)) : Safe .white (position 0x700000000006000c0060000000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(1,6),(1,5),none⟩,some (position 0x7006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(1,6),(2,5),none⟩,some (position 0x70006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(1,6),(0,6),none⟩,some (position 0x70000000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(1,6),(2,6),none⟩,some (position 0x7000000000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(1,6),(0,7),none⟩,some (position 0x7000000000000000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(1,6),(1,7),none⟩,some (position 0x70000000000000000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(1,6),(2,7),none⟩,some (position 0x700000000000000000006000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000000000600000060000c00000006560004000000010000 .white)⟩]) (by decide) (.cons h3718 (.cons h3773 (.cons h3790 (.cons h3792 (.cons h3801 (.cons h3802 (.cons h3803 (.cons h3804 .nil))))))))

theorem step3806 (h3805 : Safe .white (position 0x700000000006000c0060000000000006560004000000010000 .black)) : Safe .white (position 0x700000000006000c0060005000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x700000000006000c0060000000000006560004000000010000 .black)⟩]) (by decide) (.cons h3805 .nil)

theorem step3807  : Safe .white (position 0x5007006000c0060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3808  : Safe .white (position 0x5070006000c0060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3809  : Safe .white (position 0x5700006000c0060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3810  : Safe .white (position 0x700005000006000c0060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessEarlierStrategy
