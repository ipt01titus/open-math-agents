import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step2752  : Safe .white (position 0x4000000c60600046000006000000000005010070 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2753  : Safe .white (position 0x4000000c60600046000006000000000705010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2754  : Safe .white (position 0x4000000c60600046000006000000007005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2755  : Safe .white (position 0x40000000606000c6000006000000000005010007 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2756 (h2752 : Safe .white (position 0x4000000c60600046000006000000000005010070 .white)) (h2753 : Safe .white (position 0x4000000c60600046000006000000000705010000 .white)) (h2754 : Safe .white (position 0x4000000c60600046000006000000007005010000 .white)) (h2755 : Safe .white (position 0x40000000606000c6000006000000000005010007 .white)) : Safe .white (position 0x4000000c60600046000006000000000005010007 .black) :=
  node_sound (es := [⟨⟨(0,0),(1,0),none⟩,some (position 0x4000000c60600046000006000000000005010070 .white)⟩, ⟨⟨(0,0),(0,1),none⟩,some (position 0x4000000c60600046000006000000000705010000 .white)⟩, ⟨⟨(0,0),(1,1),none⟩,some (position 0x4000000c60600046000006000000007005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000606000c6000006000000000005010007 .white)⟩]) (by decide) (.cons h2752 (.cons h2753 (.cons h2754 (.cons h2755 .nil))))

theorem step2757 (h2756 : Safe .white (position 0x4000000c60600046000006000000000005010007 .black)) : Safe .white (position 0x4000040c60600006000006000000000005010007 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,3),none⟩,some (position 0x4000000c60600046000006000000000005010007 .black)⟩]) (by decide) (.cons h2756 .nil)

theorem step2758  : Safe .white (position 0x4000000c60600046000006000000000005010007 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2759  : Safe .white (position 0x4000000c60600046000006000000000005010700 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2760  : Safe .white (position 0x4000000c60600046000006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2761  : Safe .white (position 0x40000000606000c6000006000000000005010070 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2762 (h2758 : Safe .white (position 0x4000000c60600046000006000000000005010007 .white)) (h2759 : Safe .white (position 0x4000000c60600046000006000000000005010700 .white)) (h2753 : Safe .white (position 0x4000000c60600046000006000000000705010000 .white)) (h2754 : Safe .white (position 0x4000000c60600046000006000000007005010000 .white)) (h2760 : Safe .white (position 0x4000000c60600046000006000000070005010000 .white)) (h2761 : Safe .white (position 0x40000000606000c6000006000000000005010070 .white)) : Safe .white (position 0x4000000c60600046000006000000000005010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,0),none⟩,some (position 0x4000000c60600046000006000000000005010007 .white)⟩, ⟨⟨(1,0),(2,0),none⟩,some (position 0x4000000c60600046000006000000000005010700 .white)⟩, ⟨⟨(1,0),(0,1),none⟩,some (position 0x4000000c60600046000006000000000705010000 .white)⟩, ⟨⟨(1,0),(1,1),none⟩,some (position 0x4000000c60600046000006000000007005010000 .white)⟩, ⟨⟨(1,0),(2,1),none⟩,some (position 0x4000000c60600046000006000000070005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000606000c6000006000000000005010070 .white)⟩]) (by decide) (.cons h2758 (.cons h2759 (.cons h2753 (.cons h2754 (.cons h2760 (.cons h2761 .nil))))))

theorem step2763 (h2762 : Safe .white (position 0x4000000c60600046000006000000000005010070 .black)) : Safe .white (position 0x4000040c60600006000006000000000005010070 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,3),none⟩,some (position 0x4000000c60600046000006000000000005010070 .black)⟩]) (by decide) (.cons h2762 .nil)

theorem step2764  : Safe .white (position 0x4000000c60600046000006700000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2765  : Safe .white (position 0x40000000606000c6000006000000007005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2766 (h2758 : Safe .white (position 0x4000000c60600046000006000000000005010007 .white)) (h2752 : Safe .white (position 0x4000000c60600046000006000000000005010070 .white)) (h2759 : Safe .white (position 0x4000000c60600046000006000000000005010700 .white)) (h2753 : Safe .white (position 0x4000000c60600046000006000000000705010000 .white)) (h2760 : Safe .white (position 0x4000000c60600046000006000000070005010000 .white)) (h2764 : Safe .white (position 0x4000000c60600046000006700000000005010000 .white)) (h2765 : Safe .white (position 0x40000000606000c6000006000000007005010000 .white)) : Safe .white (position 0x4000000c60600046000006000000007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x4000000c60600046000006000000000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x4000000c60600046000006000000000005010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x4000000c60600046000006000000000005010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x4000000c60600046000006000000000705010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x4000000c60600046000006000000070005010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x4000000c60600046000006700000000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000606000c6000006000000007005010000 .white)⟩]) (by decide) (.cons h2758 (.cons h2752 (.cons h2759 (.cons h2753 (.cons h2760 (.cons h2764 (.cons h2765 .nil)))))))

theorem step2767 (h2766 : Safe .white (position 0x4000000c60600046000006000000007005010000 .black)) : Safe .white (position 0x4000040c60600006000006000000007005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,3),none⟩,some (position 0x4000000c60600046000006000000007005010000 .black)⟩]) (by decide) (.cons h2766 .nil)

theorem step2768  : Safe .white (position 0x4000000c60600047000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2769 (h2753 : Safe .white (position 0x4000000c60600046000006000000000705010000 .white)) (h2754 : Safe .white (position 0x4000000c60600046000006000000007005010000 .white)) (h2760 : Safe .white (position 0x4000000c60600046000006000000070005010000 .white)) (h2768 : Safe .white (position 0x4000000c60600047000006000000000005010000 .white)) (h1000 : Safe .white (position 0x4000000c60600746000006000000000005010000 .white)) (h2240 : Safe .white (position 0x40000000606000c6000006700000000005010000 .white)) : Safe .white (position 0x4000000c60600046000006700000000005010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0x4000000c60600046000006000000000705010000 .white)⟩, ⟨⟨(1,2),(1,1),none⟩,some (position 0x4000000c60600046000006000000007005010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0x4000000c60600046000006000000070005010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0x4000000c60600047000006000000000005010000 .white)⟩, ⟨⟨(1,2),(2,3),none⟩,some (position 0x4000000c60600746000006000000000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000606000c6000006700000000005010000 .white)⟩]) (by decide) (.cons h2753 (.cons h2754 (.cons h2760 (.cons h2768 (.cons h1000 (.cons h2240 .nil))))))

theorem step2770 (h2769 : Safe .white (position 0x4000000c60600046000006700000000005010000 .black)) : Safe .white (position 0x4000040c60600006000006700000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,3),none⟩,some (position 0x4000000c60600046000006700000000005010000 .black)⟩]) (by decide) (.cons h2769 .nil)

theorem step2771 (h2757 : Safe .white (position 0x4000040c60600006000006000000000005010007 .white)) (h2763 : Safe .white (position 0x4000040c60600006000006000000000005010070 .white)) (h2767 : Safe .white (position 0x4000040c60600006000006000000007005010000 .white)) (h2770 : Safe .white (position 0x4000040c60600006000006700000000005010000 .white)) : Safe .white (position 0x4000040c60600006000006000000000705010000 .black) :=
  node_sound (es := [⟨⟨(0,1),(0,0),none⟩,some (position 0x4000040c60600006000006000000000005010007 .white)⟩, ⟨⟨(0,1),(1,0),none⟩,some (position 0x4000040c60600006000006000000000005010070 .white)⟩, ⟨⟨(0,1),(1,1),none⟩,some (position 0x4000040c60600006000006000000007005010000 .white)⟩, ⟨⟨(0,1),(1,2),none⟩,some (position 0x4000040c60600006000006700000000005010000 .white)⟩]) (by decide) (.cons h2757 (.cons h2763 (.cons h2767 (.cons h2770 .nil))))

theorem step2772 (h2771 : Safe .white (position 0x4000040c60600006000006000000000705010000 .black)) : Safe .white (position 0xc000040c60600006004006000000000705010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,some (position 0x4000040c60600006000006000000000705010000 .black)⟩]) (by decide) (.cons h2771 .nil)

theorem step2773  : Safe .white (position 0x40000000606000c6000006000000000005010700 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2774 (h2752 : Safe .white (position 0x4000000c60600046000006000000000005010070 .white)) (h2754 : Safe .white (position 0x4000000c60600046000006000000007005010000 .white)) (h2760 : Safe .white (position 0x4000000c60600046000006000000070005010000 .white)) (h2773 : Safe .white (position 0x40000000606000c6000006000000000005010700 .white)) : Safe .white (position 0x4000000c60600046000006000000000005010700 .black) :=
  node_sound (es := [⟨⟨(2,0),(1,0),none⟩,some (position 0x4000000c60600046000006000000000005010070 .white)⟩, ⟨⟨(2,0),(1,1),none⟩,some (position 0x4000000c60600046000006000000007005010000 .white)⟩, ⟨⟨(2,0),(2,1),none⟩,some (position 0x4000000c60600046000006000000070005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000606000c6000006000000000005010700 .white)⟩]) (by decide) (.cons h2752 (.cons h2754 (.cons h2760 (.cons h2773 .nil))))

theorem step2775 (h2774 : Safe .white (position 0x4000000c60600046000006000000000005010700 .black)) : Safe .white (position 0x4000040c60600006000006000000000005010700 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,3),none⟩,some (position 0x4000000c60600046000006000000000005010700 .black)⟩]) (by decide) (.cons h2774 .nil)

theorem step2776  : Safe .white (position 0x40000000606000c6000006000000000705010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2777 (h2758 : Safe .white (position 0x4000000c60600046000006000000000005010007 .white)) (h2752 : Safe .white (position 0x4000000c60600046000006000000000005010070 .white)) (h2754 : Safe .white (position 0x4000000c60600046000006000000007005010000 .white)) (h2764 : Safe .white (position 0x4000000c60600046000006700000000005010000 .white)) (h2776 : Safe .white (position 0x40000000606000c6000006000000000705010000 .white)) : Safe .white (position 0x4000000c60600046000006000000000705010000 .black) :=
  node_sound (es := [⟨⟨(0,1),(0,0),none⟩,some (position 0x4000000c60600046000006000000000005010007 .white)⟩, ⟨⟨(0,1),(1,0),none⟩,some (position 0x4000000c60600046000006000000000005010070 .white)⟩, ⟨⟨(0,1),(1,1),none⟩,some (position 0x4000000c60600046000006000000007005010000 .white)⟩, ⟨⟨(0,1),(1,2),none⟩,some (position 0x4000000c60600046000006700000000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000606000c6000006000000000705010000 .white)⟩]) (by decide) (.cons h2758 (.cons h2752 (.cons h2754 (.cons h2764 (.cons h2776 .nil)))))

theorem step2778 (h2777 : Safe .white (position 0x4000000c60600046000006000000000705010000 .black)) : Safe .white (position 0x4000040c60600006000006000000000705010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,3),none⟩,some (position 0x4000000c60600046000006000000000705010000 .black)⟩]) (by decide) (.cons h2777 .nil)

theorem step2779  : Safe .white (position 0x40000000606000c6000006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2780 (h2752 : Safe .white (position 0x4000000c60600046000006000000000005010070 .white)) (h2759 : Safe .white (position 0x4000000c60600046000006000000000005010700 .white)) (h2754 : Safe .white (position 0x4000000c60600046000006000000007005010000 .white)) (h2764 : Safe .white (position 0x4000000c60600046000006700000000005010000 .white)) (h2051 : Safe .white (position 0x4000000c60600046000076000000000005010000 .white)) (h2779 : Safe .white (position 0x40000000606000c6000006000000070005010000 .white)) : Safe .white (position 0x4000000c60600046000006000000070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x4000000c60600046000006000000000005010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x4000000c60600046000006000000000005010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x4000000c60600046000006000000007005010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x4000000c60600046000006700000000005010000 .white)⟩, ⟨⟨(2,1),(3,2),none⟩,some (position 0x4000000c60600046000076000000000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000606000c6000006000000070005010000 .white)⟩]) (by decide) (.cons h2752 (.cons h2759 (.cons h2754 (.cons h2764 (.cons h2051 (.cons h2779 .nil))))))

theorem step2781 (h2780 : Safe .white (position 0x4000000c60600046000006000000070005010000 .black)) : Safe .white (position 0x4000040c60600006000006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,3),none⟩,some (position 0x4000000c60600046000006000000070005010000 .black)⟩]) (by decide) (.cons h2780 .nil)

theorem step2782  : Safe .white (position 0x404000000c60600006000000000000007005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2783  : Safe .white (position 0x404000000c60600006000000000000070005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2784  : Safe .white (position 0x404000000c60600006000000700000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2785  : Safe .white (position 0x404000000c60600006000070000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2786  : Safe .white (position 0x404000000c60600076000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2787  : Safe .white (position 0x404000000c60600706000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2788 (h2782 : Safe .white (position 0x404000000c60600006000000000000007005010000 .white)) (h2783 : Safe .white (position 0x404000000c60600006000000000000070005010000 .white)) (h2784 : Safe .white (position 0x404000000c60600006000000700000000005010000 .white)) (h2785 : Safe .white (position 0x404000000c60600006000070000000000005010000 .white)) (h2786 : Safe .white (position 0x404000000c60600076000000000000000005010000 .white)) (h2787 : Safe .white (position 0x404000000c60600706000000000000000005010000 .white)) : Safe .white (position 0x404000000c60600006000007000000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x404000000c60600006000000000000007005010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x404000000c60600006000000000000070005010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x404000000c60600006000000700000000005010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x404000000c60600006000070000000000005010000 .white)⟩, ⟨⟨(2,2),(1,3),none⟩,some (position 0x404000000c60600076000000000000000005010000 .white)⟩, ⟨⟨(2,2),(2,3),none⟩,some (position 0x404000000c60600706000000000000000005010000 .white)⟩]) (by decide) (.cons h2782 (.cons h2783 (.cons h2784 (.cons h2785 (.cons h2786 (.cons h2787 .nil))))))

theorem step2789 (h2788 : Safe .white (position 0x404000000c60600006000007000000000005010000 .black)) : Safe .white (position 0x4000040c60600006000007000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,5),none⟩,some (position 0x404000000c60600006000007000000000005010000 .black)⟩]) (by decide) (.cons h2788 .nil)

theorem step2790 (h2757 : Safe .white (position 0x4000040c60600006000006000000000005010007 .white)) (h2763 : Safe .white (position 0x4000040c60600006000006000000000005010070 .white)) (h2775 : Safe .white (position 0x4000040c60600006000006000000000005010700 .white)) (h2778 : Safe .white (position 0x4000040c60600006000006000000000705010000 .white)) (h2781 : Safe .white (position 0x4000040c60600006000006000000070005010000 .white)) (h2770 : Safe .white (position 0x4000040c60600006000006700000000005010000 .white)) (h2789 : Safe .white (position 0x4000040c60600006000007000000000005010000 .white)) : Safe .white (position 0x4000040c60600006000006000000007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x4000040c60600006000006000000000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x4000040c60600006000006000000000005010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x4000040c60600006000006000000000005010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x4000040c60600006000006000000000705010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x4000040c60600006000006000000070005010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x4000040c60600006000006700000000005010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0x4000040c60600006000007000000000005010000 .white)⟩]) (by decide) (.cons h2757 (.cons h2763 (.cons h2775 (.cons h2778 (.cons h2781 (.cons h2770 (.cons h2789 .nil)))))))

theorem step2791 (h2790 : Safe .white (position 0x4000040c60600006000006000000007005010000 .black)) : Safe .white (position 0xc000040c60600006004006000000007005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,some (position 0x4000040c60600006000006000000007005010000 .black)⟩]) (by decide) (.cons h2790 .nil)

theorem step2792 (h2760 : Safe .white (position 0x4000000c60600046000006000000070005010000 .white)) (h2052 : Safe .white (position 0x4000000c60600046000706000000000005010000 .white)) (h1000 : Safe .white (position 0x4000000c60600746000006000000000005010000 .white)) (h1001 : Safe .white (position 0x4000000c60670046000006000000000005010000 .white)) (h266 : Safe .white (position 0x40000000606000c6000076000000000005010000 .white)) : Safe .white (position 0x4000000c60600046000076000000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x4000000c60600046000006000000070005010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x4000000c60600046000706000000000005010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x4000000c60600746000006000000000005010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x4000000c60670046000006000000000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000606000c6000076000000000005010000 .white)⟩]) (by decide) (.cons h2760 (.cons h2052 (.cons h1000 (.cons h1001 (.cons h266 .nil)))))

theorem step2793 (h2792 : Safe .white (position 0x4000000c60600046000076000000000005010000 .black)) : Safe .white (position 0x4000040c60600006000076000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,3),none⟩,some (position 0x4000000c60600046000076000000000005010000 .black)⟩]) (by decide) (.cons h2792 .nil)

theorem step2794 (h2763 : Safe .white (position 0x4000040c60600006000006000000000005010070 .white)) (h2775 : Safe .white (position 0x4000040c60600006000006000000000005010700 .white)) (h2767 : Safe .white (position 0x4000040c60600006000006000000007005010000 .white)) (h2770 : Safe .white (position 0x4000040c60600006000006700000000005010000 .white)) (h2789 : Safe .white (position 0x4000040c60600006000007000000000005010000 .white)) (h2793 : Safe .white (position 0x4000040c60600006000076000000000005010000 .white)) : Safe .white (position 0x4000040c60600006000006000000070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x4000040c60600006000006000000000005010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x4000040c60600006000006000000000005010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x4000040c60600006000006000000007005010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x4000040c60600006000006700000000005010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0x4000040c60600006000007000000000005010000 .white)⟩, ⟨⟨(2,1),(3,2),none⟩,some (position 0x4000040c60600006000076000000000005010000 .white)⟩]) (by decide) (.cons h2763 (.cons h2775 (.cons h2767 (.cons h2770 (.cons h2789 (.cons h2793 .nil))))))

theorem step2795 (h2794 : Safe .white (position 0x4000040c60600006000006000000070005010000 .black)) : Safe .white (position 0xc000040c60600006004006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,some (position 0x4000040c60600006000006000000070005010000 .black)⟩]) (by decide) (.cons h2794 .nil)

theorem step2796  : Safe .white (position 0x404000000c60600006000000000000000005010007 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2797  : Safe .white (position 0x404000000c60600006000000000000000005010070 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2798  : Safe .white (position 0x404000000c60600006000000000000000005010700 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2799  : Safe .white (position 0x404000000c60600006000000000000000705010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2800  : Safe .white (position 0x404000000c60600006000000070000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2801  : Safe .white (position 0x404000000c60600006000007000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2802 (h2796 : Safe .white (position 0x404000000c60600006000000000000000005010007 .white)) (h2797 : Safe .white (position 0x404000000c60600006000000000000000005010070 .white)) (h2798 : Safe .white (position 0x404000000c60600006000000000000000005010700 .white)) (h2799 : Safe .white (position 0x404000000c60600006000000000000000705010000 .white)) (h2783 : Safe .white (position 0x404000000c60600006000000000000070005010000 .white)) (h2800 : Safe .white (position 0x404000000c60600006000000070000000005010000 .white)) (h2784 : Safe .white (position 0x404000000c60600006000000700000000005010000 .white)) (h2801 : Safe .white (position 0x404000000c60600006000007000000000005010000 .white)) : Safe .white (position 0x404000000c60600006000000000000007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x404000000c60600006000000000000000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x404000000c60600006000000000000000005010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x404000000c60600006000000000000000005010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x404000000c60600006000000000000000705010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x404000000c60600006000000000000070005010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x404000000c60600006000000070000000005010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x404000000c60600006000000700000000005010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0x404000000c60600006000007000000000005010000 .white)⟩]) (by decide) (.cons h2796 (.cons h2797 (.cons h2798 (.cons h2799 (.cons h2783 (.cons h2800 (.cons h2784 (.cons h2801 .nil))))))))

theorem step2803 (h2802 : Safe .white (position 0x404000000c60600006000000000000007005010000 .black)) : Safe .white (position 0x4000040c60600006000000000000007005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,5),none⟩,some (position 0x404000000c60600006000000000000007005010000 .black)⟩]) (by decide) (.cons h2802 .nil)

theorem step2804 (h2797 : Safe .white (position 0x404000000c60600006000000000000000005010070 .white)) (h2798 : Safe .white (position 0x404000000c60600006000000000000000005010700 .white)) (h2782 : Safe .white (position 0x404000000c60600006000000000000007005010000 .white)) (h2784 : Safe .white (position 0x404000000c60600006000000700000000005010000 .white)) (h2801 : Safe .white (position 0x404000000c60600006000007000000000005010000 .white)) (h2785 : Safe .white (position 0x404000000c60600006000070000000000005010000 .white)) : Safe .white (position 0x404000000c60600006000000000000070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x404000000c60600006000000000000000005010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x404000000c60600006000000000000000005010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x404000000c60600006000000000000007005010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x404000000c60600006000000700000000005010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0x404000000c60600006000007000000000005010000 .white)⟩, ⟨⟨(2,1),(3,2),none⟩,some (position 0x404000000c60600006000070000000000005010000 .white)⟩]) (by decide) (.cons h2797 (.cons h2798 (.cons h2782 (.cons h2784 (.cons h2801 (.cons h2785 .nil))))))

theorem step2805 (h2804 : Safe .white (position 0x404000000c60600006000000000000070005010000 .black)) : Safe .white (position 0x4000040c60600006000000000000070005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,5),none⟩,some (position 0x404000000c60600006000000000000070005010000 .black)⟩]) (by decide) (.cons h2804 .nil)

theorem step2806  : Safe .white (position 0x404000000c60600007000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2807 (h2799 : Safe .white (position 0x404000000c60600006000000000000000705010000 .white)) (h2782 : Safe .white (position 0x404000000c60600006000000000000007005010000 .white)) (h2783 : Safe .white (position 0x404000000c60600006000000000000070005010000 .white)) (h2800 : Safe .white (position 0x404000000c60600006000000070000000005010000 .white)) (h2801 : Safe .white (position 0x404000000c60600006000007000000000005010000 .white)) (h2806 : Safe .white (position 0x404000000c60600007000000000000000005010000 .white)) (h2786 : Safe .white (position 0x404000000c60600076000000000000000005010000 .white)) (h2787 : Safe .white (position 0x404000000c60600706000000000000000005010000 .white)) : Safe .white (position 0x404000000c60600006000000700000000005010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0x404000000c60600006000000000000000705010000 .white)⟩, ⟨⟨(1,2),(1,1),none⟩,some (position 0x404000000c60600006000000000000007005010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0x404000000c60600006000000000000070005010000 .white)⟩, ⟨⟨(1,2),(0,2),none⟩,some (position 0x404000000c60600006000000070000000005010000 .white)⟩, ⟨⟨(1,2),(2,2),none⟩,some (position 0x404000000c60600006000007000000000005010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0x404000000c60600007000000000000000005010000 .white)⟩, ⟨⟨(1,2),(1,3),none⟩,some (position 0x404000000c60600076000000000000000005010000 .white)⟩, ⟨⟨(1,2),(2,3),none⟩,some (position 0x404000000c60600706000000000000000005010000 .white)⟩]) (by decide) (.cons h2799 (.cons h2782 (.cons h2783 (.cons h2800 (.cons h2801 (.cons h2806 (.cons h2786 (.cons h2787 .nil))))))))

theorem step2808 (h2807 : Safe .white (position 0x404000000c60600006000000700000000005010000 .black)) : Safe .white (position 0x4000040c60600006000000700000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,5),none⟩,some (position 0x404000000c60600006000000700000000005010000 .black)⟩]) (by decide) (.cons h2807 .nil)

theorem step2809  : Safe .white (position 0x404000000c60670006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2810 (h2783 : Safe .white (position 0x404000000c60600006000000000000070005010000 .white)) (h2801 : Safe .white (position 0x404000000c60600006000007000000000005010000 .white)) (h2787 : Safe .white (position 0x404000000c60600706000000000000000005010000 .white)) (h2809 : Safe .white (position 0x404000000c60670006000000000000000005010000 .white)) : Safe .white (position 0x404000000c60600006000070000000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x404000000c60600006000000000000070005010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x404000000c60600006000007000000000005010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x404000000c60600706000000000000000005010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x404000000c60670006000000000000000005010000 .white)⟩]) (by decide) (.cons h2783 (.cons h2801 (.cons h2787 (.cons h2809 .nil))))

theorem step2811 (h2810 : Safe .white (position 0x404000000c60600006000070000000000005010000 .black)) : Safe .white (position 0x4000040c60600006000070000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,5),none⟩,some (position 0x404000000c60600006000070000000000005010000 .black)⟩]) (by decide) (.cons h2810 .nil)

theorem step2812  : Safe .white (position 0x404000700c60600006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2813 (h2784 : Safe .white (position 0x404000000c60600006000000700000000005010000 .white)) (h2801 : Safe .white (position 0x404000000c60600006000007000000000005010000 .white)) (h2785 : Safe .white (position 0x404000000c60600006000070000000000005010000 .white)) (h2786 : Safe .white (position 0x404000000c60600076000000000000000005010000 .white)) (h2812 : Safe .white (position 0x404000700c60600006000000000000000005010000 .white)) : Safe .white (position 0x404000000c60600706000000000000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,3),(1,2),none⟩,some (position 0x404000000c60600006000000700000000005010000 .white)⟩, ⟨⟨(2,3),(2,2),none⟩,some (position 0x404000000c60600006000007000000000005010000 .white)⟩, ⟨⟨(2,3),(3,2),none⟩,some (position 0x404000000c60600006000070000000000005010000 .white)⟩, ⟨⟨(2,3),(1,3),none⟩,some (position 0x404000000c60600076000000000000000005010000 .white)⟩, ⟨⟨(2,3),(3,4),none⟩,some (position 0x404000700c60600006000000000000000005010000 .white)⟩]) (by decide) (.cons h2784 (.cons h2801 (.cons h2785 (.cons h2786 (.cons h2812 .nil)))))

theorem step2814 (h2813 : Safe .white (position 0x404000000c60600706000000000000000005010000 .black)) : Safe .white (position 0x4000040c60600706000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,5),none⟩,some (position 0x404000000c60600706000000000000000005010000 .black)⟩]) (by decide) (.cons h2813 .nil)

theorem step2815 (h2803 : Safe .white (position 0x4000040c60600006000000000000007005010000 .white)) (h2805 : Safe .white (position 0x4000040c60600006000000000000070005010000 .white)) (h2808 : Safe .white (position 0x4000040c60600006000000700000000005010000 .white)) (h2811 : Safe .white (position 0x4000040c60600006000070000000000005010000 .white)) (h2814 : Safe .white (position 0x4000040c60600706000000000000000005010000 .white)) : Safe .white (position 0x4000040c60600006000007000000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x4000040c60600006000000000000007005010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x4000040c60600006000000000000070005010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x4000040c60600006000000700000000005010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x4000040c60600006000070000000000005010000 .white)⟩, ⟨⟨(2,2),(2,3),none⟩,some (position 0x4000040c60600706000000000000000005010000 .white)⟩]) (by decide) (.cons h2803 (.cons h2805 (.cons h2808 (.cons h2811 (.cons h2814 .nil)))))

theorem step2816 (h2815 : Safe .white (position 0x4000040c60600006000007000000000005010000 .black)) : Safe .white (position 0xc000040c60600006004007000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,some (position 0x4000040c60600006000007000000000005010000 .black)⟩]) (by decide) (.cons h2815 .nil)

theorem step2817  : Safe .white (position 0xc000000460600000004006000000000705010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2818  : Safe .white (position 0xc000000460600000004006000000007005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2819  : Safe .white (position 0xc000000460600000004006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2820  : Safe .white (position 0xc000000460600000004006070000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2821  : Safe .white (position 0xc000000460600007004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2822  : Safe .white (position 0xc000000460600700004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2823 (h2817 : Safe .white (position 0xc000000460600000004006000000000705010000 .white)) (h2818 : Safe .white (position 0xc000000460600000004006000000007005010000 .white)) (h2819 : Safe .white (position 0xc000000460600000004006000000070005010000 .white)) (h2820 : Safe .white (position 0xc000000460600000004006070000000005010000 .white)) (h2821 : Safe .white (position 0xc000000460600007004006000000000005010000 .white)) (h2822 : Safe .white (position 0xc000000460600700004006000000000005010000 .white)) : Safe .white (position 0xc000000460600000004006700000000005010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0xc000000460600000004006000000000705010000 .white)⟩, ⟨⟨(1,2),(1,1),none⟩,some (position 0xc000000460600000004006000000007005010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0xc000000460600000004006000000070005010000 .white)⟩, ⟨⟨(1,2),(0,2),none⟩,some (position 0xc000000460600000004006070000000005010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0xc000000460600007004006000000000005010000 .white)⟩, ⟨⟨(1,2),(2,3),none⟩,some (position 0xc000000460600700004006000000000005010000 .white)⟩]) (by decide) (.cons h2817 (.cons h2818 (.cons h2819 (.cons h2820 (.cons h2821 (.cons h2822 .nil))))))

theorem step2824 (h2823 : Safe .white (position 0xc000000460600000004006700000000005010000 .black)) : Safe .white (position 0xc000000c60600040004006700000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,some (position 0xc000000460600000004006700000000005010000 .black)⟩]) (by decide) (.cons h2823 .nil)

theorem step2825  : Safe .white (position 0xc000000760600000004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2826  : Safe .white (position 0xc000070460600000004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2827  : Safe .white (position 0x7c000000460600000004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2828 (h2821 : Safe .white (position 0xc000000460600007004006000000000005010000 .white)) (h2822 : Safe .white (position 0xc000000460600700004006000000000005010000 .white)) (h2825 : Safe .white (position 0xc000000760600000004006000000000005010000 .white)) (h2826 : Safe .white (position 0xc000070460600000004006000000000005010000 .white)) (h2827 : Safe .white (position 0x7c000000460600000004006000000000005010000 .white)) : Safe .white (position 0xc000007460600000004006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(1,4),(0,3),none⟩,some (position 0xc000000460600007004006000000000005010000 .white)⟩, ⟨⟨(1,4),(2,3),none⟩,some (position 0xc000000460600700004006000000000005010000 .white)⟩, ⟨⟨(1,4),(0,4),none⟩,some (position 0xc000000760600000004006000000000005010000 .white)⟩, ⟨⟨(1,4),(2,4),none⟩,some (position 0xc000070460600000004006000000000005010000 .white)⟩, ⟨⟨(1,4),(0,5),none⟩,some (position 0x7c000000460600000004006000000000005010000 .white)⟩]) (by decide) (.cons h2821 (.cons h2822 (.cons h2825 (.cons h2826 (.cons h2827 .nil)))))

theorem step2829 (h2828 : Safe .white (position 0xc000007460600000004006000000000005010000 .black)) : Safe .white (position 0xc000007c60600040004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,some (position 0xc000007460600000004006000000000005010000 .black)⟩]) (by decide) (.cons h2828 .nil)

theorem step2830  : Safe .white (position 0xc000000060600060004000070000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2831  : Safe .white (position 0xc000000060600060004000700000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2832  : Safe .white (position 0xc000000060600070004000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2833  : Safe .white (position 0xc000007060600060004000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2834 (h2830 : Safe .white (position 0xc000000060600060004000070000000005010000 .white)) (h2831 : Safe .white (position 0xc000000060600060004000700000000005010000 .white)) (h2832 : Safe .white (position 0xc000000060600070004000000000000005010000 .white)) (h2833 : Safe .white (position 0xc000007060600060004000000000000005010000 .white)) : Safe .white (position 0xc000000060600067004000000000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0xc000000060600060004000070000000005010000 .white)⟩, ⟨⟨(0,3),(1,2),none⟩,some (position 0xc000000060600060004000700000000005010000 .white)⟩, ⟨⟨(0,3),(1,3),none⟩,some (position 0xc000000060600070004000000000000005010000 .white)⟩, ⟨⟨(0,3),(1,4),none⟩,some (position 0xc000007060600060004000000000000005010000 .white)⟩]) (by decide) (.cons h2830 (.cons h2831 (.cons h2832 (.cons h2833 .nil))))

theorem step2835 (h2834 : Safe .white (position 0xc000000060600067004000000000000005010000 .black)) : Safe .white (position 0xc0000000606000c7004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,some (position 0xc000000060600067004000000000000005010000 .black)⟩]) (by decide) (.cons h2834 .nil)

theorem step2836 (h2824 : Safe .white (position 0xc000000c60600040004006700000000005010000 .white)) (h2829 : Safe .white (position 0xc000007c60600040004006000000000005010000 .white)) (h2835 : Safe .white (position 0xc0000000606000c7004006000000000005010000 .white)) : Safe .white (position 0xc000000c60600047004006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(1,2),none⟩,some (position 0xc000000c60600040004006700000000005010000 .white)⟩, ⟨⟨(0,3),(1,4),none⟩,some (position 0xc000007c60600040004006000000000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0xc0000000606000c7004006000000000005010000 .white)⟩]) (by decide) (.cons h2824 (.cons h2829 (.cons h2835 .nil)))

theorem step2837 (h2836 : Safe .white (position 0xc000000c60600047004006000000000005010000 .black)) : Safe .white (position 0xc000040c60600007004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,3),none⟩,some (position 0xc000000c60600047004006000000000005010000 .black)⟩]) (by decide) (.cons h2836 .nil)

theorem step2838 (h2769 : Safe .white (position 0x4000000c60600046000006700000000005010000 .black)) : Safe .white (position 0xc000000c60600046004006700000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,some (position 0x4000000c60600046000006700000000005010000 .black)⟩]) (by decide) (.cons h2769 .nil)

theorem step2839 (h2792 : Safe .white (position 0x4000000c60600046000076000000000005010000 .black)) : Safe .white (position 0xc000000c60600046004076000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,some (position 0x4000000c60600046000076000000000005010000 .black)⟩]) (by decide) (.cons h2792 .nil)

theorem step2840  : Safe .white (position 0xc000000060600066004000700000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2841  : Safe .white (position 0xc000000060600066004007000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2842  : Safe .white (position 0xc000000060600066004070000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2843  : Safe .white (position 0xc000000060600076004000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2844  : Safe .white (position 0xc000000060607066004000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2845 (h2840 : Safe .white (position 0xc000000060600066004000700000000005010000 .white)) (h2841 : Safe .white (position 0xc000000060600066004007000000000005010000 .white)) (h2842 : Safe .white (position 0xc000000060600066004070000000000005010000 .white)) (h2843 : Safe .white (position 0xc000000060600076004000000000000005010000 .white)) (h2844 : Safe .white (position 0xc000000060607066004000000000000005010000 .white)) : Safe .white (position 0xc000000060600766004000000000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,3),(1,2),none⟩,some (position 0xc000000060600066004000700000000005010000 .white)⟩, ⟨⟨(2,3),(2,2),none⟩,some (position 0xc000000060600066004007000000000005010000 .white)⟩, ⟨⟨(2,3),(3,2),none⟩,some (position 0xc000000060600066004070000000000005010000 .white)⟩, ⟨⟨(2,3),(1,3),none⟩,some (position 0xc000000060600076004000000000000005010000 .white)⟩, ⟨⟨(2,3),(3,3),none⟩,some (position 0xc000000060607066004000000000000005010000 .white)⟩]) (by decide) (.cons h2840 (.cons h2841 (.cons h2842 (.cons h2843 (.cons h2844 .nil)))))

theorem step2846 (h2845 : Safe .white (position 0xc000000060600766004000000000000005010000 .black)) : Safe .white (position 0xc0000000606007c6004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,some (position 0xc000000060600766004000000000000005010000 .black)⟩]) (by decide) (.cons h2845 .nil)

theorem step2847 (h2838 : Safe .white (position 0xc000000c60600046004006700000000005010000 .white)) (h2839 : Safe .white (position 0xc000000c60600046004076000000000005010000 .white)) (h2846 : Safe .white (position 0xc0000000606007c6004006000000000005010000 .white)) : Safe .white (position 0xc000000c60600746004006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,3),(1,2),none⟩,some (position 0xc000000c60600046004006700000000005010000 .white)⟩, ⟨⟨(2,3),(3,2),none⟩,some (position 0xc000000c60600046004076000000000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0xc0000000606007c6004006000000000005010000 .white)⟩]) (by decide) (.cons h2838 (.cons h2839 (.cons h2846 .nil)))

theorem step2848 (h2847 : Safe .white (position 0xc000000c60600746004006000000000005010000 .black)) : Safe .white (position 0xc000040c60600706004006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,3),none⟩,some (position 0xc000000c60600746004006000000000005010000 .black)⟩]) (by decide) (.cons h2847 .nil)

theorem step2849 (h2772 : Safe .white (position 0xc000040c60600006004006000000000705010000 .white)) (h2791 : Safe .white (position 0xc000040c60600006004006000000007005010000 .white)) (h2795 : Safe .white (position 0xc000040c60600006004006000000070005010000 .white)) (h2816 : Safe .white (position 0xc000040c60600006004007000000000005010000 .white)) (h2837 : Safe .white (position 0xc000040c60600007004006000000000005010000 .white)) (h2848 : Safe .white (position 0xc000040c60600706004006000000000005010000 .white)) : Safe .white (position 0xc000040c60600006004006700000000005010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0xc000040c60600006004006000000000705010000 .white)⟩, ⟨⟨(1,2),(1,1),none⟩,some (position 0xc000040c60600006004006000000007005010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0xc000040c60600006004006000000070005010000 .white)⟩, ⟨⟨(1,2),(2,2),none⟩,some (position 0xc000040c60600006004007000000000005010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0xc000040c60600007004006000000000005010000 .white)⟩, ⟨⟨(1,2),(2,3),none⟩,some (position 0xc000040c60600706004006000000000005010000 .white)⟩]) (by decide) (.cons h2772 (.cons h2791 (.cons h2795 (.cons h2816 (.cons h2837 (.cons h2848 .nil))))))

theorem step2850 (h2849 : Safe .white (position 0xc000040c60600006004006700000000005010000 .black)) : Safe .white (position 0x4000000000000c0000c0c60600006004006700000000005010000 .white) :=
  node_sound (es := [⟨⟨(4,6),(2,4),none⟩,some (position 0xc000040c60600006004006700000000005010000 .black)⟩]) (by decide) (.cons h2849 .nil)

theorem step2851 (h2797 : Safe .white (position 0x404000000c60600006000000000000000005010070 .white)) (h2799 : Safe .white (position 0x404000000c60600006000000000000000705010000 .white)) (h2782 : Safe .white (position 0x404000000c60600006000000000000007005010000 .white)) : Safe .white (position 0x404000000c60600006000000000000000005010007 .black) :=
  node_sound (es := [⟨⟨(0,0),(1,0),none⟩,some (position 0x404000000c60600006000000000000000005010070 .white)⟩, ⟨⟨(0,0),(0,1),none⟩,some (position 0x404000000c60600006000000000000000705010000 .white)⟩, ⟨⟨(0,0),(1,1),none⟩,some (position 0x404000000c60600006000000000000007005010000 .white)⟩]) (by decide) (.cons h2797 (.cons h2799 (.cons h2782 .nil)))

theorem step2852 (h2851 : Safe .white (position 0x404000000c60600006000000000000000005010007 .black)) : Safe .white (position 0x4000040c60600006000000000000000005010007 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,5),none⟩,some (position 0x404000000c60600006000000000000000005010007 .black)⟩]) (by decide) (.cons h2851 .nil)

theorem step2853 (h2796 : Safe .white (position 0x404000000c60600006000000000000000005010007 .white)) (h2798 : Safe .white (position 0x404000000c60600006000000000000000005010700 .white)) (h2799 : Safe .white (position 0x404000000c60600006000000000000000705010000 .white)) (h2782 : Safe .white (position 0x404000000c60600006000000000000007005010000 .white)) (h2783 : Safe .white (position 0x404000000c60600006000000000000070005010000 .white)) : Safe .white (position 0x404000000c60600006000000000000000005010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,0),none⟩,some (position 0x404000000c60600006000000000000000005010007 .white)⟩, ⟨⟨(1,0),(2,0),none⟩,some (position 0x404000000c60600006000000000000000005010700 .white)⟩, ⟨⟨(1,0),(0,1),none⟩,some (position 0x404000000c60600006000000000000000705010000 .white)⟩, ⟨⟨(1,0),(1,1),none⟩,some (position 0x404000000c60600006000000000000007005010000 .white)⟩, ⟨⟨(1,0),(2,1),none⟩,some (position 0x404000000c60600006000000000000070005010000 .white)⟩]) (by decide) (.cons h2796 (.cons h2798 (.cons h2799 (.cons h2782 (.cons h2783 .nil)))))

theorem step2854 (h2853 : Safe .white (position 0x404000000c60600006000000000000000005010070 .black)) : Safe .white (position 0x4000040c60600006000000000000000005010070 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,5),none⟩,some (position 0x404000000c60600006000000000000000005010070 .black)⟩]) (by decide) (.cons h2853 .nil)

theorem step2855 (h2797 : Safe .white (position 0x404000000c60600006000000000000000005010070 .white)) (h2782 : Safe .white (position 0x404000000c60600006000000000000007005010000 .white)) (h2783 : Safe .white (position 0x404000000c60600006000000000000070005010000 .white)) : Safe .white (position 0x404000000c60600006000000000000000005010700 .black) :=
  node_sound (es := [⟨⟨(2,0),(1,0),none⟩,some (position 0x404000000c60600006000000000000000005010070 .white)⟩, ⟨⟨(2,0),(1,1),none⟩,some (position 0x404000000c60600006000000000000007005010000 .white)⟩, ⟨⟨(2,0),(2,1),none⟩,some (position 0x404000000c60600006000000000000070005010000 .white)⟩]) (by decide) (.cons h2797 (.cons h2782 (.cons h2783 .nil)))

theorem step2856 (h2855 : Safe .white (position 0x404000000c60600006000000000000000005010700 .black)) : Safe .white (position 0x4000040c60600006000000000000000005010700 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,5),none⟩,some (position 0x404000000c60600006000000000000000005010700 .black)⟩]) (by decide) (.cons h2855 .nil)

theorem step2857 (h2796 : Safe .white (position 0x404000000c60600006000000000000000005010007 .white)) (h2797 : Safe .white (position 0x404000000c60600006000000000000000005010070 .white)) (h2782 : Safe .white (position 0x404000000c60600006000000000000007005010000 .white)) (h2800 : Safe .white (position 0x404000000c60600006000000070000000005010000 .white)) (h2784 : Safe .white (position 0x404000000c60600006000000700000000005010000 .white)) : Safe .white (position 0x404000000c60600006000000000000000705010000 .black) :=
  node_sound (es := [⟨⟨(0,1),(0,0),none⟩,some (position 0x404000000c60600006000000000000000005010007 .white)⟩, ⟨⟨(0,1),(1,0),none⟩,some (position 0x404000000c60600006000000000000000005010070 .white)⟩, ⟨⟨(0,1),(1,1),none⟩,some (position 0x404000000c60600006000000000000007005010000 .white)⟩, ⟨⟨(0,1),(0,2),none⟩,some (position 0x404000000c60600006000000070000000005010000 .white)⟩, ⟨⟨(0,1),(1,2),none⟩,some (position 0x404000000c60600006000000700000000005010000 .white)⟩]) (by decide) (.cons h2796 (.cons h2797 (.cons h2782 (.cons h2800 (.cons h2784 .nil)))))

theorem step2858 (h2857 : Safe .white (position 0x404000000c60600006000000000000000705010000 .black)) : Safe .white (position 0x4000040c60600006000000000000000705010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,5),none⟩,some (position 0x404000000c60600006000000000000000705010000 .black)⟩]) (by decide) (.cons h2857 .nil)

theorem step2859 (h2852 : Safe .white (position 0x4000040c60600006000000000000000005010007 .white)) (h2854 : Safe .white (position 0x4000040c60600006000000000000000005010070 .white)) (h2856 : Safe .white (position 0x4000040c60600006000000000000000005010700 .white)) (h2858 : Safe .white (position 0x4000040c60600006000000000000000705010000 .white)) (h2805 : Safe .white (position 0x4000040c60600006000000000000070005010000 .white)) (h2808 : Safe .white (position 0x4000040c60600006000000700000000005010000 .white)) (h2789 : Safe .white (position 0x4000040c60600006000007000000000005010000 .white)) : Safe .white (position 0x4000040c60600006000000000000007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x4000040c60600006000000000000000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x4000040c60600006000000000000000005010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x4000040c60600006000000000000000005010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x4000040c60600006000000000000000705010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x4000040c60600006000000000000070005010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x4000040c60600006000000700000000005010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0x4000040c60600006000007000000000005010000 .white)⟩]) (by decide) (.cons h2852 (.cons h2854 (.cons h2856 (.cons h2858 (.cons h2805 (.cons h2808 (.cons h2789 .nil)))))))

theorem step2860 (h2859 : Safe .white (position 0x4000040c60600006000000000000007005010000 .black)) : Safe .white (position 0xc000040c60600006004000000000007005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,some (position 0x4000040c60600006000000000000007005010000 .black)⟩]) (by decide) (.cons h2859 .nil)

theorem step2861 (h2854 : Safe .white (position 0x4000040c60600006000000000000000005010070 .white)) (h2856 : Safe .white (position 0x4000040c60600006000000000000000005010700 .white)) (h2803 : Safe .white (position 0x4000040c60600006000000000000007005010000 .white)) (h2808 : Safe .white (position 0x4000040c60600006000000700000000005010000 .white)) (h2789 : Safe .white (position 0x4000040c60600006000007000000000005010000 .white)) (h2811 : Safe .white (position 0x4000040c60600006000070000000000005010000 .white)) : Safe .white (position 0x4000040c60600006000000000000070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x4000040c60600006000000000000000005010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x4000040c60600006000000000000000005010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x4000040c60600006000000000000007005010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x4000040c60600006000000700000000005010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0x4000040c60600006000007000000000005010000 .white)⟩, ⟨⟨(2,1),(3,2),none⟩,some (position 0x4000040c60600006000070000000000005010000 .white)⟩]) (by decide) (.cons h2854 (.cons h2856 (.cons h2803 (.cons h2808 (.cons h2789 (.cons h2811 .nil))))))

theorem step2862 (h2861 : Safe .white (position 0x4000040c60600006000000000000070005010000 .black)) : Safe .white (position 0xc000040c60600006004000000000070005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,some (position 0x4000040c60600006000000000000070005010000 .black)⟩]) (by decide) (.cons h2861 .nil)

theorem step2863  : Safe .white (position 0x404000000c60600000000000070000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2864  : Safe .white (position 0x404000000c60600000000000700000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2865  : Safe .white (position 0x404000000c60600070000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2866  : Safe .white (position 0x404000007c60600000000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2867 (h2863 : Safe .white (position 0x404000000c60600000000000070000000005010000 .white)) (h2864 : Safe .white (position 0x404000000c60600000000000700000000005010000 .white)) (h2865 : Safe .white (position 0x404000000c60600070000000000000000005010000 .white)) (h2866 : Safe .white (position 0x404000007c60600000000000000000000005010000 .white)) : Safe .white (position 0x404000000c60600007000000000000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0x404000000c60600000000000070000000005010000 .white)⟩, ⟨⟨(0,3),(1,2),none⟩,some (position 0x404000000c60600000000000700000000005010000 .white)⟩, ⟨⟨(0,3),(1,3),none⟩,some (position 0x404000000c60600070000000000000000005010000 .white)⟩, ⟨⟨(0,3),(1,4),none⟩,some (position 0x404000007c60600000000000000000000005010000 .white)⟩]) (by decide) (.cons h2863 (.cons h2864 (.cons h2865 (.cons h2866 .nil))))

theorem step2868 (h2867 : Safe .white (position 0x404000000c60600007000000000000000005010000 .black)) : Safe .white (position 0x4000040c60600007000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,5),none⟩,some (position 0x404000000c60600007000000000000000005010000 .black)⟩]) (by decide) (.cons h2867 .nil)

theorem step2869 (h2858 : Safe .white (position 0x4000040c60600006000000000000000705010000 .white)) (h2803 : Safe .white (position 0x4000040c60600006000000000000007005010000 .white)) (h2805 : Safe .white (position 0x4000040c60600006000000000000070005010000 .white)) (h2789 : Safe .white (position 0x4000040c60600006000007000000000005010000 .white)) (h2868 : Safe .white (position 0x4000040c60600007000000000000000005010000 .white)) (h2814 : Safe .white (position 0x4000040c60600706000000000000000005010000 .white)) : Safe .white (position 0x4000040c60600006000000700000000005010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0x4000040c60600006000000000000000705010000 .white)⟩, ⟨⟨(1,2),(1,1),none⟩,some (position 0x4000040c60600006000000000000007005010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0x4000040c60600006000000000000070005010000 .white)⟩, ⟨⟨(1,2),(2,2),none⟩,some (position 0x4000040c60600006000007000000000005010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0x4000040c60600007000000000000000005010000 .white)⟩, ⟨⟨(1,2),(2,3),none⟩,some (position 0x4000040c60600706000000000000000005010000 .white)⟩]) (by decide) (.cons h2858 (.cons h2803 (.cons h2805 (.cons h2789 (.cons h2868 (.cons h2814 .nil))))))

theorem step2870 (h2869 : Safe .white (position 0x4000040c60600006000000700000000005010000 .black)) : Safe .white (position 0xc000040c60600006004000700000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(7,4),none⟩,some (position 0x4000040c60600006000000700000000005010000 .black)⟩]) (by decide) (.cons h2869 .nil)

theorem step2871  : Safe .white (position 0x404000000c60700006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessBareStrategy
