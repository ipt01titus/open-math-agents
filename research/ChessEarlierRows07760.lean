import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step7760  : Safe .white (position 0xc0060600000000006560004000000010070 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7761  : Safe .white (position 0xc0060600000000006560004000700010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7762  : Safe .white (position 0xc0060600000000006560004007000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7763 (h7760 : Safe .white (position 0xc0060600000000006560004000000010070 .white)) (h7761 : Safe .white (position 0xc0060600000000006560004000700010000 .white)) (h7762 : Safe .white (position 0xc0060600000000006560004007000010000 .white)) : Safe .white (position 0xc0060600000000006560004000000010007 .black) :=
  node_sound (es := [⟨⟨(0,0),(1,0),none⟩,some (position 0xc0060600000000006560004000000010070 .white)⟩, ⟨⟨(0,0),(0,1),none⟩,some (position 0xc0060600000000006560004000700010000 .white)⟩, ⟨⟨(0,0),(1,1),none⟩,some (position 0xc0060600000000006560004007000010000 .white)⟩]) (by decide) (.cons h7760 (.cons h7761 (.cons h7762 .nil)))

theorem step7764 (h7763 : Safe .white (position 0xc0060600000000006560004000000010007 .black)) : Safe .white (position 0xc0060600000000006060004500000010007 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0xc0060600000000006560004000000010007 .black)⟩]) (by decide) (.cons h7763 .nil)

theorem step7765  : Safe .white (position 0xc0060600000000006560004070000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7766 (h7760 : Safe .white (position 0xc0060600000000006560004000000010070 .white)) (h7762 : Safe .white (position 0xc0060600000000006560004007000010000 .white)) (h7765 : Safe .white (position 0xc0060600000000006560004070000010000 .white)) : Safe .white (position 0xc0060600000000006560004000000010700 .black) :=
  node_sound (es := [⟨⟨(2,0),(1,0),none⟩,some (position 0xc0060600000000006560004000000010070 .white)⟩, ⟨⟨(2,0),(1,1),none⟩,some (position 0xc0060600000000006560004007000010000 .white)⟩, ⟨⟨(2,0),(2,1),none⟩,some (position 0xc0060600000000006560004070000010000 .white)⟩]) (by decide) (.cons h7760 (.cons h7762 (.cons h7765 .nil)))

theorem step7767 (h7766 : Safe .white (position 0xc0060600000000006560004000000010700 .black)) : Safe .white (position 0xc0060600000000006060004500000010700 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0xc0060600000000006560004000000010700 .black)⟩]) (by decide) (.cons h7766 .nil)

theorem step7768  : Safe .white (position 0xc0060650000000006060004000000010007 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7769  : Safe .white (position 0xc0060650000000006060004000000010070 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7770  : Safe .white (position 0xc0060650000000006060004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7771  : Safe .white (position 0xc0060650000000006070004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7772  : Safe .white (position 0xc0060650000000006760004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7773  : Safe .white (position 0x60650c00000006060004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7774 (h7768 : Safe .white (position 0xc0060650000000006060004000000010007 .white)) (h7769 : Safe .white (position 0xc0060650000000006060004000000010070 .white)) (h7770 : Safe .white (position 0xc0060650000000006060004007000010000 .white)) (h7771 : Safe .white (position 0xc0060650000000006070004000000010000 .white)) (h7772 : Safe .white (position 0xc0060650000000006760004000000010000 .white)) (h7773 : Safe .white (position 0x60650c00000006060004000700010000 .white)) : Safe .white (position 0xc0060650000000006060004000700010000 .black) :=
  node_sound (es := [⟨⟨(0,1),(0,0),none⟩,some (position 0xc0060650000000006060004000000010007 .white)⟩, ⟨⟨(0,1),(1,0),none⟩,some (position 0xc0060650000000006060004000000010070 .white)⟩, ⟨⟨(0,1),(1,1),none⟩,some (position 0xc0060650000000006060004007000010000 .white)⟩, ⟨⟨(0,1),(0,2),none⟩,some (position 0xc0060650000000006070004000000010000 .white)⟩, ⟨⟨(0,1),(1,2),none⟩,some (position 0xc0060650000000006760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60650c00000006060004000700010000 .white)⟩]) (by decide) (.cons h7768 (.cons h7769 (.cons h7770 (.cons h7771 (.cons h7772 (.cons h7773 .nil))))))

theorem step7775 (h7774 : Safe .white (position 0xc0060650000000006060004000700010000 .black)) : Safe .white (position 0xc0060600000000006060004500700010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0xc0060650000000006060004000700010000 .black)⟩]) (by decide) (.cons h7774 .nil)

theorem step7776  : Safe .white (position 0xc0060650000000006060004000000010700 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7777  : Safe .white (position 0xc0060650000000006060004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7778  : Safe .white (position 0xc0060650000000006060004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7779  : Safe .white (position 0x60650c00000006060004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7780 (h7768 : Safe .white (position 0xc0060650000000006060004000000010007 .white)) (h7769 : Safe .white (position 0xc0060650000000006060004000000010070 .white)) (h7776 : Safe .white (position 0xc0060650000000006060004000000010700 .white)) (h7777 : Safe .white (position 0xc0060650000000006060004000700010000 .white)) (h7778 : Safe .white (position 0xc0060650000000006060004070000010000 .white)) (h7771 : Safe .white (position 0xc0060650000000006070004000000010000 .white)) (h7772 : Safe .white (position 0xc0060650000000006760004000000010000 .white)) (h7779 : Safe .white (position 0x60650c00000006060004007000010000 .white)) : Safe .white (position 0xc0060650000000006060004007000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0xc0060650000000006060004000000010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0xc0060650000000006060004000000010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0xc0060650000000006060004000000010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0xc0060650000000006060004000700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0xc0060650000000006060004070000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0xc0060650000000006070004000000010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0xc0060650000000006760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60650c00000006060004007000010000 .white)⟩]) (by decide) (.cons h7768 (.cons h7769 (.cons h7776 (.cons h7777 (.cons h7778 (.cons h7771 (.cons h7772 (.cons h7779 .nil))))))))

theorem step7781 (h7780 : Safe .white (position 0xc0060650000000006060004007000010000 .black)) : Safe .white (position 0xc0060600000000006060004507000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0xc0060650000000006060004007000010000 .black)⟩]) (by decide) (.cons h7780 .nil)

theorem step7782  : Safe .white (position 0x60650c00000006060004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7783 (h7769 : Safe .white (position 0xc0060650000000006060004000000010070 .white)) (h7776 : Safe .white (position 0xc0060650000000006060004000000010700 .white)) (h7770 : Safe .white (position 0xc0060650000000006060004007000010000 .white)) (h7772 : Safe .white (position 0xc0060650000000006760004000000010000 .white)) (h7782 : Safe .white (position 0x60650c00000006060004070000010000 .white)) : Safe .white (position 0xc0060650000000006060004070000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0xc0060650000000006060004000000010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0xc0060650000000006060004000000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0xc0060650000000006060004007000010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0xc0060650000000006760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60650c00000006060004070000010000 .white)⟩]) (by decide) (.cons h7769 (.cons h7776 (.cons h7770 (.cons h7772 (.cons h7782 .nil)))))

theorem step7784 (h7783 : Safe .white (position 0xc0060650000000006060004070000010000 .black)) : Safe .white (position 0xc0060600000000006060004570000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0xc0060650000000006060004070000010000 .black)⟩]) (by decide) (.cons h7783 .nil)

theorem step7785 (h7764 : Safe .white (position 0xc0060600000000006060004500000010007 .white)) (h7767 : Safe .white (position 0xc0060600000000006060004500000010700 .white)) (h7775 : Safe .white (position 0xc0060600000000006060004500700010000 .white)) (h7781 : Safe .white (position 0xc0060600000000006060004507000010000 .white)) (h7784 : Safe .white (position 0xc0060600000000006060004570000010000 .white)) : Safe .white (position 0xc0060600000000006060004500000010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,0),none⟩,some (position 0xc0060600000000006060004500000010007 .white)⟩, ⟨⟨(1,0),(2,0),none⟩,some (position 0xc0060600000000006060004500000010700 .white)⟩, ⟨⟨(1,0),(0,1),none⟩,some (position 0xc0060600000000006060004500700010000 .white)⟩, ⟨⟨(1,0),(1,1),none⟩,some (position 0xc0060600000000006060004507000010000 .white)⟩, ⟨⟨(1,0),(2,1),none⟩,some (position 0xc0060600000000006060004570000010000 .white)⟩]) (by decide) (.cons h7764 (.cons h7767 (.cons h7775 (.cons h7781 (.cons h7784 .nil)))))

theorem step7786 (h7785 : Safe .white (position 0xc0060600000000006060004500000010070 .black)) : Safe .white (position 0xc0060600000005006060004000000010070 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0060600000000006060004500000010070 .black)⟩]) (by decide) (.cons h7785 .nil)

theorem step7787  : Safe .white (position 0x60600c00000006060004500000010700 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7788 (h7781 : Safe .white (position 0xc0060600000000006060004507000010000 .white)) (h7784 : Safe .white (position 0xc0060600000000006060004570000010000 .white)) (h7787 : Safe .white (position 0x60600c00000006060004500000010700 .white)) : Safe .white (position 0xc0060600000000006060004500000010700 .black) :=
  node_sound (es := [⟨⟨(2,0),(1,1),none⟩,some (position 0xc0060600000000006060004507000010000 .white)⟩, ⟨⟨(2,0),(2,1),none⟩,some (position 0xc0060600000000006060004570000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60600c00000006060004500000010700 .white)⟩]) (by decide) (.cons h7781 (.cons h7784 (.cons h7787 .nil)))

theorem step7789 (h7788 : Safe .white (position 0xc0060600000000006060004500000010700 .black)) : Safe .white (position 0xc0060600000005006060004000000010700 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0060600000000006060004500000010700 .black)⟩]) (by decide) (.cons h7788 .nil)

theorem step7790  : Safe .white (position 0xc0060650000000006000004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7791  : Safe .white (position 0xc0060650000000006000004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7792  : Safe .white (position 0xc0060650000000006700004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7793  : Safe .white (position 0xc0060650007000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7794  : Safe .white (position 0x60650c00000006070004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7795 (h7790 : Safe .white (position 0xc0060650000000006000004000700010000 .white)) (h7791 : Safe .white (position 0xc0060650000000006000004007000010000 .white)) (h7792 : Safe .white (position 0xc0060650000000006700004000000010000 .white)) (h7793 : Safe .white (position 0xc0060650007000006000004000000010000 .white)) (h7794 : Safe .white (position 0x60650c00000006070004000000010000 .white)) : Safe .white (position 0xc0060650000000006070004000000010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0xc0060650000000006000004000700010000 .white)⟩, ⟨⟨(0,2),(1,1),none⟩,some (position 0xc0060650000000006000004007000010000 .white)⟩, ⟨⟨(0,2),(1,2),none⟩,some (position 0xc0060650000000006700004000000010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0xc0060650007000006000004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60650c00000006070004000000010000 .white)⟩]) (by decide) (.cons h7790 (.cons h7791 (.cons h7792 (.cons h7793 (.cons h7794 .nil)))))

theorem step7796 (h7795 : Safe .white (position 0xc0060650000000006070004000000010000 .black)) : Safe .white (position 0xc0060600000000006070004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0xc0060650000000006070004000000010000 .black)⟩]) (by decide) (.cons h7795 .nil)

theorem step7797  : Safe .white (position 0xc0060650000000000060004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7798  : Safe .white (position 0xc0060650000000000060004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7799  : Safe .white (position 0xc0060650000000000760004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7800  : Safe .white (position 0xc0060657000000000060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7801 (h7797 : Safe .white (position 0xc0060650000000000060004007000010000 .white)) (h7798 : Safe .white (position 0xc0060650000000000060004070000010000 .white)) (h7799 : Safe .white (position 0xc0060650000000000760004000000010000 .white)) (h7800 : Safe .white (position 0xc0060657000000000060004000000010000 .white)) : Safe .white (position 0xc0060650000000007060004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0xc0060650000000000060004007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0xc0060650000000000060004070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0xc0060650000000000760004000000010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0xc0060657000000000060004000000010000 .white)⟩]) (by decide) (.cons h7797 (.cons h7798 (.cons h7799 (.cons h7800 .nil))))

theorem step7802 (h7801 : Safe .white (position 0xc0060650000000007060004000000010000 .black)) : Safe .white (position 0xc0060600000000007060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0xc0060650000000007060004000000010000 .black)⟩]) (by decide) (.cons h7801 .nil)

theorem step7803  : Safe .white (position 0x60600c00000006060004507000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7804 (h7764 : Safe .white (position 0xc0060600000000006060004500000010007 .white)) (h7767 : Safe .white (position 0xc0060600000000006060004500000010700 .white)) (h7775 : Safe .white (position 0xc0060600000000006060004500700010000 .white)) (h7784 : Safe .white (position 0xc0060600000000006060004570000010000 .white)) (h7796 : Safe .white (position 0xc0060600000000006070004500000010000 .white)) (h7802 : Safe .white (position 0xc0060600000000007060004500000010000 .white)) (h7803 : Safe .white (position 0x60600c00000006060004507000010000 .white)) : Safe .white (position 0xc0060600000000006060004507000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0xc0060600000000006060004500000010007 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0xc0060600000000006060004500000010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0xc0060600000000006060004500700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0xc0060600000000006060004570000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0xc0060600000000006070004500000010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0xc0060600000000007060004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60600c00000006060004507000010000 .white)⟩]) (by decide) (.cons h7764 (.cons h7767 (.cons h7775 (.cons h7784 (.cons h7796 (.cons h7802 (.cons h7803 .nil)))))))

theorem step7805 (h7804 : Safe .white (position 0xc0060600000000006060004507000010000 .black)) : Safe .white (position 0xc0060600000005006060004007000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0060600000000006060004507000010000 .black)⟩]) (by decide) (.cons h7804 .nil)

theorem step7806  : Safe .white (position 0xc0760650000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7807  : Safe .white (position 0x60650c07000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7808 (h7771 : Safe .white (position 0xc0060650000000006070004000000010000 .white)) (h7772 : Safe .white (position 0xc0060650000000006760004000000010000 .white)) (h7806 : Safe .white (position 0xc0760650000000006060004000000010000 .white)) (h7807 : Safe .white (position 0x60650c07000006060004000000010000 .white)) : Safe .white (position 0xc0060650007000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0xc0060650000000006070004000000010000 .white)⟩, ⟨⟨(0,3),(1,2),none⟩,some (position 0xc0060650000000006760004000000010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0xc0760650000000006060004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60650c07000006060004000000010000 .white)⟩]) (by decide) (.cons h7771 (.cons h7772 (.cons h7806 (.cons h7807 .nil))))

theorem step7809 (h7808 : Safe .white (position 0xc0060650007000006060004000000010000 .black)) : Safe .white (position 0xc0060600007000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0xc0060650007000006060004000000010000 .black)⟩]) (by decide) (.cons h7808 .nil)

theorem step7810 (h7775 : Safe .white (position 0xc0060600000000006060004500700010000 .white)) (h7781 : Safe .white (position 0xc0060600000000006060004507000010000 .white)) (h7784 : Safe .white (position 0xc0060600000000006060004570000010000 .white)) (h7796 : Safe .white (position 0xc0060600000000006070004500000010000 .white)) (h7802 : Safe .white (position 0xc0060600000000007060004500000010000 .white)) (h7809 : Safe .white (position 0xc0060600007000006060004500000010000 .white)) : Safe .white (position 0xc0060600000000006760004500000010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0xc0060600000000006060004500700010000 .white)⟩, ⟨⟨(1,2),(1,1),none⟩,some (position 0xc0060600000000006060004507000010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0xc0060600000000006060004570000010000 .white)⟩, ⟨⟨(1,2),(0,2),none⟩,some (position 0xc0060600000000006070004500000010000 .white)⟩, ⟨⟨(1,2),(2,2),none⟩,some (position 0xc0060600000000007060004500000010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0xc0060600007000006060004500000010000 .white)⟩]) (by decide) (.cons h7775 (.cons h7781 (.cons h7784 (.cons h7796 (.cons h7802 (.cons h7809 .nil))))))

theorem step7811 (h7810 : Safe .white (position 0xc0060600000000006760004500000010000 .black)) : Safe .white (position 0xc0060600000005006760004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0060600000000006760004500000010000 .black)⟩]) (by decide) (.cons h7810 .nil)

theorem step7812  : Safe .white (position 0xc0060650000000000060004000000010007 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7813  : Safe .white (position 0xc0060650000000000060004000000010070 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7814  : Safe .white (position 0xc0060650000000000060004000000010700 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7815  : Safe .white (position 0xc0060650000000000060004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7816  : Safe .white (position 0xc0060650000000000070004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7817  : Safe .white (position 0x60650c00000000060004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7818 (h7812 : Safe .white (position 0xc0060650000000000060004000000010007 .white)) (h7813 : Safe .white (position 0xc0060650000000000060004000000010070 .white)) (h7814 : Safe .white (position 0xc0060650000000000060004000000010700 .white)) (h7815 : Safe .white (position 0xc0060650000000000060004000700010000 .white)) (h7798 : Safe .white (position 0xc0060650000000000060004070000010000 .white)) (h7816 : Safe .white (position 0xc0060650000000000070004000000010000 .white)) (h7799 : Safe .white (position 0xc0060650000000000760004000000010000 .white)) (h7817 : Safe .white (position 0x60650c00000000060004007000010000 .white)) : Safe .white (position 0xc0060650000000000060004007000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0xc0060650000000000060004000000010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0xc0060650000000000060004000000010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0xc0060650000000000060004000000010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0xc0060650000000000060004000700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0xc0060650000000000060004070000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0xc0060650000000000070004000000010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0xc0060650000000000760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60650c00000000060004007000010000 .white)⟩]) (by decide) (.cons h7812 (.cons h7813 (.cons h7814 (.cons h7815 (.cons h7798 (.cons h7816 (.cons h7799 (.cons h7817 .nil))))))))

theorem step7819 (h7818 : Safe .white (position 0xc0060650000000000060004007000010000 .black)) : Safe .white (position 0xc0060600000000000060004507000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0xc0060650000000000060004007000010000 .black)⟩]) (by decide) (.cons h7818 .nil)

theorem step7820  : Safe .white (position 0x60650c00000000060004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7821 (h7813 : Safe .white (position 0xc0060650000000000060004000000010070 .white)) (h7814 : Safe .white (position 0xc0060650000000000060004000000010700 .white)) (h7797 : Safe .white (position 0xc0060650000000000060004007000010000 .white)) (h7799 : Safe .white (position 0xc0060650000000000760004000000010000 .white)) (h7820 : Safe .white (position 0x60650c00000000060004070000010000 .white)) : Safe .white (position 0xc0060650000000000060004070000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0xc0060650000000000060004000000010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0xc0060650000000000060004000000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0xc0060650000000000060004007000010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0xc0060650000000000760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60650c00000000060004070000010000 .white)⟩]) (by decide) (.cons h7813 (.cons h7814 (.cons h7797 (.cons h7799 (.cons h7820 .nil)))))

theorem step7822 (h7821 : Safe .white (position 0xc0060650000000000060004070000010000 .black)) : Safe .white (position 0xc0060600000000000060004570000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0xc0060650000000000060004070000010000 .black)⟩]) (by decide) (.cons h7821 .nil)

theorem step7823  : Safe .white (position 0xc0060600000000007560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7824  : Safe .white (position 0xc0060600000000700560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7825  : Safe .white (position 0xc0060670000000000560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7826  : Safe .white (position 0x7c0060600000000000560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7827 (h7823 : Safe .white (position 0xc0060600000000007560004000000010000 .white)) (h7824 : Safe .white (position 0xc0060600000000700560004000000010000 .white)) (h7825 : Safe .white (position 0xc0060670000000000560004000000010000 .white)) (h7826 : Safe .white (position 0x7c0060600000000000560004000000010000 .white)) : Safe .white (position 0xc0060607000000000560004000000010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(2,2),none⟩,some (position 0xc0060600000000007560004000000010000 .white)⟩, ⟨⟨(3,3),(4,2),none⟩,some (position 0xc0060600000000700560004000000010000 .white)⟩, ⟨⟨(3,3),(4,3),none⟩,some (position 0xc0060670000000000560004000000010000 .white)⟩, ⟨⟨(3,3),(3,4),none⟩,some (position 0x7c0060600000000000560004000000010000 .white)⟩]) (by decide) (.cons h7823 (.cons h7824 (.cons h7825 (.cons h7826 .nil))))

theorem step7828 (h7827 : Safe .white (position 0xc0060607000000000560004000000010000 .black)) : Safe .white (position 0xc0060607000000000060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0xc0060607000000000560004000000010000 .black)⟩]) (by decide) (.cons h7827 .nil)

theorem step7829  : Safe .white (position 0x60600c00000007060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7830 (h7819 : Safe .white (position 0xc0060600000000000060004507000010000 .white)) (h7822 : Safe .white (position 0xc0060600000000000060004570000010000 .white)) (h7828 : Safe .white (position 0xc0060607000000000060004500000010000 .white)) (h7829 : Safe .white (position 0x60600c00000007060004500000010000 .white)) : Safe .white (position 0xc0060600000000007060004500000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0xc0060600000000000060004507000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0xc0060600000000000060004570000010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0xc0060607000000000060004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60600c00000007060004500000010000 .white)⟩]) (by decide) (.cons h7819 (.cons h7822 (.cons h7828 (.cons h7829 .nil))))

theorem step7831 (h7830 : Safe .white (position 0xc0060600000000007060004500000010000 .black)) : Safe .white (position 0xc0060600000005007060004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0060600000000007060004500000010000 .black)⟩]) (by decide) (.cons h7830 .nil)

theorem step7832  : Safe .white (position 0x60600c00005006060004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7833 (h7786 : Safe .white (position 0xc0060600000005006060004000000010070 .white)) (h7789 : Safe .white (position 0xc0060600000005006060004000000010700 .white)) (h7805 : Safe .white (position 0xc0060600000005006060004007000010000 .white)) (h7811 : Safe .white (position 0xc0060600000005006760004000000010000 .white)) (h7831 : Safe .white (position 0xc0060600000005007060004000000010000 .white)) (h7832 : Safe .white (position 0x60600c00005006060004070000010000 .white)) : Safe .white (position 0xc0060600000005006060004070000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0xc0060600000005006060004000000010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0xc0060600000005006060004000000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0xc0060600000005006060004007000010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0xc0060600000005006760004000000010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0xc0060600000005007060004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60600c00005006060004070000010000 .white)⟩]) (by decide) (.cons h7786 (.cons h7789 (.cons h7805 (.cons h7811 (.cons h7831 (.cons h7832 .nil))))))

theorem step7834 (h7833 : Safe .white (position 0xc0060600000005006060004070000010000 .black)) : Safe .white (position 0xc0060600000000006060004070005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(5,2),none⟩,some (position 0xc0060600000005006060004070000010000 .black)⟩]) (by decide) (.cons h7833 .nil)

theorem step7835  : Safe .white (position 0xc0060600000000000560004000000010070 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7836  : Safe .white (position 0xc0060600000000000560004000700010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7837  : Safe .white (position 0xc0060600000000000560004007000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7838 (h7835 : Safe .white (position 0xc0060600000000000560004000000010070 .white)) (h7836 : Safe .white (position 0xc0060600000000000560004000700010000 .white)) (h7837 : Safe .white (position 0xc0060600000000000560004007000010000 .white)) : Safe .white (position 0xc0060600000000000560004000000010007 .black) :=
  node_sound (es := [⟨⟨(0,0),(1,0),none⟩,some (position 0xc0060600000000000560004000000010070 .white)⟩, ⟨⟨(0,0),(0,1),none⟩,some (position 0xc0060600000000000560004000700010000 .white)⟩, ⟨⟨(0,0),(1,1),none⟩,some (position 0xc0060600000000000560004007000010000 .white)⟩]) (by decide) (.cons h7835 (.cons h7836 (.cons h7837 .nil)))

theorem step7839 (h7838 : Safe .white (position 0xc0060600000000000560004000000010007 .black)) : Safe .white (position 0xc0060600000000000060004500000010007 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0xc0060600000000000560004000000010007 .black)⟩]) (by decide) (.cons h7838 .nil)

theorem step7840  : Safe .white (position 0xc0060600000000000560004070000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7841 (h7835 : Safe .white (position 0xc0060600000000000560004000000010070 .white)) (h7837 : Safe .white (position 0xc0060600000000000560004007000010000 .white)) (h7840 : Safe .white (position 0xc0060600000000000560004070000010000 .white)) : Safe .white (position 0xc0060600000000000560004000000010700 .black) :=
  node_sound (es := [⟨⟨(2,0),(1,0),none⟩,some (position 0xc0060600000000000560004000000010070 .white)⟩, ⟨⟨(2,0),(1,1),none⟩,some (position 0xc0060600000000000560004007000010000 .white)⟩, ⟨⟨(2,0),(2,1),none⟩,some (position 0xc0060600000000000560004070000010000 .white)⟩]) (by decide) (.cons h7835 (.cons h7837 (.cons h7840 .nil)))

theorem step7842 (h7841 : Safe .white (position 0xc0060600000000000560004000000010700 .black)) : Safe .white (position 0xc0060600000000000060004500000010700 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0xc0060600000000000560004000000010700 .black)⟩]) (by decide) (.cons h7841 .nil)

theorem step7843  : Safe .white (position 0x60650c00000000060004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7844 (h7812 : Safe .white (position 0xc0060650000000000060004000000010007 .white)) (h7813 : Safe .white (position 0xc0060650000000000060004000000010070 .white)) (h7797 : Safe .white (position 0xc0060650000000000060004007000010000 .white)) (h7816 : Safe .white (position 0xc0060650000000000070004000000010000 .white)) (h7799 : Safe .white (position 0xc0060650000000000760004000000010000 .white)) (h7843 : Safe .white (position 0x60650c00000000060004000700010000 .white)) : Safe .white (position 0xc0060650000000000060004000700010000 .black) :=
  node_sound (es := [⟨⟨(0,1),(0,0),none⟩,some (position 0xc0060650000000000060004000000010007 .white)⟩, ⟨⟨(0,1),(1,0),none⟩,some (position 0xc0060650000000000060004000000010070 .white)⟩, ⟨⟨(0,1),(1,1),none⟩,some (position 0xc0060650000000000060004007000010000 .white)⟩, ⟨⟨(0,1),(0,2),none⟩,some (position 0xc0060650000000000070004000000010000 .white)⟩, ⟨⟨(0,1),(1,2),none⟩,some (position 0xc0060650000000000760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60650c00000000060004000700010000 .white)⟩]) (by decide) (.cons h7812 (.cons h7813 (.cons h7797 (.cons h7816 (.cons h7799 (.cons h7843 .nil))))))

theorem step7845 (h7844 : Safe .white (position 0xc0060650000000000060004000700010000 .black)) : Safe .white (position 0xc0060600000000000060004500700010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0xc0060650000000000060004000700010000 .black)⟩]) (by decide) (.cons h7844 .nil)

theorem step7846  : Safe .white (position 0xc0060650000000000000004000700010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7847  : Safe .white (position 0xc0060650000000000000004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7848  : Safe .white (position 0xc0060650000000000700004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7849  : Safe .white (position 0xc0060650007000000000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7850  : Safe .white (position 0xc0060650070000000000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7851  : Safe .white (position 0x60650c00000000070004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7852 (h7846 : Safe .white (position 0xc0060650000000000000004000700010000 .white)) (h7847 : Safe .white (position 0xc0060650000000000000004007000010000 .white)) (h7848 : Safe .white (position 0xc0060650000000000700004000000010000 .white)) (h7849 : Safe .white (position 0xc0060650007000000000004000000010000 .white)) (h7850 : Safe .white (position 0xc0060650070000000000004000000010000 .white)) (h7851 : Safe .white (position 0x60650c00000000070004000000010000 .white)) : Safe .white (position 0xc0060650000000000070004000000010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0xc0060650000000000000004000700010000 .white)⟩, ⟨⟨(0,2),(1,1),none⟩,some (position 0xc0060650000000000000004007000010000 .white)⟩, ⟨⟨(0,2),(1,2),none⟩,some (position 0xc0060650000000000700004000000010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0xc0060650007000000000004000000010000 .white)⟩, ⟨⟨(0,2),(1,3),none⟩,some (position 0xc0060650070000000000004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60650c00000000070004000000010000 .white)⟩]) (by decide) (.cons h7846 (.cons h7847 (.cons h7848 (.cons h7849 (.cons h7850 (.cons h7851 .nil))))))

theorem step7853 (h7852 : Safe .white (position 0xc0060650000000000070004000000010000 .black)) : Safe .white (position 0xc0060600000000000070004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0xc0060650000000000070004000000010000 .black)⟩]) (by decide) (.cons h7852 .nil)

theorem step7854  : Safe .white (position 0x60600c00000000060004507000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7855 (h7839 : Safe .white (position 0xc0060600000000000060004500000010007 .white)) (h7842 : Safe .white (position 0xc0060600000000000060004500000010700 .white)) (h7845 : Safe .white (position 0xc0060600000000000060004500700010000 .white)) (h7822 : Safe .white (position 0xc0060600000000000060004570000010000 .white)) (h7853 : Safe .white (position 0xc0060600000000000070004500000010000 .white)) (h7802 : Safe .white (position 0xc0060600000000007060004500000010000 .white)) (h7854 : Safe .white (position 0x60600c00000000060004507000010000 .white)) : Safe .white (position 0xc0060600000000000060004507000010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0xc0060600000000000060004500000010007 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0xc0060600000000000060004500000010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0xc0060600000000000060004500700010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0xc0060600000000000060004570000010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0xc0060600000000000070004500000010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0xc0060600000000007060004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60600c00000000060004507000010000 .white)⟩]) (by decide) (.cons h7839 (.cons h7842 (.cons h7845 (.cons h7822 (.cons h7853 (.cons h7802 (.cons h7854 .nil)))))))

theorem step7856 (h7855 : Safe .white (position 0xc0060600000000000060004507000010000 .black)) : Safe .white (position 0xc0060600000005000060004007000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0060600000000000060004507000010000 .black)⟩]) (by decide) (.cons h7855 .nil)

theorem step7857  : Safe .white (position 0x60600c00000000060004570000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7858 (h7842 : Safe .white (position 0xc0060600000000000060004500000010700 .white)) (h7819 : Safe .white (position 0xc0060600000000000060004507000010000 .white)) (h7802 : Safe .white (position 0xc0060600000000007060004500000010000 .white)) (h7857 : Safe .white (position 0x60600c00000000060004570000010000 .white)) : Safe .white (position 0xc0060600000000000060004570000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(2,0),none⟩,some (position 0xc0060600000000000060004500000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0xc0060600000000000060004507000010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0xc0060600000000007060004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60600c00000000060004570000010000 .white)⟩]) (by decide) (.cons h7842 (.cons h7819 (.cons h7802 (.cons h7857 .nil))))

theorem step7859 (h7858 : Safe .white (position 0xc0060600000000000060004570000010000 .black)) : Safe .white (position 0xc0060600000005000060004070000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0060600000000000060004570000010000 .black)⟩]) (by decide) (.cons h7858 .nil)

end ChessEarlierStrategy
