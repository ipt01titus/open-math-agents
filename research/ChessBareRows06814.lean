import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step6814 (h6813 : Safe .white (position 0x4000050c60670606000000000000000000010000 .black)) : Safe .white (position 0x40000c0c60670606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x4000050c60670606000000000000000000010000 .black)⟩]) (by decide) (.cons h6813 .nil)

theorem step6815  : Safe .white (position 0x40000c0060000606000070500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6816  : Safe .white (position 0x40000c0060070606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6817 (h6815 : Safe .white (position 0x40000c0060000606000070500000000000010000 .white)) (h6816 : Safe .white (position 0x40000c0060070606000000500000000000010000 .white)) (h6759 : Safe .white (position 0x40000c0060700606000000500000000000010000 .white)) : Safe .white (position 0x40000c0060000606000700500000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x40000c0060000606000070500000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x40000c0060070606000000500000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x40000c0060700606000000500000000000010000 .white)⟩]) (by decide) (.cons h6815 (.cons h6816 (.cons h6759 .nil)))

theorem step6818 (h6817 : Safe .white (position 0x40000c0060000606000700500000000000010000 .black)) : Safe .white (position 0x40000c0560000606000700000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060000606000700500000000000010000 .black)⟩]) (by decide) (.cons h6817 .nil)

theorem step6819  : Safe .white (position 0x40000c0060000606000000500700000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6820  : Safe .white (position 0x40000c0060000606000000507000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6821  : Safe .white (position 0x40000c0060000606700000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6822  : Safe .white (position 0x40000c0070000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6823 (h6819 : Safe .white (position 0x40000c0060000606000000500700000000010000 .white)) (h6820 : Safe .white (position 0x40000c0060000606000000507000000000010000 .white)) (h6821 : Safe .white (position 0x40000c0060000606700000500000000000010000 .white)) (h6759 : Safe .white (position 0x40000c0060700606000000500000000000010000 .white)) (h6822 : Safe .white (position 0x40000c0070000606000000500000000000010000 .white)) : Safe .white (position 0x40000c0060000606070000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x40000c0060000606000000500700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x40000c0060000606000000507000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x40000c0060000606700000500000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x40000c0060700606000000500000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x40000c0070000606000000500000000000010000 .white)⟩]) (by decide) (.cons h6819 (.cons h6820 (.cons h6821 (.cons h6759 (.cons h6822 .nil)))))

theorem step6824 (h6823 : Safe .white (position 0x40000c0060000606070000500000000000010000 .black)) : Safe .white (position 0x40000c0560000606070000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060000606070000500000000000010000 .black)⟩]) (by decide) (.cons h6823 .nil)

theorem step6825  : Safe .white (position 0x40000c0060000606000700500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6826  : Safe .white (position 0x40070c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6827  : Safe .white (position 0x40700c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6828 (h6815 : Safe .white (position 0x40000c0060000606000070500000000000010000 .white)) (h6825 : Safe .white (position 0x40000c0060000606000700500000000000010000 .white)) (h6759 : Safe .white (position 0x40000c0060700606000000500000000000010000 .white)) (h6826 : Safe .white (position 0x40070c0060000606000000500000000000010000 .white)) (h6827 : Safe .white (position 0x40700c0060000606000000500000000000010000 .white)) : Safe .white (position 0x40000c0060070606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000c0060000606000070500000000000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0060000606000700500000000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x40000c0060700606000000500000000000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x40070c0060000606000000500000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0060000606000000500000000000010000 .white)⟩]) (by decide) (.cons h6815 (.cons h6825 (.cons h6759 (.cons h6826 (.cons h6827 .nil)))))

theorem step6829 (h6828 : Safe .white (position 0x40000c0060070606000000500000000000010000 .black)) : Safe .white (position 0x40000c0560070606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060070606000000500000000000010000 .black)⟩]) (by decide) (.cons h6828 .nil)

theorem step6830  : Safe .white (position 0x700040000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6831  : Safe .white (position 0x7000040000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6832  : Safe .white (position 0x70000040000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6833 (h6816 : Safe .white (position 0x40000c0060070606000000500000000000010000 .white)) (h6759 : Safe .white (position 0x40000c0060700606000000500000000000010000 .white)) (h6827 : Safe .white (position 0x40700c0060000606000000500000000000010000 .white)) (h6830 : Safe .white (position 0x700040000c0060000606000000500000000000010000 .white)) (h6831 : Safe .white (position 0x7000040000c0060000606000000500000000000010000 .white)) (h6832 : Safe .white (position 0x70000040000c0060000606000000500000000000010000 .white)) : Safe .white (position 0x40070c0060000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x40000c0060070606000000500000000000010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x40000c0060700606000000500000000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x40700c0060000606000000500000000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x700040000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x7000040000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x70000040000c0060000606000000500000000000010000 .white)⟩]) (by decide) (.cons h6816 (.cons h6759 (.cons h6827 (.cons h6830 (.cons h6831 (.cons h6832 .nil))))))

theorem step6834 (h6833 : Safe .white (position 0x40070c0060000606000000500000000000010000 .black)) : Safe .white (position 0x40070c0560000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40070c0060000606000000500000000000010000 .black)⟩]) (by decide) (.cons h6833 .nil)

theorem step6835 (h6816 : Safe .white (position 0x40000c0060070606000000500000000000010000 .white)) (h6759 : Safe .white (position 0x40000c0060700606000000500000000000010000 .white)) (h6826 : Safe .white (position 0x40070c0060000606000000500000000000010000 .white)) (h6831 : Safe .white (position 0x7000040000c0060000606000000500000000000010000 .white)) (h6832 : Safe .white (position 0x70000040000c0060000606000000500000000000010000 .white)) : Safe .white (position 0x40700c0060000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x40000c0060070606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x40000c0060700606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x40070c0060000606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000040000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000040000c0060000606000000500000000000010000 .white)⟩]) (by decide) (.cons h6816 (.cons h6759 (.cons h6826 (.cons h6831 (.cons h6832 .nil)))))

theorem step6836 (h6835 : Safe .white (position 0x40700c0060000606000000500000000000010000 .black)) : Safe .white (position 0x40700c0560000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40700c0060000606000000500000000000010000 .black)⟩]) (by decide) (.cons h6835 .nil)

theorem step6837 (h6818 : Safe .white (position 0x40000c0560000606000700000000000000010000 .white)) (h6824 : Safe .white (position 0x40000c0560000606070000000000000000010000 .white)) (h6829 : Safe .white (position 0x40000c0560070606000000000000000000010000 .white)) (h6834 : Safe .white (position 0x40070c0560000606000000000000000000010000 .white)) (h6836 : Safe .white (position 0x40700c0560000606000000000000000000010000 .white)) : Safe .white (position 0x40000c0560700606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x40000c0560000606000700000000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x40000c0560000606070000000000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x40000c0560070606000000000000000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x40070c0560000606000000000000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x40700c0560000606000000000000000000010000 .white)⟩]) (by decide) (.cons h6818 (.cons h6824 (.cons h6829 (.cons h6834 (.cons h6836 .nil)))))

theorem step6838 (h6837 : Safe .white (position 0x40000c0560700606000000000000000000010000 .black)) : Safe .white (position 0x40000c0c60700606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0560700606000000000000000000010000 .black)⟩]) (by decide) (.cons h6837 .nil)

theorem step6839 (h6801 : Safe .white (position 0x40000c0c60600606000070500000000000010000 .white)) (h6814 : Safe .white (position 0x40000c0c60670606000000500000000000010000 .white)) (h6838 : Safe .white (position 0x40000c0c60700606000000500000000000010000 .white)) : Safe .white (position 0x40000c0c60600606000700500000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x40000c0c60600606000070500000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x40000c0c60670606000000500000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x40000c0c60700606000000500000000000010000 .white)⟩]) (by decide) (.cons h6801 (.cons h6814 (.cons h6838 .nil)))

theorem step6840 (h6839 : Safe .white (position 0x40000c0c60600606000700500000000000010000 .black)) : Safe .white (position 0xc0000c0c60600606000700500004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x40000c0c60600606000700500000000000010000 .black)⟩]) (by decide) (.cons h6839 .nil)

theorem step6841 (h6730 : Safe .white (position 0x40000c0060600606000007500000000000010000 .white)) (h6758 : Safe .white (position 0x40000c0060600606000070500000000000010000 .white)) (h6731 : Safe .white (position 0x40000c0060600606000700500000000000010000 .white)) (h6732 : Safe .white (position 0x40000c0060600706000000500000000000010000 .white)) (h6733 : Safe .white (position 0x40000c0060670606000000500000000000010000 .white)) : Safe .white (position 0x40000c0060607606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(2,2),none⟩,some (position 0x40000c0060600606000007500000000000010000 .white)⟩, ⟨⟨(3,3),(3,2),none⟩,some (position 0x40000c0060600606000070500000000000010000 .white)⟩, ⟨⟨(3,3),(4,2),none⟩,some (position 0x40000c0060600606000700500000000000010000 .white)⟩, ⟨⟨(3,3),(2,3),none⟩,some (position 0x40000c0060600706000000500000000000010000 .white)⟩, ⟨⟨(3,3),(4,3),none⟩,some (position 0x40000c0060670606000000500000000000010000 .white)⟩]) (by decide) (.cons h6730 (.cons h6758 (.cons h6731 (.cons h6732 (.cons h6733 .nil)))))

theorem step6842 (h6841 : Safe .white (position 0x40000c0060607606000000500000000000010000 .black)) : Safe .white (position 0x40000c0560607606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060607606000000500000000000010000 .black)⟩]) (by decide) (.cons h6841 .nil)

theorem step6843  : Safe .white (position 0x40000c0060000606070000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6844 (h6825 : Safe .white (position 0x40000c0060000606000700500000000000010000 .white)) (h6843 : Safe .white (position 0x40000c0060000606070000500000000000010000 .white)) (h6816 : Safe .white (position 0x40000c0060070606000000500000000000010000 .white)) (h6826 : Safe .white (position 0x40070c0060000606000000500000000000010000 .white)) (h6827 : Safe .white (position 0x40700c0060000606000000500000000000010000 .white)) : Safe .white (position 0x40000c0060700606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x40000c0060000606000700500000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x40000c0060000606070000500000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x40000c0060070606000000500000000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x40070c0060000606000000500000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x40700c0060000606000000500000000000010000 .white)⟩]) (by decide) (.cons h6825 (.cons h6843 (.cons h6816 (.cons h6826 (.cons h6827 .nil)))))

theorem step6845 (h6844 : Safe .white (position 0x40000c0060700606000000500000000000010000 .black)) : Safe .white (position 0x40000c0560700606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060700606000000500000000000010000 .black)⟩]) (by decide) (.cons h6844 .nil)

theorem step6846 (h6735 : Safe .white (position 0x40000c0560600606000070000000000000010000 .white)) (h6842 : Safe .white (position 0x40000c0560607606000000000000000000010000 .white)) (h6764 : Safe .white (position 0x40000c0560670606000000000000000000010000 .white)) (h6845 : Safe .white (position 0x40000c0560700606000000000000000000010000 .white)) : Safe .white (position 0x40000c0560600606000700000000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x40000c0560600606000070000000000000010000 .white)⟩, ⟨⟨(4,2),(3,3),none⟩,some (position 0x40000c0560607606000000000000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x40000c0560670606000000000000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x40000c0560700606000000000000000000010000 .white)⟩]) (by decide) (.cons h6735 (.cons h6842 (.cons h6764 (.cons h6845 .nil))))

theorem step6847 (h6846 : Safe .white (position 0x40000c0560600606000700000000000000010000 .black)) : Safe .white (position 0x40000c0c60600606000700500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0560600606000700000000000000010000 .black)⟩]) (by decide) (.cons h6846 .nil)

theorem step6848  : Safe .white (position 0x700040000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6849  : Safe .white (position 0x70000040000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6850  : Safe .white (position 0x70000000000040000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6851  : Safe .white (position 0x700000000000040000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6852 (h6762 : Safe .white (position 0x40700c0060600606000000500000000000010000 .white)) (h6848 : Safe .white (position 0x700040000c0060600606000000500000000000010000 .white)) (h6849 : Safe .white (position 0x70000040000c0060600606000000500000000000010000 .white)) (h6850 : Safe .white (position 0x70000000000040000c0060600606000000500000000000010000 .white)) (h6851 : Safe .white (position 0x700000000000040000c0060600606000000500000000000010000 .white)) : Safe .white (position 0x7000040000c0060600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(5,4),none⟩,some (position 0x40700c0060600606000000500000000000010000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x700040000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x70000040000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x70000000000040000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x700000000000040000c0060600606000000500000000000010000 .white)⟩]) (by decide) (.cons h6762 (.cons h6848 (.cons h6849 (.cons h6850 (.cons h6851 .nil)))))

theorem step6853 (h6852 : Safe .white (position 0x7000040000c0060600606000000500000000000010000 .black)) : Safe .white (position 0x7000040000c0560600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x7000040000c0060600606000000500000000000010000 .black)⟩]) (by decide) (.cons h6852 .nil)

theorem step6854  : Safe .white (position 0x7000040000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6855  : Safe .white (position 0x70000000000000040000c0060600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6856 (h6762 : Safe .white (position 0x40700c0060600606000000500000000000010000 .white)) (h6854 : Safe .white (position 0x7000040000c0060600606000000500000000000010000 .white)) (h6851 : Safe .white (position 0x700000000000040000c0060600606000000500000000000010000 .white)) (h6855 : Safe .white (position 0x70000000000000040000c0060600606000000500000000000010000 .white)) : Safe .white (position 0x70000040000c0060600606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(5,4),none⟩,some (position 0x40700c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x7000040000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x700000000000040000c0060600606000000500000000000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x70000000000000040000c0060600606000000500000000000010000 .white)⟩]) (by decide) (.cons h6762 (.cons h6854 (.cons h6851 (.cons h6855 .nil))))

theorem step6857 (h6856 : Safe .white (position 0x70000040000c0060600606000000500000000000010000 .black)) : Safe .white (position 0x70000040000c0560600606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x70000040000c0060600606000000500000000000010000 .black)⟩]) (by decide) (.cons h6856 .nil)

theorem step6858 (h6764 : Safe .white (position 0x40000c0560670606000000000000000000010000 .white)) (h6845 : Safe .white (position 0x40000c0560700606000000000000000000010000 .white)) (h6853 : Safe .white (position 0x7000040000c0560600606000000000000000000010000 .white)) (h6857 : Safe .white (position 0x70000040000c0560600606000000000000000000010000 .white)) : Safe .white (position 0x40700c0560600606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x40000c0560670606000000000000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x40000c0560700606000000000000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000040000c0560600606000000000000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000040000c0560600606000000000000000000010000 .white)⟩]) (by decide) (.cons h6764 (.cons h6845 (.cons h6853 (.cons h6857 .nil))))

theorem step6859 (h6858 : Safe .white (position 0x40700c0560600606000000000000000000010000 .black)) : Safe .white (position 0x40700c0c60600606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40700c0560600606000000000000000000010000 .black)⟩]) (by decide) (.cons h6858 .nil)

theorem step6860 (h6801 : Safe .white (position 0x40000c0c60600606000070500000000000010000 .white)) (h6847 : Safe .white (position 0x40000c0c60600606000700500000000000010000 .white)) (h6838 : Safe .white (position 0x40000c0c60700606000000500000000000010000 .white)) (h6859 : Safe .white (position 0x40700c0c60600606000000500000000000010000 .white)) : Safe .white (position 0x40000c0c60670606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000c0c60600606000070500000000000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0c60600606000700500000000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x40000c0c60700606000000500000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0c60600606000000500000000000010000 .white)⟩]) (by decide) (.cons h6801 (.cons h6847 (.cons h6838 (.cons h6859 .nil))))

theorem step6861 (h6860 : Safe .white (position 0x40000c0c60670606000000500000000000010000 .black)) : Safe .white (position 0xc0000c0c60670606000000500004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x40000c0c60670606000000500000000000010000 .black)⟩]) (by decide) (.cons h6860 .nil)

theorem step6862 (h6768 : Safe .white (position 0xc0000c0c60600606000007500004000000010000 .white)) (h6840 : Safe .white (position 0xc0000c0c60600606000700500004000000010000 .white)) (h6861 : Safe .white (position 0xc0000c0c60670606000000500004000000010000 .white)) : Safe .white (position 0xc0000c0c60607606000000500004000000010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(2,2),none⟩,some (position 0xc0000c0c60600606000007500004000000010000 .white)⟩, ⟨⟨(3,3),(4,2),none⟩,some (position 0xc0000c0c60600606000700500004000000010000 .white)⟩, ⟨⟨(3,3),(4,3),none⟩,some (position 0xc0000c0c60670606000000500004000000010000 .white)⟩]) (by decide) (.cons h6768 (.cons h6840 (.cons h6861 .nil)))

theorem step6863 (h6862 : Safe .white (position 0xc0000c0c60607606000000500004000000010000 .black)) : Safe .white (position 0xc0000c0c60607606000000000004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0xc0000c0c60607606000000500004000000010000 .black)⟩]) (by decide) (.cons h6862 .nil)

theorem step6864  : Safe .white (position 0x50000000004000000c60000606000000000000000000010070 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6865  : Safe .white (position 0x50000000004000000c60000606000000000000000000010700 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6866  : Safe .white (position 0x50000000004000000c60000606000000000000007000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6867  : Safe .white (position 0x50000000004000000c60000606000000700000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6868  : Safe .white (position 0x50000000004000000c60000606000007000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6869  : Safe .white (position 0x50000000004000000c60000606000070000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6870 (h6864 : Safe .white (position 0x50000000004000000c60000606000000000000000000010070 .white)) (h6865 : Safe .white (position 0x50000000004000000c60000606000000000000000000010700 .white)) (h6866 : Safe .white (position 0x50000000004000000c60000606000000000000007000010000 .white)) (h6867 : Safe .white (position 0x50000000004000000c60000606000000700000000000010000 .white)) (h6868 : Safe .white (position 0x50000000004000000c60000606000007000000000000010000 .white)) (h6869 : Safe .white (position 0x50000000004000000c60000606000070000000000000010000 .white)) : Safe .white (position 0x50000000004000000c60000606000000000000070000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x50000000004000000c60000606000000000000000000010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x50000000004000000c60000606000000000000000000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x50000000004000000c60000606000000000000007000010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x50000000004000000c60000606000000700000000000010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0x50000000004000000c60000606000007000000000000010000 .white)⟩, ⟨⟨(2,1),(3,2),none⟩,some (position 0x50000000004000000c60000606000070000000000000010000 .white)⟩]) (by decide) (.cons h6864 (.cons h6865 (.cons h6866 (.cons h6867 (.cons h6868 (.cons h6869 .nil))))))

theorem step6871 (h6870 : Safe .white (position 0x50000000004000000c60000606000000000000070000010000 .black)) : Safe .white (position 0x4000050c60000606000000000000070000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,6),none⟩,some (position 0x50000000004000000c60000606000000000000070000010000 .black)⟩]) (by decide) (.cons h6870 .nil)

theorem step6872  : Safe .white (position 0x50000000004000000c60000606000000000000070000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6873  : Safe .white (position 0x50000000004000000c60000676000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6874  : Safe .white (position 0x50000000004000000c60000706000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6875  : Safe .white (position 0x50000000004000000c60007606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6876 (h6866 : Safe .white (position 0x50000000004000000c60000606000000000000007000010000 .white)) (h6872 : Safe .white (position 0x50000000004000000c60000606000000000000070000010000 .white)) (h6867 : Safe .white (position 0x50000000004000000c60000606000000700000000000010000 .white)) (h6869 : Safe .white (position 0x50000000004000000c60000606000070000000000000010000 .white)) (h6873 : Safe .white (position 0x50000000004000000c60000676000000000000000000010000 .white)) (h6874 : Safe .white (position 0x50000000004000000c60000706000000000000000000010000 .white)) (h6875 : Safe .white (position 0x50000000004000000c60007606000000000000000000010000 .white)) : Safe .white (position 0x50000000004000000c60000606000007000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x50000000004000000c60000606000000000000007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x50000000004000000c60000606000000000000070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x50000000004000000c60000606000000700000000000010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x50000000004000000c60000606000070000000000000010000 .white)⟩, ⟨⟨(2,2),(1,3),none⟩,some (position 0x50000000004000000c60000676000000000000000000010000 .white)⟩, ⟨⟨(2,2),(2,3),none⟩,some (position 0x50000000004000000c60000706000000000000000000010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0x50000000004000000c60007606000000000000000000010000 .white)⟩]) (by decide) (.cons h6866 (.cons h6872 (.cons h6867 (.cons h6869 (.cons h6873 (.cons h6874 (.cons h6875 .nil)))))))

theorem step6877 (h6876 : Safe .white (position 0x50000000004000000c60000606000007000000000000010000 .black)) : Safe .white (position 0x4000050c60000606000007000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,6),none⟩,some (position 0x50000000004000000c60000606000007000000000000010000 .black)⟩]) (by decide) (.cons h6876 .nil)

theorem step6878  : Safe .white (position 0x4000000c60000606000070500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6879 (h6878 : Safe .white (position 0x4000000c60000606000070500000000000010000 .white)) (h6804 : Safe .white (position 0x4000000c60070606000000500000000000010000 .white)) (h6785 : Safe .white (position 0x4000000c60700606000000500000000000010000 .white)) : Safe .white (position 0x4000000c60000606000700500000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x4000000c60000606000070500000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x4000000c60070606000000500000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x4000000c60700606000000500000000000010000 .white)⟩]) (by decide) (.cons h6878 (.cons h6804 (.cons h6785 .nil)))

theorem step6880 (h6879 : Safe .white (position 0x4000000c60000606000700500000000000010000 .black)) : Safe .white (position 0x4000050c60000606000700000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4000000c60000606000700500000000000010000 .black)⟩]) (by decide) (.cons h6879 .nil)

theorem step6881  : Safe .white (position 0x50000000004000000c60000006000000700000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6882  : Safe .white (position 0x50000000004000000c60000006000007000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6883  : Safe .white (position 0x50000000004000000c60000006000070000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6884  : Safe .white (position 0x50000000004000000c60000076000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6885  : Safe .white (position 0x50000000004000000c60007006000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6886  : Safe .white (position 0x50000000004000700c60000006000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6887 (h6881 : Safe .white (position 0x50000000004000000c60000006000000700000000000010000 .white)) (h6882 : Safe .white (position 0x50000000004000000c60000006000007000000000000010000 .white)) (h6883 : Safe .white (position 0x50000000004000000c60000006000070000000000000010000 .white)) (h6884 : Safe .white (position 0x50000000004000000c60000076000000000000000000010000 .white)) (h6885 : Safe .white (position 0x50000000004000000c60007006000000000000000000010000 .white)) (h6886 : Safe .white (position 0x50000000004000700c60000006000000000000000000010000 .white)) : Safe .white (position 0x50000000004000000c60000706000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,3),(1,2),none⟩,some (position 0x50000000004000000c60000006000000700000000000010000 .white)⟩, ⟨⟨(2,3),(2,2),none⟩,some (position 0x50000000004000000c60000006000007000000000000010000 .white)⟩, ⟨⟨(2,3),(3,2),none⟩,some (position 0x50000000004000000c60000006000070000000000000010000 .white)⟩, ⟨⟨(2,3),(1,3),none⟩,some (position 0x50000000004000000c60000076000000000000000000010000 .white)⟩, ⟨⟨(2,3),(3,3),none⟩,some (position 0x50000000004000000c60007006000000000000000000010000 .white)⟩, ⟨⟨(2,3),(3,4),none⟩,some (position 0x50000000004000700c60000006000000000000000000010000 .white)⟩]) (by decide) (.cons h6881 (.cons h6882 (.cons h6883 (.cons h6884 (.cons h6885 (.cons h6886 .nil))))))

theorem step6888 (h6887 : Safe .white (position 0x50000000004000000c60000706000000000000000000010000 .black)) : Safe .white (position 0x4000050c60000706000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,6),none⟩,some (position 0x50000000004000000c60000706000000000000000000010000 .black)⟩]) (by decide) (.cons h6887 .nil)

theorem step6889  : Safe .white (position 0x4000000c60000606000007500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6890  : Safe .white (position 0x4000000c60000706000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6891 (h6889 : Safe .white (position 0x4000000c60000606000007500000000000010000 .white)) (h6878 : Safe .white (position 0x4000000c60000606000070500000000000010000 .white)) (h6802 : Safe .white (position 0x4000000c60000606000700500000000000010000 .white)) (h6890 : Safe .white (position 0x4000000c60000706000000500000000000010000 .white)) (h6804 : Safe .white (position 0x4000000c60070606000000500000000000010000 .white)) (h6805 : Safe .white (position 0x4007000c60000606000000500000000000010000 .white)) : Safe .white (position 0x4000000c60007606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(2,2),none⟩,some (position 0x4000000c60000606000007500000000000010000 .white)⟩, ⟨⟨(3,3),(3,2),none⟩,some (position 0x4000000c60000606000070500000000000010000 .white)⟩, ⟨⟨(3,3),(4,2),none⟩,some (position 0x4000000c60000606000700500000000000010000 .white)⟩, ⟨⟨(3,3),(2,3),none⟩,some (position 0x4000000c60000706000000500000000000010000 .white)⟩, ⟨⟨(3,3),(4,3),none⟩,some (position 0x4000000c60070606000000500000000000010000 .white)⟩, ⟨⟨(3,3),(4,4),none⟩,some (position 0x4007000c60000606000000500000000000010000 .white)⟩]) (by decide) (.cons h6889 (.cons h6878 (.cons h6802 (.cons h6890 (.cons h6804 (.cons h6805 .nil))))))

theorem step6892 (h6891 : Safe .white (position 0x4000000c60007606000000500000000000010000 .black)) : Safe .white (position 0x4000050c60007606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4000000c60007606000000500000000000010000 .black)⟩]) (by decide) (.cons h6891 .nil)

theorem step6893 (h6871 : Safe .white (position 0x4000050c60000606000000000000070000010000 .white)) (h6877 : Safe .white (position 0x4000050c60000606000007000000000000010000 .white)) (h6880 : Safe .white (position 0x4000050c60000606000700000000000000010000 .white)) (h6888 : Safe .white (position 0x4000050c60000706000000000000000000010000 .white)) (h6892 : Safe .white (position 0x4000050c60007606000000000000000000010000 .white)) : Safe .white (position 0x4000050c60000606000070000000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x4000050c60000606000000000000070000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x4000050c60000606000007000000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x4000050c60000606000700000000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x4000050c60000706000000000000000000010000 .white)⟩, ⟨⟨(3,2),(3,3),none⟩,some (position 0x4000050c60007606000000000000000000010000 .white)⟩]) (by decide) (.cons h6871 (.cons h6877 (.cons h6880 (.cons h6888 (.cons h6892 .nil)))))

theorem step6894 (h6893 : Safe .white (position 0x4000050c60000606000070000000000000010000 .black)) : Safe .white (position 0x40000c0c60000606000070500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x4000050c60000606000070000000000000010000 .black)⟩]) (by decide) (.cons h6893 .nil)

theorem step6895  : Safe .white (position 0x70004000000c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6896  : Safe .white (position 0x700004000000c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6897  : Safe .white (position 0x7000004000000c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6898 (h6804 : Safe .white (position 0x4000000c60070606000000500000000000010000 .white)) (h6785 : Safe .white (position 0x4000000c60700606000000500000000000010000 .white)) (h6806 : Safe .white (position 0x4070000c60000606000000500000000000010000 .white)) (h6895 : Safe .white (position 0x70004000000c60000606000000500000000000010000 .white)) (h6896 : Safe .white (position 0x700004000000c60000606000000500000000000010000 .white)) (h6897 : Safe .white (position 0x7000004000000c60000606000000500000000000010000 .white)) : Safe .white (position 0x4007000c60000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x4000000c60070606000000500000000000010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x4000000c60700606000000500000000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x4070000c60000606000000500000000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x70004000000c60000606000000500000000000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x700004000000c60000606000000500000000000010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x7000004000000c60000606000000500000000000010000 .white)⟩]) (by decide) (.cons h6804 (.cons h6785 (.cons h6806 (.cons h6895 (.cons h6896 (.cons h6897 .nil))))))

theorem step6899 (h6898 : Safe .white (position 0x4007000c60000606000000500000000000010000 .black)) : Safe .white (position 0x4007050c60000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4007000c60000606000000500000000000010000 .black)⟩]) (by decide) (.cons h6898 .nil)

theorem step6900 (h6804 : Safe .white (position 0x4000000c60070606000000500000000000010000 .white)) (h6785 : Safe .white (position 0x4000000c60700606000000500000000000010000 .white)) (h6805 : Safe .white (position 0x4007000c60000606000000500000000000010000 .white)) (h6896 : Safe .white (position 0x700004000000c60000606000000500000000000010000 .white)) (h6897 : Safe .white (position 0x7000004000000c60000606000000500000000000010000 .white)) : Safe .white (position 0x4070000c60000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x4000000c60070606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x4000000c60700606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x4007000c60000606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700004000000c60000606000000500000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000004000000c60000606000000500000000000010000 .white)⟩]) (by decide) (.cons h6804 (.cons h6785 (.cons h6805 (.cons h6896 (.cons h6897 .nil)))))

theorem step6901 (h6900 : Safe .white (position 0x4070000c60000606000000500000000000010000 .black)) : Safe .white (position 0x4070050c60000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4070000c60000606000000500000000000010000 .black)⟩]) (by decide) (.cons h6900 .nil)

theorem step6902 (h6880 : Safe .white (position 0x4000050c60000606000700000000000000010000 .white)) (h6892 : Safe .white (position 0x4000050c60007606000000000000000000010000 .white)) (h6808 : Safe .white (position 0x4000050c60700606000000000000000000010000 .white)) (h6899 : Safe .white (position 0x4007050c60000606000000000000000000010000 .white)) (h6901 : Safe .white (position 0x4070050c60000606000000000000000000010000 .white)) : Safe .white (position 0x4000050c60070606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x4000050c60000606000700000000000000010000 .white)⟩, ⟨⟨(4,3),(3,3),none⟩,some (position 0x4000050c60007606000000000000000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x4000050c60700606000000000000000000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x4007050c60000606000000000000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x4070050c60000606000000000000000000010000 .white)⟩]) (by decide) (.cons h6880 (.cons h6892 (.cons h6808 (.cons h6899 (.cons h6901 .nil)))))

theorem step6903 (h6902 : Safe .white (position 0x4000050c60070606000000000000000000010000 .black)) : Safe .white (position 0x40000c0c60070606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x4000050c60070606000000000000000000010000 .black)⟩]) (by decide) (.cons h6902 .nil)

theorem step6904 (h6894 : Safe .white (position 0x40000c0c60000606000070500000000000010000 .white)) (h6903 : Safe .white (position 0x40000c0c60070606000000500000000000010000 .white)) (h6838 : Safe .white (position 0x40000c0c60700606000000500000000000010000 .white)) : Safe .white (position 0x40000c0c60000606000700500000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x40000c0c60000606000070500000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x40000c0c60070606000000500000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x40000c0c60700606000000500000000000010000 .white)⟩]) (by decide) (.cons h6894 (.cons h6903 (.cons h6838 .nil)))

theorem step6905 (h6904 : Safe .white (position 0x40000c0c60000606000700500000000000010000 .black)) : Safe .white (position 0x40000c0c60000606000700000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x40000c0c60000606000700500000000000010000 .black)⟩]) (by decide) (.cons h6904 .nil)

theorem step6906  : Safe .white (position 0x40000c0060000606000000500000000070010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6907 (h6906 : Safe .white (position 0x40000c0060000606000000500000000070010000 .white)) (h6819 : Safe .white (position 0x40000c0060000606000000500700000000010000 .white)) (h6820 : Safe .white (position 0x40000c0060000606000000507000000000010000 .white)) : Safe .white (position 0x40000c0060000606000000500000000007010000 .black) :=
  node_sound (es := [⟨⟨(6,0),(7,0),none⟩,some (position 0x40000c0060000606000000500000000070010000 .white)⟩, ⟨⟨(6,0),(6,1),none⟩,some (position 0x40000c0060000606000000500700000000010000 .white)⟩, ⟨⟨(6,0),(7,1),none⟩,some (position 0x40000c0060000606000000507000000000010000 .white)⟩]) (by decide) (.cons h6906 (.cons h6819 (.cons h6820 .nil)))

theorem step6908 (h6907 : Safe .white (position 0x40000c0060000606000000500000000007010000 .black)) : Safe .white (position 0x40000c0560000606000000000000000007010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060000606000000500000000007010000 .black)⟩]) (by decide) (.cons h6907 .nil)

theorem step6909  : Safe .white (position 0x40000c0060000606000000500000000007010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6910 (h6909 : Safe .white (position 0x40000c0060000606000000500000000007010000 .white)) (h6819 : Safe .white (position 0x40000c0060000606000000500700000000010000 .white)) (h6820 : Safe .white (position 0x40000c0060000606000000507000000000010000 .white)) : Safe .white (position 0x40000c0060000606000000500000000070010000 .black) :=
  node_sound (es := [⟨⟨(7,0),(6,0),none⟩,some (position 0x40000c0060000606000000500000000007010000 .white)⟩, ⟨⟨(7,0),(6,1),none⟩,some (position 0x40000c0060000606000000500700000000010000 .white)⟩, ⟨⟨(7,0),(7,1),none⟩,some (position 0x40000c0060000606000000507000000000010000 .white)⟩]) (by decide) (.cons h6909 (.cons h6819 (.cons h6820 .nil)))

theorem step6911 (h6910 : Safe .white (position 0x40000c0060000606000000500000000070010000 .black)) : Safe .white (position 0x40000c0560000606000000000000000070010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060000606000000500000000070010000 .black)⟩]) (by decide) (.cons h6910 .nil)

theorem step6912 (h6909 : Safe .white (position 0x40000c0060000606000000500000000007010000 .white)) (h6906 : Safe .white (position 0x40000c0060000606000000500000000070010000 .white)) (h6819 : Safe .white (position 0x40000c0060000606000000500700000000010000 .white)) (h6843 : Safe .white (position 0x40000c0060000606070000500000000000010000 .white)) (h6821 : Safe .white (position 0x40000c0060000606700000500000000000010000 .white)) : Safe .white (position 0x40000c0060000606000000507000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x40000c0060000606000000500000000007010000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x40000c0060000606000000500000000070010000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x40000c0060000606000000500700000000010000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x40000c0060000606070000500000000000010000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x40000c0060000606700000500000000000010000 .white)⟩]) (by decide) (.cons h6909 (.cons h6906 (.cons h6819 (.cons h6843 (.cons h6821 .nil)))))

theorem step6913 (h6912 : Safe .white (position 0x40000c0060000606000000507000000000010000 .black)) : Safe .white (position 0x40000c0560000606000000007000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060000606000000507000000000010000 .black)⟩]) (by decide) (.cons h6912 .nil)

theorem step6914 (h6819 : Safe .white (position 0x40000c0060000606000000500700000000010000 .white)) (h6820 : Safe .white (position 0x40000c0060000606000000507000000000010000 .white)) (h6843 : Safe .white (position 0x40000c0060000606070000500000000000010000 .white)) (h6822 : Safe .white (position 0x40000c0070000606000000500000000000010000 .white)) : Safe .white (position 0x40000c0060000606700000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x40000c0060000606000000500700000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x40000c0060000606000000507000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0x40000c0060000606070000500000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x40000c0070000606000000500000000000010000 .white)⟩]) (by decide) (.cons h6819 (.cons h6820 (.cons h6843 (.cons h6822 .nil))))

theorem step6915 (h6914 : Safe .white (position 0x40000c0060000606700000500000000000010000 .black)) : Safe .white (position 0x40000c0560000606700000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060000606700000500000000000010000 .black)⟩]) (by decide) (.cons h6914 .nil)

theorem step6916 (h6908 : Safe .white (position 0x40000c0560000606000000000000000007010000 .white)) (h6911 : Safe .white (position 0x40000c0560000606000000000000000070010000 .white)) (h6913 : Safe .white (position 0x40000c0560000606000000007000000000010000 .white)) (h6824 : Safe .white (position 0x40000c0560000606070000000000000000010000 .white)) (h6915 : Safe .white (position 0x40000c0560000606700000000000000000010000 .white)) : Safe .white (position 0x40000c0560000606000000000700000000010000 .black) :=
  node_sound (es := [⟨⟨(6,1),(6,0),none⟩,some (position 0x40000c0560000606000000000000000007010000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x40000c0560000606000000000000000070010000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x40000c0560000606000000007000000000010000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x40000c0560000606070000000000000000010000 .white)⟩, ⟨⟨(6,1),(7,2),none⟩,some (position 0x40000c0560000606700000000000000000010000 .white)⟩]) (by decide) (.cons h6908 (.cons h6911 (.cons h6913 (.cons h6824 (.cons h6915 .nil)))))

theorem step6917 (h6916 : Safe .white (position 0x40000c0560000606000000000700000000010000 .black)) : Safe .white (position 0x40000c0c60000606000000500700000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0560000606000000000700000000010000 .black)⟩]) (by decide) (.cons h6916 .nil)

theorem step6918 (h6909 : Safe .white (position 0x40000c0060000606000000500000000007010000 .white)) (h6906 : Safe .white (position 0x40000c0060000606000000500000000070010000 .white)) (h6820 : Safe .white (position 0x40000c0060000606000000507000000000010000 .white)) (h6843 : Safe .white (position 0x40000c0060000606070000500000000000010000 .white)) (h6821 : Safe .white (position 0x40000c0060000606700000500000000000010000 .white)) : Safe .white (position 0x40000c0060000606000000500700000000010000 .black) :=
  node_sound (es := [⟨⟨(6,1),(6,0),none⟩,some (position 0x40000c0060000606000000500000000007010000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x40000c0060000606000000500000000070010000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x40000c0060000606000000507000000000010000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x40000c0060000606070000500000000000010000 .white)⟩, ⟨⟨(6,1),(7,2),none⟩,some (position 0x40000c0060000606700000500000000000010000 .white)⟩]) (by decide) (.cons h6909 (.cons h6906 (.cons h6820 (.cons h6843 (.cons h6821 .nil)))))

theorem step6919 (h6918 : Safe .white (position 0x40000c0060000606000000500700000000010000 .black)) : Safe .white (position 0x40000c0560000606000000000700000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0060000606000000500700000000010000 .black)⟩]) (by decide) (.cons h6918 .nil)

theorem step6920 (h6908 : Safe .white (position 0x40000c0560000606000000000000000007010000 .white)) (h6911 : Safe .white (position 0x40000c0560000606000000000000000070010000 .white)) (h6919 : Safe .white (position 0x40000c0560000606000000000700000000010000 .white)) (h6824 : Safe .white (position 0x40000c0560000606070000000000000000010000 .white)) (h6915 : Safe .white (position 0x40000c0560000606700000000000000000010000 .white)) : Safe .white (position 0x40000c0560000606000000007000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x40000c0560000606000000000000000007010000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x40000c0560000606000000000000000070010000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x40000c0560000606000000000700000000010000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x40000c0560000606070000000000000000010000 .white)⟩, ⟨⟨(7,1),(7,2),none⟩,some (position 0x40000c0560000606700000000000000000010000 .white)⟩]) (by decide) (.cons h6908 (.cons h6911 (.cons h6919 (.cons h6824 (.cons h6915 .nil)))))

theorem step6921 (h6920 : Safe .white (position 0x40000c0560000606000000007000000000010000 .black)) : Safe .white (position 0x40000c0c60000606000000507000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0560000606000000007000000000010000 .black)⟩]) (by decide) (.cons h6920 .nil)

theorem step6922  : Safe .white (position 0x40000c0000000606070000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6923  : Safe .white (position 0x40000c0000000606700000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6924  : Safe .white (position 0x47000c0000000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6925  : Safe .white (position 0x70000c0000000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6926 (h6922 : Safe .white (position 0x40000c0000000606070000500000000000010000 .white)) (h6923 : Safe .white (position 0x40000c0000000606700000500000000000010000 .white)) (h6924 : Safe .white (position 0x47000c0000000606000000500000000000010000 .white)) (h6925 : Safe .white (position 0x70000c0000000606000000500000000000010000 .white)) : Safe .white (position 0x40000c0070000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x40000c0000000606070000500000000000010000 .white)⟩, ⟨⟨(7,3),(7,2),none⟩,some (position 0x40000c0000000606700000500000000000010000 .white)⟩, ⟨⟨(7,3),(6,4),none⟩,some (position 0x47000c0000000606000000500000000000010000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x70000c0000000606000000500000000000010000 .white)⟩]) (by decide) (.cons h6922 (.cons h6923 (.cons h6924 (.cons h6925 .nil))))

theorem step6927 (h6926 : Safe .white (position 0x40000c0070000606000000500000000000010000 .black)) : Safe .white (position 0x40000c0570000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x40000c0070000606000000500000000000010000 .black)⟩]) (by decide) (.cons h6926 .nil)

theorem step6928 (h6919 : Safe .white (position 0x40000c0560000606000000000700000000010000 .white)) (h6913 : Safe .white (position 0x40000c0560000606000000007000000000010000 .white)) (h6824 : Safe .white (position 0x40000c0560000606070000000000000000010000 .white)) (h6927 : Safe .white (position 0x40000c0570000606000000000000000000010000 .white)) : Safe .white (position 0x40000c0560000606700000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x40000c0560000606000000000700000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x40000c0560000606000000007000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0x40000c0560000606070000000000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x40000c0570000606000000000000000000010000 .white)⟩]) (by decide) (.cons h6919 (.cons h6913 (.cons h6824 (.cons h6927 .nil))))

theorem step6929 (h6928 : Safe .white (position 0x40000c0560000606700000000000000000010000 .black)) : Safe .white (position 0x40000c0c60000606700000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x40000c0560000606700000000000000000010000 .black)⟩]) (by decide) (.cons h6928 .nil)

theorem step6930  : Safe .white (position 0x40000c0000000606000000500700000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6931  : Safe .white (position 0x40000c0000000606000000507000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6932  : Safe .white (position 0x40000c0000700606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6933 (h6930 : Safe .white (position 0x40000c0000000606000000500700000000010000 .white)) (h6931 : Safe .white (position 0x40000c0000000606000000507000000000010000 .white)) (h6923 : Safe .white (position 0x40000c0000000606700000500000000000010000 .white)) (h6932 : Safe .white (position 0x40000c0000700606000000500000000000010000 .white)) (h6822 : Safe .white (position 0x40000c0070000606000000500000000000010000 .white)) : Safe .white (position 0x40000c0000000606070000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x40000c0000000606000000500700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x40000c0000000606000000507000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x40000c0000000606700000500000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x40000c0000700606000000500000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x40000c0070000606000000500000000000010000 .white)⟩]) (by decide) (.cons h6930 (.cons h6931 (.cons h6923 (.cons h6932 (.cons h6822 .nil)))))

end ChessBareStrategy
