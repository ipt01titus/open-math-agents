import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step5843 (h5842 : Safe .white (position 0x5000040000c0060070600000000060000000000010000 .black)) : Safe .white (position 0x40000c0060570600000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(4,5),none⟩,some (position 0x5000040000c0060070600000000060000000000010000 .black)⟩]) (by decide) (.cons h5842 .nil)

theorem step5844 (h5822 : Safe .white (position 0x40000c0060500600000000060000070000010000 .white)) (h5826 : Safe .white (position 0x40000c0060500600000007060000000000010000 .white)) (h5829 : Safe .white (position 0x40000c0060500600000700060000000000010000 .white)) (h5836 : Safe .white (position 0x40000c0060500700000000060000000000010000 .white)) (h5840 : Safe .white (position 0x40000c0060507600000000060000000000010000 .white)) (h5843 : Safe .white (position 0x40000c0060570600000000060000000000010000 .white)) : Safe .white (position 0x40000c0060500600000070060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x40000c0060500600000000060000070000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x40000c0060500600000007060000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x40000c0060500600000700060000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060500700000000060000000000010000 .white)⟩, ⟨⟨(3,2),(3,3),none⟩,some (position 0x40000c0060507600000000060000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x40000c0060570600000000060000000000010000 .white)⟩]) (by decide) (.cons h5822 (.cons h5826 (.cons h5829 (.cons h5836 (.cons h5840 (.cons h5843 .nil))))))

theorem step5845 (h5844 : Safe .white (position 0x40000c0060500600000070060000000000010000 .black)) : Safe .white (position 0x40000c0060000600000070060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(5,3),none⟩,some (position 0x40000c0060500600000070060000000000010000 .black)⟩]) (by decide) (.cons h5844 .nil)

theorem step5846  : Safe .white (position 0x40000c0060000605000000060000070000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5847  : Safe .white (position 0x40000c0060000605000700060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5848  : Safe .white (position 0x40000c0060000705000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5849  : Safe .white (position 0x40000c0060007605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5850  : Safe .white (position 0x40000c0060070605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5851 (h5846 : Safe .white (position 0x40000c0060000605000000060000070000010000 .white)) (h5847 : Safe .white (position 0x40000c0060000605000700060000000000010000 .white)) (h5848 : Safe .white (position 0x40000c0060000705000000060000000000010000 .white)) (h5849 : Safe .white (position 0x40000c0060007605000000060000000000010000 .white)) (h5850 : Safe .white (position 0x40000c0060070605000000060000000000010000 .white)) : Safe .white (position 0x40000c0060000605000070060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x40000c0060000605000000060000070000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x40000c0060000605000700060000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060000705000000060000000000010000 .white)⟩, ⟨⟨(3,2),(3,3),none⟩,some (position 0x40000c0060007605000000060000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x40000c0060070605000000060000000000010000 .white)⟩]) (by decide) (.cons h5846 (.cons h5847 (.cons h5848 (.cons h5849 (.cons h5850 .nil)))))

theorem step5852 (h5851 : Safe .white (position 0x40000c0060000605000070060000000000010000 .black)) : Safe .white (position 0x40000c0060000600000075060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x40000c0060000605000070060000000000010000 .black)⟩]) (by decide) (.cons h5851 .nil)

theorem step5853  : Safe .white (position 0x40000c0060000605000070060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5854  : Safe .white (position 0x40000c0060700605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5855 (h5853 : Safe .white (position 0x40000c0060000605000070060000000000010000 .white)) (h5849 : Safe .white (position 0x40000c0060007605000000060000000000010000 .white)) (h5850 : Safe .white (position 0x40000c0060070605000000060000000000010000 .white)) (h5854 : Safe .white (position 0x40000c0060700605000000060000000000010000 .white)) : Safe .white (position 0x40000c0060000605000700060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x40000c0060000605000070060000000000010000 .white)⟩, ⟨⟨(4,2),(3,3),none⟩,some (position 0x40000c0060007605000000060000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x40000c0060070605000000060000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x40000c0060700605000000060000000000010000 .white)⟩]) (by decide) (.cons h5853 (.cons h5849 (.cons h5850 (.cons h5854 .nil))))

theorem step5856 (h5855 : Safe .white (position 0x40000c0060000605000700060000000000010000 .black)) : Safe .white (position 0x40000c0060000600000705060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x40000c0060000605000700060000000000010000 .black)⟩]) (by decide) (.cons h5855 .nil)

theorem step5857  : Safe .white (position 0x40070c0060000605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5858 (h5853 : Safe .white (position 0x40000c0060000605000070060000000000010000 .white)) (h5847 : Safe .white (position 0x40000c0060000605000700060000000000010000 .white)) (h5848 : Safe .white (position 0x40000c0060000705000000060000000000010000 .white)) (h5850 : Safe .white (position 0x40000c0060070605000000060000000000010000 .white)) (h5857 : Safe .white (position 0x40070c0060000605000000060000000000010000 .white)) : Safe .white (position 0x40000c0060007605000000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(3,2),none⟩,some (position 0x40000c0060000605000070060000000000010000 .white)⟩, ⟨⟨(3,3),(4,2),none⟩,some (position 0x40000c0060000605000700060000000000010000 .white)⟩, ⟨⟨(3,3),(2,3),none⟩,some (position 0x40000c0060000705000000060000000000010000 .white)⟩, ⟨⟨(3,3),(4,3),none⟩,some (position 0x40000c0060070605000000060000000000010000 .white)⟩, ⟨⟨(3,3),(4,4),none⟩,some (position 0x40070c0060000605000000060000000000010000 .white)⟩]) (by decide) (.cons h5853 (.cons h5847 (.cons h5848 (.cons h5850 (.cons h5857 .nil)))))

theorem step5859 (h5858 : Safe .white (position 0x40000c0060007605000000060000000000010000 .black)) : Safe .white (position 0x40000c0060007600000005060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x40000c0060007605000000060000000000010000 .black)⟩]) (by decide) (.cons h5858 .nil)

theorem step5860  : Safe .white (position 0x40000c0060000605070000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5861  : Safe .white (position 0x40700c0060000605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5862 (h5847 : Safe .white (position 0x40000c0060000605000700060000000000010000 .white)) (h5860 : Safe .white (position 0x40000c0060000605070000060000000000010000 .white)) (h5850 : Safe .white (position 0x40000c0060070605000000060000000000010000 .white)) (h5857 : Safe .white (position 0x40070c0060000605000000060000000000010000 .white)) (h5861 : Safe .white (position 0x40700c0060000605000000060000000000010000 .white)) : Safe .white (position 0x40000c0060700605000000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x40000c0060000605000700060000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x40000c0060000605070000060000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x40000c0060070605000000060000000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x40070c0060000605000000060000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x40700c0060000605000000060000000000010000 .white)⟩]) (by decide) (.cons h5847 (.cons h5860 (.cons h5850 (.cons h5857 (.cons h5861 .nil)))))

theorem step5863 (h5862 : Safe .white (position 0x40000c0060700605000000060000000000010000 .black)) : Safe .white (position 0x40000c0060700600000005060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x40000c0060700605000000060000000000010000 .black)⟩]) (by decide) (.cons h5862 .nil)

theorem step5864  : Safe .white (position 0x700040000c0060000605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5865  : Safe .white (position 0x7000040000c0060000605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5866  : Safe .white (position 0x70000040000c0060000605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5867 (h5849 : Safe .white (position 0x40000c0060007605000000060000000000010000 .white)) (h5850 : Safe .white (position 0x40000c0060070605000000060000000000010000 .white)) (h5854 : Safe .white (position 0x40000c0060700605000000060000000000010000 .white)) (h5861 : Safe .white (position 0x40700c0060000605000000060000000000010000 .white)) (h5864 : Safe .white (position 0x700040000c0060000605000000060000000000010000 .white)) (h5865 : Safe .white (position 0x7000040000c0060000605000000060000000000010000 .white)) (h5866 : Safe .white (position 0x70000040000c0060000605000000060000000000010000 .white)) : Safe .white (position 0x40070c0060000605000000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(3,3),none⟩,some (position 0x40000c0060007605000000060000000000010000 .white)⟩, ⟨⟨(4,4),(4,3),none⟩,some (position 0x40000c0060070605000000060000000000010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x40000c0060700605000000060000000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x40700c0060000605000000060000000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x700040000c0060000605000000060000000000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x7000040000c0060000605000000060000000000010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x70000040000c0060000605000000060000000000010000 .white)⟩]) (by decide) (.cons h5849 (.cons h5850 (.cons h5854 (.cons h5861 (.cons h5864 (.cons h5865 (.cons h5866 .nil)))))))

theorem step5868 (h5867 : Safe .white (position 0x40070c0060000605000000060000000000010000 .black)) : Safe .white (position 0x40070c0060000600000005060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x40070c0060000605000000060000000000010000 .black)⟩]) (by decide) (.cons h5867 .nil)

theorem step5869 (h5850 : Safe .white (position 0x40000c0060070605000000060000000000010000 .white)) (h5854 : Safe .white (position 0x40000c0060700605000000060000000000010000 .white)) (h5857 : Safe .white (position 0x40070c0060000605000000060000000000010000 .white)) (h5865 : Safe .white (position 0x7000040000c0060000605000000060000000000010000 .white)) (h5866 : Safe .white (position 0x70000040000c0060000605000000060000000000010000 .white)) : Safe .white (position 0x40700c0060000605000000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x40000c0060070605000000060000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x40000c0060700605000000060000000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x40070c0060000605000000060000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000040000c0060000605000000060000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000040000c0060000605000000060000000000010000 .white)⟩]) (by decide) (.cons h5850 (.cons h5854 (.cons h5857 (.cons h5865 (.cons h5866 .nil)))))

theorem step5870 (h5869 : Safe .white (position 0x40700c0060000605000000060000000000010000 .black)) : Safe .white (position 0x40700c0060000600000005060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x40700c0060000605000000060000000000010000 .black)⟩]) (by decide) (.cons h5869 .nil)

theorem step5871 (h5852 : Safe .white (position 0x40000c0060000600000075060000000000010000 .white)) (h5856 : Safe .white (position 0x40000c0060000600000705060000000000010000 .white)) (h5859 : Safe .white (position 0x40000c0060007600000005060000000000010000 .white)) (h5863 : Safe .white (position 0x40000c0060700600000005060000000000010000 .white)) (h5868 : Safe .white (position 0x40070c0060000600000005060000000000010000 .white)) (h5870 : Safe .white (position 0x40700c0060000600000005060000000000010000 .white)) : Safe .white (position 0x40000c0060070600000005060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000c0060000600000075060000000000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0060000600000705060000000000010000 .white)⟩, ⟨⟨(4,3),(3,3),none⟩,some (position 0x40000c0060007600000005060000000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x40000c0060700600000005060000000000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x40070c0060000600000005060000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0060000600000005060000000000010000 .white)⟩]) (by decide) (.cons h5852 (.cons h5856 (.cons h5859 (.cons h5863 (.cons h5868 (.cons h5870 .nil))))))

theorem step5872 (h5871 : Safe .white (position 0x40000c0060070600000005060000000000010000 .black)) : Safe .white (position 0x40000c0060070600000000060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,2),none⟩,some (position 0x40000c0060070600000005060000000000010000 .black)⟩]) (by decide) (.cons h5871 .nil)

theorem step5873 (h5845 : Safe .white (position 0x40000c0060000600000070060005000000010000 .white)) (h5872 : Safe .white (position 0x40000c0060070600000000060005000000010000 .white)) : Safe .white (position 0x40000c0060000600000700060005000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x40000c0060000600000070060005000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x40000c0060070600000000060005000000010000 .white)⟩]) (by decide) (.cons h5845 (.cons h5872 .nil))

theorem step5874 (h5873 : Safe .white (position 0x40000c0060000600000700060005000000010000 .black)) : Safe .white (position 0x40000c0060000000000706060005000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(2,3),none⟩,some (position 0x40000c0060000600000700060005000000010000 .black)⟩]) (by decide) (.cons h5873 .nil)

theorem step5875  : Safe .white (position 0x40000c0060000600000007560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5876  : Safe .white (position 0x40000c0060000600000070560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5877  : Safe .white (position 0x40000c0060000600000700560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5878  : Safe .white (position 0x40000c0060000700000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5879  : Safe .white (position 0x40000c0060070600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5880  : Safe .white (position 0x40070c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5881 (h5875 : Safe .white (position 0x40000c0060000600000007560000000000010000 .white)) (h5876 : Safe .white (position 0x40000c0060000600000070560000000000010000 .white)) (h5877 : Safe .white (position 0x40000c0060000600000700560000000000010000 .white)) (h5878 : Safe .white (position 0x40000c0060000700000000560000000000010000 .white)) (h5879 : Safe .white (position 0x40000c0060070600000000560000000000010000 .white)) (h5880 : Safe .white (position 0x40070c0060000600000000560000000000010000 .white)) : Safe .white (position 0x40000c0060007600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(2,2),none⟩,some (position 0x40000c0060000600000007560000000000010000 .white)⟩, ⟨⟨(3,3),(3,2),none⟩,some (position 0x40000c0060000600000070560000000000010000 .white)⟩, ⟨⟨(3,3),(4,2),none⟩,some (position 0x40000c0060000600000700560000000000010000 .white)⟩, ⟨⟨(3,3),(2,3),none⟩,some (position 0x40000c0060000700000000560000000000010000 .white)⟩, ⟨⟨(3,3),(4,3),none⟩,some (position 0x40000c0060070600000000560000000000010000 .white)⟩, ⟨⟨(3,3),(4,4),none⟩,some (position 0x40070c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h5875 (.cons h5876 (.cons h5877 (.cons h5878 (.cons h5879 (.cons h5880 .nil))))))

theorem step5882 (h5881 : Safe .white (position 0x40000c0060007600000000560000000000010000 .black)) : Safe .white (position 0x40000c0060007600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x40000c0060007600000000560000000000010000 .black)⟩]) (by decide) (.cons h5881 .nil)

theorem step5883  : Safe .white (position 0x40000c0060700600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5884  : Safe .white (position 0x40700c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5885 (h5876 : Safe .white (position 0x40000c0060000600000070560000000000010000 .white)) (h5877 : Safe .white (position 0x40000c0060000600000700560000000000010000 .white)) (h5883 : Safe .white (position 0x40000c0060700600000000560000000000010000 .white)) (h5880 : Safe .white (position 0x40070c0060000600000000560000000000010000 .white)) (h5884 : Safe .white (position 0x40700c0060000600000000560000000000010000 .white)) : Safe .white (position 0x40000c0060070600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000c0060000600000070560000000000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0060000600000700560000000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x40000c0060700600000000560000000000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x40070c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h5876 (.cons h5877 (.cons h5883 (.cons h5880 (.cons h5884 .nil)))))

theorem step5886 (h5885 : Safe .white (position 0x40000c0060070600000000560000000000010000 .black)) : Safe .white (position 0x40000c0060070600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x40000c0060070600000000560000000000010000 .black)⟩]) (by decide) (.cons h5885 .nil)

theorem step5887  : Safe .white (position 0x40000c0060000600000750060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5888  : Safe .white (position 0x40000c0060000600070050060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5889  : Safe .white (position 0x40000c0060070600000050060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5890  : Safe .white (position 0x40700c0060000600000050060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5891 (h5887 : Safe .white (position 0x40000c0060000600000750060000000000010000 .white)) (h5888 : Safe .white (position 0x40000c0060000600070050060000000000010000 .white)) (h5889 : Safe .white (position 0x40000c0060070600000050060000000000010000 .white)) (h5890 : Safe .white (position 0x40700c0060000600000050060000000000010000 .white)) : Safe .white (position 0x40000c0060700600000050060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x40000c0060000600000750060000000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x40000c0060000600070050060000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x40000c0060070600000050060000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x40700c0060000600000050060000000000010000 .white)⟩]) (by decide) (.cons h5887 (.cons h5888 (.cons h5889 (.cons h5890 .nil))))

theorem step5892 (h5891 : Safe .white (position 0x40000c0060700600000050060000000000010000 .black)) : Safe .white (position 0x40000c0060700600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(3,2),none⟩,some (position 0x40000c0060700600000050060000000000010000 .black)⟩]) (by decide) (.cons h5891 .nil)

theorem step5893 (h5882 : Safe .white (position 0x40000c0060007600000000060000000000010500 .white)) (h5886 : Safe .white (position 0x40000c0060070600000000060000000000010500 .white)) (h5892 : Safe .white (position 0x40000c0060700600000000060000000000010500 .white)) : Safe .white (position 0x40000c0060000600000700060000000000010500 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,3),none⟩,some (position 0x40000c0060007600000000060000000000010500 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x40000c0060070600000000060000000000010500 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x40000c0060700600000000060000000000010500 .white)⟩]) (by decide) (.cons h5882 (.cons h5886 (.cons h5892 .nil)))

theorem step5894 (h5893 : Safe .white (position 0x40000c0060000600000700060000000000010500 .black)) : Safe .white (position 0x40000c0060000600000700060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,0),none⟩,some (position 0x40000c0060000600000700060000000000010500 .black)⟩]) (by decide) (.cons h5893 .nil)

theorem step5895  : Safe .white (position 0x7000040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5896  : Safe .white (position 0x70000040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5897 (h5879 : Safe .white (position 0x40000c0060070600000000560000000000010000 .white)) (h5883 : Safe .white (position 0x40000c0060700600000000560000000000010000 .white)) (h5880 : Safe .white (position 0x40070c0060000600000000560000000000010000 .white)) (h5895 : Safe .white (position 0x7000040000c0060000600000000560000000000010000 .white)) (h5896 : Safe .white (position 0x70000040000c0060000600000000560000000000010000 .white)) : Safe .white (position 0x40700c0060000600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x40000c0060070600000000560000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x40000c0060700600000000560000000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x40070c0060000600000000560000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000040000c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h5879 (.cons h5883 (.cons h5880 (.cons h5895 (.cons h5896 .nil)))))

theorem step5898 (h5897 : Safe .white (position 0x40700c0060000600000000560000000000010000 .black)) : Safe .white (position 0x40700c0060000600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x40700c0060000600000000560000000000010000 .black)⟩]) (by decide) (.cons h5897 .nil)

theorem step5899  : Safe .white (position 0x70040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5900  : Safe .white (position 0x7000000000040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5901  : Safe .white (position 0x70000000000040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5902  : Safe .white (position 0x700000000000040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5903 (h5880 : Safe .white (position 0x40070c0060000600000000560000000000010000 .white)) (h5899 : Safe .white (position 0x70040000c0060000600000000560000000000010000 .white)) (h5895 : Safe .white (position 0x7000040000c0060000600000000560000000000010000 .white)) (h5900 : Safe .white (position 0x7000000000040000c0060000600000000560000000000010000 .white)) (h5901 : Safe .white (position 0x70000000000040000c0060000600000000560000000000010000 .white)) (h5902 : Safe .white (position 0x700000000000040000c0060000600000000560000000000010000 .white)) : Safe .white (position 0x700040000c0060000600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(4,4),none⟩,some (position 0x40070c0060000600000000560000000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x70040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x7000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700000000000040000c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h5880 (.cons h5899 (.cons h5895 (.cons h5900 (.cons h5901 (.cons h5902 .nil))))))

theorem step5904 (h5903 : Safe .white (position 0x700040000c0060000600000000560000000000010000 .black)) : Safe .white (position 0x700040000c0060000600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x700040000c0060000600000000560000000000010000 .black)⟩]) (by decide) (.cons h5903 .nil)

theorem step5905  : Safe .white (position 0x700040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5906 (h5880 : Safe .white (position 0x40070c0060000600000000560000000000010000 .white)) (h5884 : Safe .white (position 0x40700c0060000600000000560000000000010000 .white)) (h5905 : Safe .white (position 0x700040000c0060000600000000560000000000010000 .white)) (h5896 : Safe .white (position 0x70000040000c0060000600000000560000000000010000 .white)) (h5901 : Safe .white (position 0x70000000000040000c0060000600000000560000000000010000 .white)) (h5902 : Safe .white (position 0x700000000000040000c0060000600000000560000000000010000 .white)) : Safe .white (position 0x7000040000c0060000600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(4,4),none⟩,some (position 0x40070c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x40700c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x700040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x70000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x70000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x700000000000040000c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h5880 (.cons h5884 (.cons h5905 (.cons h5896 (.cons h5901 (.cons h5902 .nil))))))

theorem step5907 (h5906 : Safe .white (position 0x7000040000c0060000600000000560000000000010000 .black)) : Safe .white (position 0x7000040000c0060000600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x7000040000c0060000600000000560000000000010000 .black)⟩]) (by decide) (.cons h5906 .nil)

theorem step5908  : Safe .white (position 0x70000000000000040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5909 (h5880 : Safe .white (position 0x40070c0060000600000000560000000000010000 .white)) (h5884 : Safe .white (position 0x40700c0060000600000000560000000000010000 .white)) (h5895 : Safe .white (position 0x7000040000c0060000600000000560000000000010000 .white)) (h5902 : Safe .white (position 0x700000000000040000c0060000600000000560000000000010000 .white)) (h5908 : Safe .white (position 0x70000000000000040000c0060000600000000560000000000010000 .white)) : Safe .white (position 0x70000040000c0060000600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(4,4),none⟩,some (position 0x40070c0060000600000000560000000000010000 .white)⟩, ⟨⟨(5,5),(5,4),none⟩,some (position 0x40700c0060000600000000560000000000010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x7000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x700000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x70000000000000040000c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h5880 (.cons h5884 (.cons h5895 (.cons h5902 (.cons h5908 .nil)))))

theorem step5910 (h5909 : Safe .white (position 0x70000040000c0060000600000000560000000000010000 .black)) : Safe .white (position 0x70000040000c0060000600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x70000040000c0060000600000000560000000000010000 .black)⟩]) (by decide) (.cons h5909 .nil)

theorem step5911 (h5882 : Safe .white (position 0x40000c0060007600000000060000000000010500 .white)) (h5886 : Safe .white (position 0x40000c0060070600000000060000000000010500 .white)) (h5892 : Safe .white (position 0x40000c0060700600000000060000000000010500 .white)) (h5898 : Safe .white (position 0x40700c0060000600000000060000000000010500 .white)) (h5904 : Safe .white (position 0x700040000c0060000600000000060000000000010500 .white)) (h5907 : Safe .white (position 0x7000040000c0060000600000000060000000000010500 .white)) (h5910 : Safe .white (position 0x70000040000c0060000600000000060000000000010500 .white)) : Safe .white (position 0x40070c0060000600000000060000000000010500 .black) :=
  node_sound (es := [⟨⟨(4,4),(3,3),none⟩,some (position 0x40000c0060007600000000060000000000010500 .white)⟩, ⟨⟨(4,4),(4,3),none⟩,some (position 0x40000c0060070600000000060000000000010500 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x40000c0060700600000000060000000000010500 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x40700c0060000600000000060000000000010500 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x700040000c0060000600000000060000000000010500 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x7000040000c0060000600000000060000000000010500 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x70000040000c0060000600000000060000000000010500 .white)⟩]) (by decide) (.cons h5882 (.cons h5886 (.cons h5892 (.cons h5898 (.cons h5904 (.cons h5907 (.cons h5910 .nil)))))))

theorem step5912 (h5911 : Safe .white (position 0x40070c0060000600000000060000000000010500 .black)) : Safe .white (position 0x40070c0060000600000000060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,0),none⟩,some (position 0x40070c0060000600000000060000000000010500 .black)⟩]) (by decide) (.cons h5911 .nil)

theorem step5913  : Safe .white (position 0x40000c0060007600000050060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5914  : Safe .white (position 0x700040000c0060000600000050060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5915  : Safe .white (position 0x7000040000c0060000600000050060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5916  : Safe .white (position 0x70000040000c0060000600000050060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5917 (h5913 : Safe .white (position 0x40000c0060007600000050060000000000010000 .white)) (h5889 : Safe .white (position 0x40000c0060070600000050060000000000010000 .white)) (h5890 : Safe .white (position 0x40700c0060000600000050060000000000010000 .white)) (h5914 : Safe .white (position 0x700040000c0060000600000050060000000000010000 .white)) (h5915 : Safe .white (position 0x7000040000c0060000600000050060000000000010000 .white)) (h5916 : Safe .white (position 0x70000040000c0060000600000050060000000000010000 .white)) : Safe .white (position 0x40070c0060000600000050060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(3,3),none⟩,some (position 0x40000c0060007600000050060000000000010000 .white)⟩, ⟨⟨(4,4),(4,3),none⟩,some (position 0x40000c0060070600000050060000000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x40700c0060000600000050060000000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x700040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x7000040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x70000040000c0060000600000050060000000000010000 .white)⟩]) (by decide) (.cons h5913 (.cons h5889 (.cons h5890 (.cons h5914 (.cons h5915 (.cons h5916 .nil))))))

theorem step5918 (h5917 : Safe .white (position 0x40070c0060000600000050060000000000010000 .black)) : Safe .white (position 0x40070c0060000600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(3,2),none⟩,some (position 0x40070c0060000600000050060000000000010000 .black)⟩]) (by decide) (.cons h5917 .nil)

theorem step5919 (h5886 : Safe .white (position 0x40000c0060070600000000060000000000010500 .white)) (h5892 : Safe .white (position 0x40000c0060700600000000060000000000010500 .white)) (h5918 : Safe .white (position 0x40070c0060000600000000060000000000010500 .white)) (h5907 : Safe .white (position 0x7000040000c0060000600000000060000000000010500 .white)) (h5910 : Safe .white (position 0x70000040000c0060000600000000060000000000010500 .white)) : Safe .white (position 0x40700c0060000600000000060000000000010500 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x40000c0060070600000000060000000000010500 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x40000c0060700600000000060000000000010500 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x40070c0060000600000000060000000000010500 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000040000c0060000600000000060000000000010500 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000040000c0060000600000000060000000000010500 .white)⟩]) (by decide) (.cons h5886 (.cons h5892 (.cons h5918 (.cons h5907 (.cons h5910 .nil)))))

theorem step5920 (h5919 : Safe .white (position 0x40700c0060000600000000060000000000010500 .black)) : Safe .white (position 0x40700c0060000600000000060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,0),none⟩,some (position 0x40700c0060000600000000060000000000010500 .black)⟩]) (by decide) (.cons h5919 .nil)

theorem step5921 (h5845 : Safe .white (position 0x40000c0060000600000070060005000000010000 .white)) (h5894 : Safe .white (position 0x40000c0060000600000700060005000000010000 .white)) (h5912 : Safe .white (position 0x40070c0060000600000000060005000000010000 .white)) (h5920 : Safe .white (position 0x40700c0060000600000000060005000000010000 .white)) : Safe .white (position 0x40000c0060070600000000060005000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000c0060000600000070060005000000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0060000600000700060005000000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x40070c0060000600000000060005000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0060000600000000060005000000010000 .white)⟩]) (by decide) (.cons h5845 (.cons h5894 (.cons h5912 (.cons h5920 .nil))))

theorem step5922 (h5921 : Safe .white (position 0x40000c0060070600000000060005000000010000 .black)) : Safe .white (position 0x40000c0060070000000006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(2,3),none⟩,some (position 0x40000c0060070600000000060005000000010000 .black)⟩]) (by decide) (.cons h5921 .nil)

theorem step5923  : Safe .white (position 0x7040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5924  : Safe .white (position 0x700000000040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5925 (h5923 : Safe .white (position 0x7040000c0060000600000000560000000000010000 .white)) (h5905 : Safe .white (position 0x700040000c0060000600000000560000000000010000 .white)) (h5924 : Safe .white (position 0x700000000040000c0060000600000000560000000000010000 .white)) (h5900 : Safe .white (position 0x7000000000040000c0060000600000000560000000000010000 .white)) (h5901 : Safe .white (position 0x70000000000040000c0060000600000000560000000000010000 .white)) : Safe .white (position 0x70040000c0060000600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(1,5),none⟩,some (position 0x7040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x700040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x700000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x7000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x70000000000040000c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h5923 (.cons h5905 (.cons h5924 (.cons h5900 (.cons h5901 .nil)))))

theorem step5926 (h5925 : Safe .white (position 0x70040000c0060000600000000560000000000010000 .black)) : Safe .white (position 0x70040000c0060000600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x70040000c0060000600000000560000000000010000 .black)⟩]) (by decide) (.cons h5925 .nil)

theorem step5927  : Safe .white (position 0x70000000000000000040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5928  : Safe .white (position 0x700000000000000000040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5929  : Safe .white (position 0x7000000000000000000040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5930 (h5923 : Safe .white (position 0x7040000c0060000600000000560000000000010000 .white)) (h5899 : Safe .white (position 0x70040000c0060000600000000560000000000010000 .white)) (h5905 : Safe .white (position 0x700040000c0060000600000000560000000000010000 .white)) (h5924 : Safe .white (position 0x700000000040000c0060000600000000560000000000010000 .white)) (h5901 : Safe .white (position 0x70000000000040000c0060000600000000560000000000010000 .white)) (h5927 : Safe .white (position 0x70000000000000000040000c0060000600000000560000000000010000 .white)) (h5928 : Safe .white (position 0x700000000000000000040000c0060000600000000560000000000010000 .white)) (h5929 : Safe .white (position 0x7000000000000000000040000c0060000600000000560000000000010000 .white)) : Safe .white (position 0x7000000000040000c0060000600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(1,5),none⟩,some (position 0x7040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(2,6),(2,5),none⟩,some (position 0x70040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(2,6),(3,5),none⟩,some (position 0x700040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(2,6),(1,6),none⟩,some (position 0x700000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x70000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x70000000000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(2,6),(2,7),none⟩,some (position 0x700000000000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x7000000000000000000040000c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h5923 (.cons h5899 (.cons h5905 (.cons h5924 (.cons h5901 (.cons h5927 (.cons h5928 (.cons h5929 .nil))))))))

theorem step5931 (h5930 : Safe .white (position 0x7000000000040000c0060000600000000560000000000010000 .black)) : Safe .white (position 0x7000000000040000c0060000600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x7000000000040000c0060000600000000560000000000010000 .black)⟩]) (by decide) (.cons h5930 .nil)

theorem step5932 (h5899 : Safe .white (position 0x70040000c0060000600000000560000000000010000 .white)) (h5905 : Safe .white (position 0x700040000c0060000600000000560000000000010000 .white)) (h5895 : Safe .white (position 0x7000040000c0060000600000000560000000000010000 .white)) (h5900 : Safe .white (position 0x7000000000040000c0060000600000000560000000000010000 .white)) (h5902 : Safe .white (position 0x700000000000040000c0060000600000000560000000000010000 .white)) (h5928 : Safe .white (position 0x700000000000000000040000c0060000600000000560000000000010000 .white)) (h5929 : Safe .white (position 0x7000000000000000000040000c0060000600000000560000000000010000 .white)) : Safe .white (position 0x70000000000040000c0060000600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,5),none⟩,some (position 0x70040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(3,6),(3,5),none⟩,some (position 0x700040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x7000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x7000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(3,6),(4,6),none⟩,some (position 0x700000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(3,6),(2,7),none⟩,some (position 0x700000000000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x7000000000000000000040000c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h5899 (.cons h5905 (.cons h5895 (.cons h5900 (.cons h5902 (.cons h5928 (.cons h5929 .nil)))))))

theorem step5933 (h5932 : Safe .white (position 0x70000000000040000c0060000600000000560000000000010000 .black)) : Safe .white (position 0x70000000000040000c0060000600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x70000000000040000c0060000600000000560000000000010000 .black)⟩]) (by decide) (.cons h5932 .nil)

theorem step5934  : Safe .white (position 0x700000000000000000000040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5935 (h5905 : Safe .white (position 0x700040000c0060000600000000560000000000010000 .white)) (h5895 : Safe .white (position 0x7000040000c0060000600000000560000000000010000 .white)) (h5896 : Safe .white (position 0x70000040000c0060000600000000560000000000010000 .white)) (h5901 : Safe .white (position 0x70000000000040000c0060000600000000560000000000010000 .white)) (h5929 : Safe .white (position 0x7000000000000000000040000c0060000600000000560000000000010000 .white)) (h5934 : Safe .white (position 0x700000000000000000000040000c0060000600000000560000000000010000 .white)) : Safe .white (position 0x700000000000040000c0060000600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,6),(3,5),none⟩,some (position 0x700040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,6),(4,5),none⟩,some (position 0x7000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,6),(5,5),none⟩,some (position 0x70000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,6),(3,6),none⟩,some (position 0x70000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,6),(3,7),none⟩,some (position 0x7000000000000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(4,6),(5,7),none⟩,some (position 0x700000000000000000000040000c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h5905 (.cons h5895 (.cons h5896 (.cons h5901 (.cons h5929 (.cons h5934 .nil))))))

theorem step5936 (h5935 : Safe .white (position 0x700000000000040000c0060000600000000560000000000010000 .black)) : Safe .white (position 0x700000000000040000c0060000600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x700000000000040000c0060000600000000560000000000010000 .black)⟩]) (by decide) (.cons h5935 .nil)

theorem step5937 (h5918 : Safe .white (position 0x40070c0060000600000000060000000000010500 .white)) (h5926 : Safe .white (position 0x70040000c0060000600000000060000000000010500 .white)) (h5907 : Safe .white (position 0x7000040000c0060000600000000060000000000010500 .white)) (h5931 : Safe .white (position 0x7000000000040000c0060000600000000060000000000010500 .white)) (h5933 : Safe .white (position 0x70000000000040000c0060000600000000060000000000010500 .white)) (h5936 : Safe .white (position 0x700000000000040000c0060000600000000060000000000010500 .white)) : Safe .white (position 0x700040000c0060000600000000060000000000010500 .black) :=
  node_sound (es := [⟨⟨(3,5),(4,4),none⟩,some (position 0x40070c0060000600000000060000000000010500 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x70040000c0060000600000000060000000000010500 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x7000040000c0060000600000000060000000000010500 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000000000040000c0060000600000000060000000000010500 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000040000c0060000600000000060000000000010500 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700000000000040000c0060000600000000060000000000010500 .white)⟩]) (by decide) (.cons h5918 (.cons h5926 (.cons h5907 (.cons h5931 (.cons h5933 (.cons h5936 .nil))))))

theorem step5938 (h5937 : Safe .white (position 0x700040000c0060000600000000060000000000010500 .black)) : Safe .white (position 0x700040000c0060000600000000060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,0),none⟩,some (position 0x700040000c0060000600000000060000000000010500 .black)⟩]) (by decide) (.cons h5937 .nil)

theorem step5939 (h5917 : Safe .white (position 0x40070c0060000600000050060000000000010000 .black)) : Safe .white (position 0x40070c0060500600000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x40070c0060000600000050060000000000010000 .black)⟩]) (by decide) (.cons h5917 .nil)

theorem step5940 (h5889 : Safe .white (position 0x40000c0060070600000050060000000000010000 .white)) (h5915 : Safe .white (position 0x7000040000c0060000600000050060000000000010000 .white)) (h5916 : Safe .white (position 0x70000040000c0060000600000050060000000000010000 .white)) : Safe .white (position 0x40700c0060000600000050060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x40000c0060070600000050060000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000040000c0060000600000050060000000000010000 .white)⟩]) (by decide) (.cons h5889 (.cons h5915 (.cons h5916 .nil)))

theorem step5941 (h5940 : Safe .white (position 0x40700c0060000600000050060000000000010000 .black)) : Safe .white (position 0x40700c0060500600000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x40700c0060000600000050060000000000010000 .black)⟩]) (by decide) (.cons h5940 .nil)

theorem step5942  : Safe .white (position 0x70040000c0060000600000050060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessEarlierStrategy
