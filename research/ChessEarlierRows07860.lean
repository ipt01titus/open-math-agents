import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step7860  : Safe .white (position 0xc0760650000000000060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7861  : Safe .white (position 0x60650c07000000060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7862 (h7816 : Safe .white (position 0xc0060650000000000070004000000010000 .white)) (h7799 : Safe .white (position 0xc0060650000000000760004000000010000 .white)) (h7860 : Safe .white (position 0xc0760650000000000060004000000010000 .white)) (h7861 : Safe .white (position 0x60650c07000000060004000000010000 .white)) : Safe .white (position 0xc0060650007000000060004000000010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0xc0060650000000000070004000000010000 .white)⟩, ⟨⟨(0,3),(1,2),none⟩,some (position 0xc0060650000000000760004000000010000 .white)⟩, ⟨⟨(0,3),(0,4),none⟩,some (position 0xc0760650000000000060004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60650c07000000060004000000010000 .white)⟩]) (by decide) (.cons h7816 (.cons h7799 (.cons h7860 (.cons h7861 .nil))))

theorem step7863 (h7862 : Safe .white (position 0xc0060650007000000060004000000010000 .black)) : Safe .white (position 0xc0060600007000000060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0xc0060650007000000060004000000010000 .black)⟩]) (by decide) (.cons h7862 .nil)

theorem step7864 (h7845 : Safe .white (position 0xc0060600000000000060004500700010000 .white)) (h7819 : Safe .white (position 0xc0060600000000000060004507000010000 .white)) (h7822 : Safe .white (position 0xc0060600000000000060004570000010000 .white)) (h7853 : Safe .white (position 0xc0060600000000000070004500000010000 .white)) (h7802 : Safe .white (position 0xc0060600000000007060004500000010000 .white)) (h7863 : Safe .white (position 0xc0060600007000000060004500000010000 .white)) : Safe .white (position 0xc0060600000000000760004500000010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0xc0060600000000000060004500700010000 .white)⟩, ⟨⟨(1,2),(1,1),none⟩,some (position 0xc0060600000000000060004507000010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0xc0060600000000000060004570000010000 .white)⟩, ⟨⟨(1,2),(0,2),none⟩,some (position 0xc0060600000000000070004500000010000 .white)⟩, ⟨⟨(1,2),(2,2),none⟩,some (position 0xc0060600000000007060004500000010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0xc0060600007000000060004500000010000 .white)⟩]) (by decide) (.cons h7845 (.cons h7819 (.cons h7822 (.cons h7853 (.cons h7802 (.cons h7863 .nil))))))

theorem step7865 (h7864 : Safe .white (position 0xc0060600000000000760004500000010000 .black)) : Safe .white (position 0xc0060600000005000760004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0060600000000000760004500000010000 .black)⟩]) (by decide) (.cons h7864 .nil)

theorem step7866  : Safe .white (position 0x60600c00005007060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7867 (h7856 : Safe .white (position 0xc0060600000005000060004007000010000 .white)) (h7859 : Safe .white (position 0xc0060600000005000060004070000010000 .white)) (h7865 : Safe .white (position 0xc0060600000005000760004000000010000 .white)) (h7866 : Safe .white (position 0x60600c00005007060004000000010000 .white)) : Safe .white (position 0xc0060600000005007060004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0xc0060600000005000060004007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0xc0060600000005000060004070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0xc0060600000005000760004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60600c00005007060004000000010000 .white)⟩]) (by decide) (.cons h7856 (.cons h7859 (.cons h7865 (.cons h7866 .nil))))

theorem step7868 (h7867 : Safe .white (position 0xc0060600000005007060004000000010000 .black)) : Safe .white (position 0xc0060600000000007060004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(5,2),none⟩,some (position 0xc0060600000005007060004000000010000 .black)⟩]) (by decide) (.cons h7867 .nil)

theorem step7869  : Safe .white (position 0xc0060670000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7870  : Safe .white (position 0xc0060700000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7871  : Safe .white (position 0x60600c00000706560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7872 (h7869 : Safe .white (position 0xc0060670000000006560004000000010000 .white)) (h7870 : Safe .white (position 0xc0060700000000006560004000000010000 .white)) (h7871 : Safe .white (position 0x60600c00000706560004000000010000 .white)) : Safe .white (position 0xc0060600000000706560004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0xc0060670000000006560004000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0xc0060700000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60600c00000706560004000000010000 .white)⟩]) (by decide) (.cons h7869 (.cons h7870 (.cons h7871 .nil)))

theorem step7873 (h7872 : Safe .white (position 0xc0060600000000706560004000000010000 .black)) : Safe .white (position 0xc0060600000000706060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0xc0060600000000706560004000000010000 .black)⟩]) (by decide) (.cons h7872 .nil)

theorem step7874  : Safe .white (position 0xc0060000000000706560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7875  : Safe .white (position 0xc0060000000070006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7876  : Safe .white (position 0xc0060070000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7877  : Safe .white (position 0x70c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7878  : Safe .white (position 0x700c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7879  : Safe .white (position 0x60700c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7880 (h7874 : Safe .white (position 0xc0060000000000706560004000000010000 .white)) (h7875 : Safe .white (position 0xc0060000000070006560004000000010000 .white)) (h7876 : Safe .white (position 0xc0060070000000006560004000000010000 .white)) (h7877 : Safe .white (position 0x70c0060000000000006560004000000010000 .white)) (h7878 : Safe .white (position 0x700c0060000000000006560004000000010000 .white)) (h7879 : Safe .white (position 0x60700c00000006560004000000010000 .white)) : Safe .white (position 0xc0060700000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc0060000000000706560004000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc0060000000070006560004000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc0060070000000006560004000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x70c0060000000000006560004000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x700c0060000000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60700c00000006560004000000010000 .white)⟩]) (by decide) (.cons h7874 (.cons h7875 (.cons h7876 (.cons h7877 (.cons h7878 (.cons h7879 .nil))))))

theorem step7881 (h7880 : Safe .white (position 0xc0060700000000006560004000000010000 .black)) : Safe .white (position 0xc0060700000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0xc0060700000000006560004000000010000 .black)⟩]) (by decide) (.cons h7880 .nil)

theorem step7882  : Safe .white (position 0x70000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7883  : Safe .white (position 0x700000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7884  : Safe .white (position 0x7000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7885  : Safe .white (position 0x700060600c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7886 (h7869 : Safe .white (position 0xc0060670000000006560004000000010000 .white)) (h7882 : Safe .white (position 0x70000000c0060600000000006560004000000010000 .white)) (h7883 : Safe .white (position 0x700000000c0060600000000006560004000000010000 .white)) (h7884 : Safe .white (position 0x7000000000c0060600000000006560004000000010000 .white)) (h7885 : Safe .white (position 0x700060600c00000006560004000000010000 .white)) : Safe .white (position 0x7c0060600000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0xc0060670000000006560004000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x70000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x7000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700060600c00000006560004000000010000 .white)⟩]) (by decide) (.cons h7869 (.cons h7882 (.cons h7883 (.cons h7884 (.cons h7885 .nil)))))

theorem step7887 (h7886 : Safe .white (position 0x7c0060600000000006560004000000010000 .black)) : Safe .white (position 0x7c0060600000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x7c0060600000000006560004000000010000 .black)⟩]) (by decide) (.cons h7886 .nil)

theorem step7888  : Safe .white (position 0x70000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7889  : Safe .white (position 0x700000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7890  : Safe .white (position 0x70000060600c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7891 (h7869 : Safe .white (position 0xc0060670000000006560004000000010000 .white)) (h7870 : Safe .white (position 0xc0060700000000006560004000000010000 .white)) (h7884 : Safe .white (position 0x7000000000c0060600000000006560004000000010000 .white)) (h7888 : Safe .white (position 0x70000000000c0060600000000006560004000000010000 .white)) (h7889 : Safe .white (position 0x700000000000c0060600000000006560004000000010000 .white)) (h7890 : Safe .white (position 0x70000060600c00000006560004000000010000 .white)) : Safe .white (position 0x700c0060600000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc0060670000000006560004000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc0060700000000006560004000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x700000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000060600c00000006560004000000010000 .white)⟩]) (by decide) (.cons h7869 (.cons h7870 (.cons h7884 (.cons h7888 (.cons h7889 (.cons h7890 .nil))))))

theorem step7892 (h7891 : Safe .white (position 0x700c0060600000000006560004000000010000 .black)) : Safe .white (position 0x700c0060600000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x700c0060600000000006560004000000010000 .black)⟩]) (by decide) (.cons h7891 .nil)

theorem step7893 (h7873 : Safe .white (position 0xc0060600000000706060004500000010000 .white)) (h7881 : Safe .white (position 0xc0060700000000006060004500000010000 .white)) (h7887 : Safe .white (position 0x7c0060600000000006060004500000010000 .white)) (h7892 : Safe .white (position 0x700c0060600000000006060004500000010000 .white)) : Safe .white (position 0xc0060670000000006060004500000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0xc0060600000000706060004500000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0xc0060700000000006060004500000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x7c0060600000000006060004500000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x700c0060600000000006060004500000010000 .white)⟩]) (by decide) (.cons h7873 (.cons h7881 (.cons h7887 (.cons h7892 .nil))))

theorem step7894 (h7893 : Safe .white (position 0xc0060670000000006060004500000010000 .black)) : Safe .white (position 0xc0060670000005006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0060670000000006060004500000010000 .black)⟩]) (by decide) (.cons h7893 .nil)

theorem step7895  : Safe .white (position 0x60000c00000706560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7896 (h7876 : Safe .white (position 0xc0060070000000006560004000000010000 .white)) (h7870 : Safe .white (position 0xc0060700000000006560004000000010000 .white)) (h7895 : Safe .white (position 0x60000c00000706560004000000010000 .white)) : Safe .white (position 0xc0060000000000706560004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0xc0060070000000006560004000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0xc0060700000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60000c00000706560004000000010000 .white)⟩]) (by decide) (.cons h7876 (.cons h7870 (.cons h7895 .nil)))

theorem step7897 (h7896 : Safe .white (position 0xc0060000000000706560004000000010000 .black)) : Safe .white (position 0xc0060000000000706060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0xc0060000000000706560004000000010000 .black)⟩]) (by decide) (.cons h7896 .nil)

theorem step7898  : Safe .white (position 0xc0060050000000006060704000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7899  : Safe .white (position 0xc0060050000000006067004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7900  : Safe .white (position 0xc0060050000700006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7901  : Safe .white (position 0xc0060750000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7902  : Safe .white (position 0xc0070050000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7903 (h7898 : Safe .white (position 0xc0060050000000006060704000000010000 .white)) (h7899 : Safe .white (position 0xc0060050000000006067004000000010000 .white)) (h7900 : Safe .white (position 0xc0060050000700006060004000000010000 .white)) (h7901 : Safe .white (position 0xc0060750000000006060004000000010000 .white)) (h7902 : Safe .white (position 0xc0070050000000006060004000000010000 .white)) : Safe .white (position 0xc0060050000070006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0xc0060050000000006060704000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0xc0060050000000006067004000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0xc0060050000700006060004000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc0060750000000006060004000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc0070050000000006060004000000010000 .white)⟩]) (by decide) (.cons h7898 (.cons h7899 (.cons h7900 (.cons h7901 (.cons h7902 .nil)))))

theorem step7904 (h7903 : Safe .white (position 0xc0060050000070006060004000000010000 .black)) : Safe .white (position 0xc0060000000070006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0xc0060050000070006060004000000010000 .black)⟩]) (by decide) (.cons h7903 .nil)

theorem step7905  : Safe .white (position 0x7c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7906  : Safe .white (position 0x700000000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7907  : Safe .white (position 0x7000000000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7908  : Safe .white (position 0x70000000000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7909  : Safe .white (position 0x7000060000c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7910 (h7876 : Safe .white (position 0xc0060070000000006560004000000010000 .white)) (h7870 : Safe .white (position 0xc0060700000000006560004000000010000 .white)) (h7905 : Safe .white (position 0x7c0060000000000006560004000000010000 .white)) (h7878 : Safe .white (position 0x700c0060000000000006560004000000010000 .white)) (h7906 : Safe .white (position 0x700000000c0060000000000006560004000000010000 .white)) (h7907 : Safe .white (position 0x7000000000c0060000000000006560004000000010000 .white)) (h7908 : Safe .white (position 0x70000000000c0060000000000006560004000000010000 .white)) (h7909 : Safe .white (position 0x7000060000c00000006560004000000010000 .white)) : Safe .white (position 0x70c0060000000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0xc0060070000000006560004000000010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0xc0060700000000006560004000000010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0x7c0060000000000006560004000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x700c0060000000000006560004000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x700000000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x7000000000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x70000000000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7000060000c00000006560004000000010000 .white)⟩]) (by decide) (.cons h7876 (.cons h7870 (.cons h7905 (.cons h7878 (.cons h7906 (.cons h7907 (.cons h7908 (.cons h7909 .nil))))))))

theorem step7911 (h7910 : Safe .white (position 0x70c0060000000000006560004000000010000 .black)) : Safe .white (position 0x70c0060000000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x70c0060000000000006560004000000010000 .black)⟩]) (by decide) (.cons h7910 .nil)

theorem step7912  : Safe .white (position 0x700000000000c0060000000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7913  : Safe .white (position 0x70000060000c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7914 (h7876 : Safe .white (position 0xc0060070000000006560004000000010000 .white)) (h7870 : Safe .white (position 0xc0060700000000006560004000000010000 .white)) (h7877 : Safe .white (position 0x70c0060000000000006560004000000010000 .white)) (h7907 : Safe .white (position 0x7000000000c0060000000000006560004000000010000 .white)) (h7908 : Safe .white (position 0x70000000000c0060000000000006560004000000010000 .white)) (h7912 : Safe .white (position 0x700000000000c0060000000000006560004000000010000 .white)) (h7913 : Safe .white (position 0x70000060000c00000006560004000000010000 .white)) : Safe .white (position 0x700c0060000000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc0060070000000006560004000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc0060700000000006560004000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x70c0060000000000006560004000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000000000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000000000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x700000000000c0060000000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000060000c00000006560004000000010000 .white)⟩]) (by decide) (.cons h7876 (.cons h7870 (.cons h7877 (.cons h7907 (.cons h7908 (.cons h7912 (.cons h7913 .nil)))))))

theorem step7915 (h7914 : Safe .white (position 0x700c0060000000000006560004000000010000 .black)) : Safe .white (position 0x700c0060000000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x700c0060000000000006560004000000010000 .black)⟩]) (by decide) (.cons h7914 .nil)

theorem step7916  : Safe .white (position 0x60700c00000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7917 (h7897 : Safe .white (position 0xc0060000000000706060004500000010000 .white)) (h7904 : Safe .white (position 0xc0060000000070006060004500000010000 .white)) (h7911 : Safe .white (position 0x70c0060000000000006060004500000010000 .white)) (h7915 : Safe .white (position 0x700c0060000000000006060004500000010000 .white)) (h7916 : Safe .white (position 0x60700c00000006060004500000010000 .white)) : Safe .white (position 0xc0060700000000006060004500000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc0060000000000706060004500000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc0060000000070006060004500000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x70c0060000000000006060004500000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x700c0060000000000006060004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60700c00000006060004500000010000 .white)⟩]) (by decide) (.cons h7897 (.cons h7904 (.cons h7911 (.cons h7915 (.cons h7916 .nil)))))

theorem step7918 (h7917 : Safe .white (position 0xc0060700000000006060004500000010000 .black)) : Safe .white (position 0xc0060700000005006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0060700000000006060004500000010000 .black)⟩]) (by decide) (.cons h7917 .nil)

theorem step7919  : Safe .white (position 0x60600c00005706060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7920 (h7894 : Safe .white (position 0xc0060670000005006060004000000010000 .white)) (h7918 : Safe .white (position 0xc0060700000005006060004000000010000 .white)) (h7919 : Safe .white (position 0x60600c00005706060004000000010000 .white)) : Safe .white (position 0xc0060600000005706060004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0xc0060670000005006060004000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0xc0060700000005006060004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60600c00005706060004000000010000 .white)⟩]) (by decide) (.cons h7894 (.cons h7918 (.cons h7919 .nil)))

theorem step7921 (h7920 : Safe .white (position 0xc0060600000005706060004000000010000 .black)) : Safe .white (position 0xc0060600000000706060004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(5,2),none⟩,some (position 0xc0060600000005706060004000000010000 .black)⟩]) (by decide) (.cons h7920 .nil)

theorem step7922  : Safe .white (position 0x60600c00000706060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7923 (h7881 : Safe .white (position 0xc0060700000000006060004500000010000 .white)) (h7922 : Safe .white (position 0x60600c00000706060004500000010000 .white)) : Safe .white (position 0xc0060600000000706060004500000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(5,3),none⟩,some (position 0xc0060700000000006060004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60600c00000706060004500000010000 .white)⟩]) (by decide) (.cons h7881 (.cons h7922 .nil))

theorem step7924 (h7923 : Safe .white (position 0xc0060600000000706060004500000010000 .black)) : Safe .white (position 0xc0060600000005706060004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0xc0060600000000706060004500000010000 .black)⟩]) (by decide) (.cons h7923 .nil)

theorem step7925  : Safe .white (position 0x7c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7926  : Safe .white (position 0x7000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7927  : Safe .white (position 0x700000000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7928  : Safe .white (position 0x7000000000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7929  : Safe .white (position 0x70000000000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7930  : Safe .white (position 0x7000000000060600c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7931 (h7925 : Safe .white (position 0x7c0060600000000006560004000000010000 .white)) (h7926 : Safe .white (position 0x7000000c0060600000000006560004000000010000 .white)) (h7883 : Safe .white (position 0x700000000c0060600000000006560004000000010000 .white)) (h7927 : Safe .white (position 0x700000000000000c0060600000000006560004000000010000 .white)) (h7928 : Safe .white (position 0x7000000000000000c0060600000000006560004000000010000 .white)) (h7929 : Safe .white (position 0x70000000000000000c0060600000000006560004000000010000 .white)) (h7930 : Safe .white (position 0x7000000000060600c00000006560004000000010000 .white)) : Safe .white (position 0x70000000c0060600000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(3,4),none⟩,some (position 0x7c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x7000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x700000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x700000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x7000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x70000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7000000000060600c00000006560004000000010000 .white)⟩]) (by decide) (.cons h7925 (.cons h7926 (.cons h7883 (.cons h7927 (.cons h7928 (.cons h7929 (.cons h7930 .nil)))))))

theorem step7932 (h7931 : Safe .white (position 0x70000000c0060600000000006560004000000010000 .black)) : Safe .white (position 0x70000000c0060600000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x70000000c0060600000000006560004000000010000 .black)⟩]) (by decide) (.cons h7931 .nil)

theorem step7933  : Safe .white (position 0x7c0060650000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7934  : Safe .white (position 0x70000000c0060650000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7935  : Safe .white (position 0x7000000000c0060650000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7936  : Safe .white (position 0x7000000000000000c0060650000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7937  : Safe .white (position 0x70000000000000000c0060650000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7938  : Safe .white (position 0x700000000000000000c0060650000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7939 (h7933 : Safe .white (position 0x7c0060650000000006060004000000010000 .white)) (h7934 : Safe .white (position 0x70000000c0060650000000006060004000000010000 .white)) (h7935 : Safe .white (position 0x7000000000c0060650000000006060004000000010000 .white)) (h7936 : Safe .white (position 0x7000000000000000c0060650000000006060004000000010000 .white)) (h7937 : Safe .white (position 0x70000000000000000c0060650000000006060004000000010000 .white)) (h7938 : Safe .white (position 0x700000000000000000c0060650000000006060004000000010000 .white)) : Safe .white (position 0x700000000c0060650000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0x7c0060650000000006060004000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x70000000c0060650000000006060004000000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x7000000000c0060650000000006060004000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000000000000000c0060650000000006060004000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000000000c0060650000000006060004000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700000000000000000c0060650000000006060004000000010000 .white)⟩]) (by decide) (.cons h7933 (.cons h7934 (.cons h7935 (.cons h7936 (.cons h7937 (.cons h7938 .nil))))))

theorem step7940 (h7939 : Safe .white (position 0x700000000c0060650000000006060004000000010000 .black)) : Safe .white (position 0x700000000c0060600000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(4,3),none⟩,some (position 0x700000000c0060650000000006060004000000010000 .black)⟩]) (by decide) (.cons h7939 .nil)

theorem step7941  : Safe .white (position 0x700c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7942  : Safe .white (position 0x700000000000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7943  : Safe .white (position 0x7000000000000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7944  : Safe .white (position 0x700000000000060600c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7945 (h7925 : Safe .white (position 0x7c0060600000000006560004000000010000 .white)) (h7941 : Safe .white (position 0x700c0060600000000006560004000000010000 .white)) (h7883 : Safe .white (position 0x700000000c0060600000000006560004000000010000 .white)) (h7888 : Safe .white (position 0x70000000000c0060600000000006560004000000010000 .white)) (h7929 : Safe .white (position 0x70000000000000000c0060600000000006560004000000010000 .white)) (h7942 : Safe .white (position 0x700000000000000000c0060600000000006560004000000010000 .white)) (h7943 : Safe .white (position 0x7000000000000000000c0060600000000006560004000000010000 .white)) (h7944 : Safe .white (position 0x700000000000060600c00000006560004000000010000 .white)) : Safe .white (position 0x7000000000c0060600000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0x7c0060600000000006560004000000010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x700c0060600000000006560004000000010000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x700000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x70000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x70000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x700000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x7000000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700000000000060600c00000006560004000000010000 .white)⟩]) (by decide) (.cons h7925 (.cons h7941 (.cons h7883 (.cons h7888 (.cons h7929 (.cons h7942 (.cons h7943 (.cons h7944 .nil))))))))

theorem step7946 (h7945 : Safe .white (position 0x7000000000c0060600000000006560004000000010000 .black)) : Safe .white (position 0x7000000000c0060600000000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x7000000000c0060600000000006560004000000010000 .black)⟩]) (by decide) (.cons h7945 .nil)

theorem step7947  : Safe .white (position 0x700060600c00000006060004500000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7948 (h7932 : Safe .white (position 0x70000000c0060600000000006060004500000010000 .white)) (h7940 : Safe .white (position 0x700000000c0060600000000006060004500000010000 .white)) (h7946 : Safe .white (position 0x7000000000c0060600000000006060004500000010000 .white)) (h7947 : Safe .white (position 0x700060600c00000006060004500000010000 .white)) : Safe .white (position 0x7c0060600000000006060004500000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,5),none⟩,some (position 0x70000000c0060600000000006060004500000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700000000c0060600000000006060004500000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x7000000000c0060600000000006060004500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700060600c00000006060004500000010000 .white)⟩]) (by decide) (.cons h7932 (.cons h7940 (.cons h7946 (.cons h7947 .nil))))

theorem step7949 (h7948 : Safe .white (position 0x7c0060600000000006060004500000010000 .black)) : Safe .white (position 0x7c0060600000005006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x7c0060600000000006060004500000010000 .black)⟩]) (by decide) (.cons h7948 .nil)

theorem step7950  : Safe .white (position 0xc0060600000000706560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7951  : Safe .white (position 0x60670c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7952 (h7950 : Safe .white (position 0xc0060600000000706560004000000010000 .white)) (h7870 : Safe .white (position 0xc0060700000000006560004000000010000 .white)) (h7925 : Safe .white (position 0x7c0060600000000006560004000000010000 .white)) (h7941 : Safe .white (position 0x700c0060600000000006560004000000010000 .white)) (h7951 : Safe .white (position 0x60670c00000006560004000000010000 .white)) : Safe .white (position 0xc0060670000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0xc0060600000000706560004000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0xc0060700000000006560004000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x7c0060600000000006560004000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x700c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60670c00000006560004000000010000 .white)⟩]) (by decide) (.cons h7950 (.cons h7870 (.cons h7925 (.cons h7941 (.cons h7951 .nil)))))

theorem step7953 (h7952 : Safe .white (position 0xc0060670000000006560004000000010000 .black)) : Safe .white (position 0xc0060675000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0xc0060670000000006560004000000010000 .black)⟩]) (by decide) (.cons h7952 .nil)

theorem step7954  : Safe .white (position 0x5000000000c0060000000000706060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7955  : Safe .white (position 0x5000000000c0060000000070006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7956  : Safe .white (position 0x5000000000c0060070000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7957  : Safe .white (position 0x5000000070c0060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7958  : Safe .white (position 0x5000000700c0060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7959 (h7954 : Safe .white (position 0x5000000000c0060000000000706060004000000010000 .white)) (h7955 : Safe .white (position 0x5000000000c0060000000070006060004000000010000 .white)) (h7956 : Safe .white (position 0x5000000000c0060070000000006060004000000010000 .white)) (h7957 : Safe .white (position 0x5000000070c0060000000000006060004000000010000 .white)) (h7958 : Safe .white (position 0x5000000700c0060000000000006060004000000010000 .white)) : Safe .white (position 0x5000000000c0060700000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x5000000000c0060000000000706060004000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x5000000000c0060000000070006060004000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x5000000000c0060070000000006060004000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x5000000070c0060000000000006060004000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x5000000700c0060000000000006060004000000010000 .white)⟩]) (by decide) (.cons h7954 (.cons h7955 (.cons h7956 (.cons h7957 (.cons h7958 .nil)))))

end ChessEarlierStrategy
