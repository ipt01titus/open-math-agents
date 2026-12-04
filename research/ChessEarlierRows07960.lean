import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step7960 (h7959 : Safe .white (position 0x5000000000c0060700000000006060004000000010000 .black)) : Safe .white (position 0xc0060705000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(4,5),none⟩,some (position 0x5000000000c0060700000000006060004000000010000 .black)⟩]) (by decide) (.cons h7959 .nil)

theorem step7961  : Safe .white (position 0x70000000000000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7962  : Safe .white (position 0x7000000000000060600c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7963 (h7941 : Safe .white (position 0x700c0060600000000006560004000000010000 .white)) (h7884 : Safe .white (position 0x7000000000c0060600000000006560004000000010000 .white)) (h7889 : Safe .white (position 0x700000000000c0060600000000006560004000000010000 .white)) (h7942 : Safe .white (position 0x700000000000000000c0060600000000006560004000000010000 .white)) (h7943 : Safe .white (position 0x7000000000000000000c0060600000000006560004000000010000 .white)) (h7961 : Safe .white (position 0x70000000000000000000c0060600000000006560004000000010000 .white)) (h7962 : Safe .white (position 0x7000000000000060600c00000006560004000000010000 .white)) : Safe .white (position 0x70000000000c0060600000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(5,4),none⟩,some (position 0x700c0060600000000006560004000000010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x7000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(5,5),(6,5),none⟩,some (position 0x700000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x700000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x7000000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x70000000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7000000000000060600c00000006560004000000010000 .white)⟩]) (by decide) (.cons h7941 (.cons h7884 (.cons h7889 (.cons h7942 (.cons h7943 (.cons h7961 (.cons h7962 .nil)))))))

theorem step7964 (h7963 : Safe .white (position 0x70000000000c0060600000000006560004000000010000 .black)) : Safe .white (position 0x70000000000c0060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x70000000000c0060600000000006560004000000010000 .black)⟩]) (by decide) (.cons h7963 .nil)

theorem step7965  : Safe .white (position 0x7000000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7966  : Safe .white (position 0x700000000000000000000c0060600000000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7967  : Safe .white (position 0x70000000000000060600c00000006560004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7968 (h7941 : Safe .white (position 0x700c0060600000000006560004000000010000 .white)) (h7888 : Safe .white (position 0x70000000000c0060600000000006560004000000010000 .white)) (h7965 : Safe .white (position 0x7000000000000c0060600000000006560004000000010000 .white)) (h7943 : Safe .white (position 0x7000000000000000000c0060600000000006560004000000010000 .white)) (h7961 : Safe .white (position 0x70000000000000000000c0060600000000006560004000000010000 .white)) (h7966 : Safe .white (position 0x700000000000000000000c0060600000000006560004000000010000 .white)) (h7967 : Safe .white (position 0x70000000000000060600c00000006560004000000010000 .white)) : Safe .white (position 0x700000000000c0060600000000006560004000000010000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x700c0060600000000006560004000000010000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x70000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x7000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x7000000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x70000000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x700000000000000000000c0060600000000006560004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000000000000060600c00000006560004000000010000 .white)⟩]) (by decide) (.cons h7941 (.cons h7888 (.cons h7965 (.cons h7943 (.cons h7961 (.cons h7966 (.cons h7967 .nil)))))))

theorem step7969 (h7968 : Safe .white (position 0x700000000000c0060600000000006560004000000010000 .black)) : Safe .white (position 0x700000000000c0060605000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x700000000000c0060600000000006560004000000010000 .black)⟩]) (by decide) (.cons h7968 .nil)

theorem step7970  : Safe .white (position 0x7000006060c000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7971 (h7953 : Safe .white (position 0xc0060675000000006060004000000010000 .white)) (h7960 : Safe .white (position 0xc0060705000000006060004000000010000 .white)) (h7964 : Safe .white (position 0x70000000000c0060605000000006060004000000010000 .white)) (h7969 : Safe .white (position 0x700000000000c0060605000000006060004000000010000 .white)) (h7970 : Safe .white (position 0x7000006060c000000006060004000000010000 .white)) : Safe .white (position 0x700c0060605000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc0060675000000006060004000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc0060705000000006060004000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000000000c0060605000000006060004000000010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x700000000000c0060605000000006060004000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x7000006060c000000006060004000000010000 .white)⟩]) (by decide) (.cons h7953 (.cons h7960 (.cons h7964 (.cons h7969 (.cons h7970 .nil)))))

theorem step7972 (h7971 : Safe .white (position 0x700c0060605000000006060004000000010000 .black)) : Safe .white (position 0x700c0060600000005006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,3),none⟩,some (position 0x700c0060605000000006060004000000010000 .black)⟩]) (by decide) (.cons h7971 .nil)

theorem step7973  : Safe .white (position 0x60670c00005006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7974 (h7924 : Safe .white (position 0xc0060600000005706060004000000010000 .white)) (h7918 : Safe .white (position 0xc0060700000005006060004000000010000 .white)) (h7949 : Safe .white (position 0x7c0060600000005006060004000000010000 .white)) (h7972 : Safe .white (position 0x700c0060600000005006060004000000010000 .white)) (h7973 : Safe .white (position 0x60670c00005006060004000000010000 .white)) : Safe .white (position 0xc0060670000005006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0xc0060600000005706060004000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0xc0060700000005006060004000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x7c0060600000005006060004000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x700c0060600000005006060004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60670c00005006060004000000010000 .white)⟩]) (by decide) (.cons h7924 (.cons h7918 (.cons h7949 (.cons h7972 (.cons h7973 .nil)))))

theorem step7975 (h7974 : Safe .white (position 0xc0060670000005006060004000000010000 .black)) : Safe .white (position 0xc0060670000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(5,2),none⟩,some (position 0xc0060670000005006060004000000010000 .black)⟩]) (by decide) (.cons h7974 .nil)

theorem step7976 (h7834 : Safe .white (position 0xc0060600000000006060004070005010000 .white)) (h7868 : Safe .white (position 0xc0060600000000007060004000005010000 .white)) (h7921 : Safe .white (position 0xc0060600000000706060004000005010000 .white)) (h7975 : Safe .white (position 0xc0060670000000006060004000005010000 .white)) : Safe .white (position 0xc0060600000000076060004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0xc0060600000000006060004070005010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0xc0060600000000007060004000005010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0xc0060600000000706060004000005010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0xc0060670000000006060004000005010000 .white)⟩]) (by decide) (.cons h7834 (.cons h7868 (.cons h7921 (.cons h7975 .nil))))

theorem step7977 (h7976 : Safe .white (position 0xc0060600000000076060004000005010000 .black)) : Safe .white (position 0x40000c0060600000000076060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0xc0060600000000076060004000005010000 .black)⟩]) (by decide) (.cons h7976 .nil)

theorem step7978 (h5663 : Safe .white (position 0x40000c0060600000000706560000000000010000 .black)) : Safe .white (position 0x40000c0060600000000706060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x40000c0060600000000706560000000000010000 .black)⟩]) (by decide) (.cons h5663 .nil)

theorem step7979  : Safe .white (position 0x40000c0060600700000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7980  : Safe .white (position 0x70040000c0060600000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7981  : Safe .white (position 0x700040000c0060600000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7982  : Safe .white (position 0x4000070060600c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7983  : Safe .white (position 0x7004000000060600c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7984  : Safe .white (position 0x70004000000060600c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7985 (h7982 : Safe .white (position 0x4000070060600c00000006060000500000010000 .white)) (h7983 : Safe .white (position 0x7004000000060600c00000006060000500000010000 .white)) (h7984 : Safe .white (position 0x70004000000060600c00000006060000500000010000 .white)) (h5797 : Safe .white (position 0x700004000000060600c00000006060000500000010000 .white)) : Safe .white (position 0x4000700060600c00000006060000500000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x4000070060600c00000006060000500000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x7004000000060600c00000006060000500000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x70004000000060600c00000006060000500000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x700004000000060600c00000006060000500000010000 .white)⟩]) (by decide) (.cons h7982 (.cons h7983 (.cons h7984 (.cons h5797 .nil))))

theorem step7986 (h7985 : Safe .white (position 0x4000700060600c00000006060000500000010000 .black)) : Safe .white (position 0x4000700060600c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x4000700060600c00000006060000500000010000 .black)⟩]) (by decide) (.cons h7985 .nil)

theorem step7987 (h7979 : Safe .white (position 0x40000c0060600700000006560000000000010000 .white)) (h5657 : Safe .white (position 0x40000c0060670000000006560000000000010000 .white)) (h7980 : Safe .white (position 0x70040000c0060600000000006560000000000010000 .white)) (h7981 : Safe .white (position 0x700040000c0060600000000006560000000000010000 .white)) (h5794 : Safe .white (position 0x7000040000c0060600000000006560000000000010000 .white)) (h7986 : Safe .white (position 0x4000700060600c00000006560000000000010000 .white)) : Safe .white (position 0x40007c0060600000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x40000c0060600700000006560000000000010000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0x40000c0060670000000006560000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x70040000c0060600000000006560000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700040000c0060600000000006560000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x7000040000c0060600000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000700060600c00000006560000000000010000 .white)⟩]) (by decide) (.cons h7979 (.cons h5657 (.cons h7980 (.cons h7981 (.cons h5794 (.cons h7986 .nil))))))

theorem step7988 (h7987 : Safe .white (position 0x40007c0060600000000006560000000000010000 .black)) : Safe .white (position 0x40007c0060600000000006060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x40007c0060600000000006560000000000010000 .black)⟩]) (by decide) (.cons h7987 .nil)

theorem step7989  : Safe .white (position 0x70000040000c0060600000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7990  : Safe .white (position 0x7000004000000060600c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7991 (h5660 : Safe .white (position 0x4000000060700c00000006060000500000010000 .white)) (h5797 : Safe .white (position 0x700004000000060600c00000006060000500000010000 .white)) (h7990 : Safe .white (position 0x7000004000000060600c00000006060000500000010000 .white)) : Safe .white (position 0x4070000060600c00000006060000500000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(5,3),none⟩,some (position 0x4000000060700c00000006060000500000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700004000000060600c00000006060000500000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000004000000060600c00000006060000500000010000 .white)⟩]) (by decide) (.cons h5660 (.cons h5797 (.cons h7990 .nil)))

theorem step7992 (h7991 : Safe .white (position 0x4070000060600c00000006060000500000010000 .black)) : Safe .white (position 0x4070000060600c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x4070000060600c00000006060000500000010000 .black)⟩]) (by decide) (.cons h7991 .nil)

theorem step7993 (h5657 : Safe .white (position 0x40000c0060670000000006560000000000010000 .white)) (h5658 : Safe .white (position 0x40000c0060700000000006560000000000010000 .white)) (h5794 : Safe .white (position 0x7000040000c0060600000000006560000000000010000 .white)) (h7989 : Safe .white (position 0x70000040000c0060600000000006560000000000010000 .white)) (h7992 : Safe .white (position 0x4070000060600c00000006560000000000010000 .white)) : Safe .white (position 0x40700c0060600000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x40000c0060670000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x40000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000040000c0060600000000006560000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000040000c0060600000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4070000060600c00000006560000000000010000 .white)⟩]) (by decide) (.cons h5657 (.cons h5658 (.cons h5794 (.cons h7989 (.cons h7992 .nil)))))

theorem step7994 (h7993 : Safe .white (position 0x40700c0060600000000006560000000000010000 .black)) : Safe .white (position 0x40700c0060600000000006060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x40700c0060600000000006560000000000010000 .black)⟩]) (by decide) (.cons h7993 .nil)

theorem step7995  : Safe .white (position 0x60600c00000706060004000000010500 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7996  : Safe .white (position 0x700060600c00000006060004000000010500 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7997  : Safe .white (position 0x70000060600c00000006060004000000010500 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step7998 (h7995 : Safe .white (position 0x60600c00000706060004000000010500 .white)) (h5698 : Safe .white (position 0x60700c00000006060004000000010500 .white)) (h7996 : Safe .white (position 0x700060600c00000006060004000000010500 .white)) (h7997 : Safe .white (position 0x70000060600c00000006060004000000010500 .white)) : Safe .white (position 0x60670c00000006060004000000010500 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x60600c00000706060004000000010500 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x60700c00000006060004000000010500 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x700060600c00000006060004000000010500 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x70000060600c00000006060004000000010500 .white)⟩]) (by decide) (.cons h7995 (.cons h5698 (.cons h7996 (.cons h7997 .nil))))

theorem step7999 (h7998 : Safe .white (position 0x60670c00000006060004000000010500 .black)) : Safe .white (position 0x4000000060670c00000006060000000000010500 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x60670c00000006060004000000010500 .black)⟩]) (by decide) (.cons h7998 .nil)

theorem step8000 (h7978 : Safe .white (position 0x40000c0060600000000706060000000000010500 .white)) (h5696 : Safe .white (position 0x40000c0060700000000006060000000000010500 .white)) (h7988 : Safe .white (position 0x40007c0060600000000006060000000000010500 .white)) (h7994 : Safe .white (position 0x40700c0060600000000006060000000000010500 .white)) (h7999 : Safe .white (position 0x4000000060670c00000006060000000000010500 .white)) : Safe .white (position 0x40000c0060670000000006060000000000010500 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0060600000000706060000000000010500 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x40000c0060700000000006060000000000010500 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x40007c0060600000000006060000000000010500 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0060600000000006060000000000010500 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060670c00000006060000000000010500 .white)⟩]) (by decide) (.cons h7978 (.cons h5696 (.cons h7988 (.cons h7994 (.cons h7999 .nil)))))

theorem step8001 (h8000 : Safe .white (position 0x40000c0060670000000006060000000000010500 .black)) : Safe .white (position 0x40000c0060670000000006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,0),none⟩,some (position 0x40000c0060670000000006060000000000010500 .black)⟩]) (by decide) (.cons h8000 .nil)

theorem step8002 (h5807 : Safe .white (position 0x400000000000000000000060600c00000076060005000000010000 .white)) (h5809 : Safe .white (position 0x400000000000000000000060600c00007006060005000000010000 .white)) (h6212 : Safe .white (position 0x400000000000000000000060670c00000006060005000000010000 .white)) : Safe .white (position 0x400000000000000000000060600c00000706060005000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x400000000000000000000060600c00000076060005000000010000 .white)⟩, ⟨⟨(4,2),(5,2),none⟩,some (position 0x400000000000000000000060600c00007006060005000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x400000000000000000000060670c00000006060005000000010000 .white)⟩]) (by decide) (.cons h5807 (.cons h5809 (.cons h6212 .nil)))

theorem step8003 (h8002 : Safe .white (position 0x400000000000000000000060600c00000706060005000000010000 .black)) : Safe .white (position 0x4000000060600c00000706060005000000010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(5,6),none⟩,some (position 0x400000000000000000000060600c00000706060005000000010000 .black)⟩]) (by decide) (.cons h8002 .nil)

theorem step8004 (h5689 : Safe .white (position 0x40000c0060600000000076060005000000010000 .white)) (h8001 : Safe .white (position 0x40000c0060670000000006060005000000010000 .white)) (h8003 : Safe .white (position 0x4000000060600c00000706060005000000010000 .white)) : Safe .white (position 0x40000c0060600000000706060005000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x40000c0060600000000076060005000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x40000c0060670000000006060005000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060600c00000706060005000000010000 .white)⟩]) (by decide) (.cons h5689 (.cons h8001 (.cons h8003 .nil)))

theorem step8005 (h8004 : Safe .white (position 0x40000c0060600000000706060005000000010000 .black)) : Safe .white (position 0x40000c0060600000000706060000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(4,1),none⟩,some (position 0x40000c0060600000000706060005000000010000 .black)⟩]) (by decide) (.cons h8004 .nil)

theorem step8006  : Safe .white (position 0x60600c00000706060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8007 (h8006 : Safe .white (position 0x60600c00000706060004000005010000 .white)) (h6149 : Safe .white (position 0x60700c00000006060004000005010000 .white)) (h6426 : Safe .white (position 0x700060600c00000006060004000005010000 .white)) (h6427 : Safe .white (position 0x70000060600c00000006060004000005010000 .white)) : Safe .white (position 0x60670c00000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x60600c00000706060004000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x60700c00000006060004000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x700060600c00000006060004000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x70000060600c00000006060004000005010000 .white)⟩]) (by decide) (.cons h8006 (.cons h6149 (.cons h6426 (.cons h6427 .nil))))

theorem step8008 (h8007 : Safe .white (position 0x60670c00000006060004000005010000 .black)) : Safe .white (position 0x4000000060670c00000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x60670c00000006060004000005010000 .black)⟩]) (by decide) (.cons h8007 .nil)

theorem step8009 (h7977 : Safe .white (position 0x40000c0060600000000076060000000005010000 .white)) (h8005 : Safe .white (position 0x40000c0060600000000706060000000005010000 .white)) (h6007 : Safe .white (position 0x40000c0060700000000006060000000005010000 .white)) (h6328 : Safe .white (position 0x40007c0060600000000006060000000005010000 .white)) (h6394 : Safe .white (position 0x40700c0060600000000006060000000005010000 .white)) (h8008 : Safe .white (position 0x4000000060670c00000006060000000005010000 .white)) : Safe .white (position 0x40000c0060670000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000c0060600000000076060000000005010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0060600000000706060000000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x40000c0060700000000006060000000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x40007c0060600000000006060000000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0060600000000006060000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060670c00000006060000000005010000 .white)⟩]) (by decide) (.cons h7977 (.cons h8005 (.cons h6007 (.cons h6328 (.cons h6394 (.cons h8008 .nil))))))

theorem step8010 (h8009 : Safe .white (position 0x40000c0060670000000006060000000005010000 .black)) : Safe .white (position 0xc0000c0060670000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x40000c0060670000000006060000000005010000 .black)⟩]) (by decide) (.cons h8009 .nil)

theorem step8011  : Safe .white (position 0x5000040000c0060000000000006060000000000010070 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8012  : Safe .white (position 0x5000040000c0060000000000006060000000000010700 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8013  : Safe .white (position 0x5000040000c0060000000000006060000007000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8014  : Safe .white (position 0x5000040000c0060000000000006760000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8015  : Safe .white (position 0x5000040000c0060000000000076060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8016  : Safe .white (position 0x500000000000060000c00000006060004000000010070 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8017  : Safe .white (position 0x500000000000060000c00000006060004000000010700 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8018  : Safe .white (position 0x500000000000060000c00000006060004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8019  : Safe .white (position 0x500000000000060000c00000006760004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8020  : Safe .white (position 0x500000000000060000c00000007060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8021 (h8016 : Safe .white (position 0x500000000000060000c00000006060004000000010070 .white)) (h8017 : Safe .white (position 0x500000000000060000c00000006060004000000010700 .white)) (h8018 : Safe .white (position 0x500000000000060000c00000006060004007000010000 .white)) (h8019 : Safe .white (position 0x500000000000060000c00000006760004000000010000 .white)) (h8020 : Safe .white (position 0x500000000000060000c00000007060004000000010000 .white)) : Safe .white (position 0x500000000000060000c00000006060004070000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x500000000000060000c00000006060004000000010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x500000000000060000c00000006060004000000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x500000000000060000c00000006060004007000010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x500000000000060000c00000006760004000000010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0x500000000000060000c00000007060004000000010000 .white)⟩]) (by decide) (.cons h8016 (.cons h8017 (.cons h8018 (.cons h8019 (.cons h8020 .nil)))))

theorem step8022 (h8021 : Safe .white (position 0x500000000000060000c00000006060004070000010000 .black)) : Safe .white (position 0x500004000000060000c00000006060000070000010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x500000000000060000c00000006060004070000010000 .black)⟩]) (by decide) (.cons h8021 .nil)

theorem step8023 (h8011 : Safe .white (position 0x5000040000c0060000000000006060000000000010070 .white)) (h8012 : Safe .white (position 0x5000040000c0060000000000006060000000000010700 .white)) (h8013 : Safe .white (position 0x5000040000c0060000000000006060000007000010000 .white)) (h8014 : Safe .white (position 0x5000040000c0060000000000006760000000000010000 .white)) (h5831 : Safe .white (position 0x5000040000c0060000000000007060000000000010000 .white)) (h8015 : Safe .white (position 0x5000040000c0060000000000076060000000000010000 .white)) (h8022 : Safe .white (position 0x500004000000060000c00000006060000070000010000 .white)) : Safe .white (position 0x5000040000c0060000000000006060000070000010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x5000040000c0060000000000006060000000000010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x5000040000c0060000000000006060000000000010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x5000040000c0060000000000006060000007000010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x5000040000c0060000000000006760000000000010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0x5000040000c0060000000000007060000000000010000 .white)⟩, ⟨⟨(2,1),(3,2),none⟩,some (position 0x5000040000c0060000000000076060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x500004000000060000c00000006060000070000010000 .white)⟩]) (by decide) (.cons h8011 (.cons h8012 (.cons h8013 (.cons h8014 (.cons h5831 (.cons h8015 (.cons h8022 .nil)))))))

theorem step8024 (h8023 : Safe .white (position 0x5000040000c0060000000000006060000070000010000 .black)) : Safe .white (position 0x40000c0060500000000006060000070000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(4,5),none⟩,some (position 0x5000040000c0060000000000006060000070000010000 .black)⟩]) (by decide) (.cons h8023 .nil)

theorem step8025  : Safe .white (position 0x5000040000c0060000000000000060000007000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8026  : Safe .white (position 0x5000040000c0060000000000000060000070000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8027  : Safe .white (position 0x500000000000060000c00000000060004007000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8028  : Safe .white (position 0x500000000000060000c00000000060004070000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8029  : Safe .white (position 0x500000000000060000c00000000760004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8030 (h8027 : Safe .white (position 0x500000000000060000c00000000060004007000010000 .white)) (h8028 : Safe .white (position 0x500000000000060000c00000000060004070000010000 .white)) (h8029 : Safe .white (position 0x500000000000060000c00000000760004000000010000 .white)) : Safe .white (position 0x500000000000060000c00000007060004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x500000000000060000c00000000060004007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x500000000000060000c00000000060004070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x500000000000060000c00000000760004000000010000 .white)⟩]) (by decide) (.cons h8027 (.cons h8028 (.cons h8029 .nil)))

theorem step8031 (h8030 : Safe .white (position 0x500000000000060000c00000007060004000000010000 .black)) : Safe .white (position 0x500004000000060000c00000007060000000000010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x500000000000060000c00000007060004000000010000 .black)⟩]) (by decide) (.cons h8030 .nil)

theorem step8032 (h8025 : Safe .white (position 0x5000040000c0060000000000000060000007000010000 .white)) (h8026 : Safe .white (position 0x5000040000c0060000000000000060000070000010000 .white)) (h5830 : Safe .white (position 0x5000040000c0060000000000000760000000000010000 .white)) (h5832 : Safe .white (position 0x5000040000c0060000000000070060000000000010000 .white)) (h5824 : Safe .white (position 0x5000040000c0060000700000000060000000000010000 .white)) (h8031 : Safe .white (position 0x500004000000060000c00000007060000000000010000 .white)) : Safe .white (position 0x5000040000c0060000000000007060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x5000040000c0060000000000000060000007000010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x5000040000c0060000000000000060000070000010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x5000040000c0060000000000000760000000000010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x5000040000c0060000000000070060000000000010000 .white)⟩, ⟨⟨(2,2),(2,3),none⟩,some (position 0x5000040000c0060000700000000060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x500004000000060000c00000007060000000000010000 .white)⟩]) (by decide) (.cons h8025 (.cons h8026 (.cons h5830 (.cons h5832 (.cons h5824 (.cons h8031 .nil))))))

theorem step8033 (h8032 : Safe .white (position 0x5000040000c0060000000000007060000000000010000 .black)) : Safe .white (position 0x40000c0060500000000007060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(4,5),none⟩,some (position 0x5000040000c0060000000000007060000000000010000 .black)⟩]) (by decide) (.cons h8032 .nil)

theorem step8034  : Safe .white (position 0x500000000000060070c00000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8035 (h8034 : Safe .white (position 0x500000000000060070c00000006060004000000010000 .white)) : Safe .white (position 0x500000000000060000c00000706060004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0x500000000000060070c00000006060004000000010000 .white)⟩]) (by decide) (.cons h8034 .nil)

theorem step8036 (h8035 : Safe .white (position 0x500000000000060000c00000706060004000000010000 .black)) : Safe .white (position 0x500004000000060000c00000706060000000000010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x500000000000060000c00000706060004000000010000 .black)⟩]) (by decide) (.cons h8035 .nil)

theorem step8037 (h8015 : Safe .white (position 0x5000040000c0060000000000076060000000000010000 .white)) (h5789 : Safe .white (position 0x5000040000c0060070000000006060000000000010000 .white)) (h8036 : Safe .white (position 0x500004000000060000c00000706060000000000010000 .white)) : Safe .white (position 0x5000040000c0060000000000706060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x5000040000c0060000000000076060000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x5000040000c0060070000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x500004000000060000c00000706060000000000010000 .white)⟩]) (by decide) (.cons h8015 (.cons h5789 (.cons h8036 .nil)))

theorem step8038 (h8037 : Safe .white (position 0x5000040000c0060000000000706060000000000010000 .black)) : Safe .white (position 0x40000c0060500000000706060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(4,5),none⟩,some (position 0x5000040000c0060000000000706060000000000010000 .black)⟩]) (by decide) (.cons h8037 .nil)

theorem step8039  : Safe .white (position 0x5000040000c7060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8040  : Safe .white (position 0x5000040007c0060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8041 (h8014 : Safe .white (position 0x5000040000c0060000000000006760000000000010000 .white)) (h5831 : Safe .white (position 0x5000040000c0060000000000007060000000000010000 .white)) (h8015 : Safe .white (position 0x5000040000c0060000000000076060000000000010000 .white)) (h8039 : Safe .white (position 0x5000040000c7060000000000006060000000000010000 .white)) (h8040 : Safe .white (position 0x5000040007c0060000000000006060000000000010000 .white)) : Safe .white (position 0x5000040000c0060000700000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,3),(1,2),none⟩,some (position 0x5000040000c0060000000000006760000000000010000 .white)⟩, ⟨⟨(2,3),(2,2),none⟩,some (position 0x5000040000c0060000000000007060000000000010000 .white)⟩, ⟨⟨(2,3),(3,2),none⟩,some (position 0x5000040000c0060000000000076060000000000010000 .white)⟩, ⟨⟨(2,3),(1,4),none⟩,some (position 0x5000040000c7060000000000006060000000000010000 .white)⟩, ⟨⟨(2,3),(3,4),none⟩,some (position 0x5000040007c0060000000000006060000000000010000 .white)⟩]) (by decide) (.cons h8014 (.cons h5831 (.cons h8015 (.cons h8039 (.cons h8040 .nil)))))

theorem step8042 (h8041 : Safe .white (position 0x5000040000c0060000700000006060000000000010000 .black)) : Safe .white (position 0x40000c0060500700000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(4,5),none⟩,some (position 0x5000040000c0060000700000006060000000000010000 .black)⟩]) (by decide) (.cons h8041 .nil)

theorem step8043  : Safe .white (position 0x500000000000060000c00000706060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8044  : Safe .white (position 0x500000000700060000c00000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8045  : Safe .white (position 0x500000007000060000c00000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8046  : Safe .white (position 0x500000070000060000c00000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8047 (h8043 : Safe .white (position 0x500000000000060000c00000706060004000000010000 .white)) (h8044 : Safe .white (position 0x500000000700060000c00000006060004000000010000 .white)) (h8045 : Safe .white (position 0x500000007000060000c00000006060004000000010000 .white)) (h8046 : Safe .white (position 0x500000070000060000c00000006060004000000010000 .white)) : Safe .white (position 0x500000000000060070c00000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x500000000000060000c00000706060004000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x500000000700060000c00000006060004000000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x500000007000060000c00000006060004000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x500000070000060000c00000006060004000000010000 .white)⟩]) (by decide) (.cons h8043 (.cons h8044 (.cons h8045 (.cons h8046 .nil))))

theorem step8048 (h8047 : Safe .white (position 0x500000000000060070c00000006060004000000010000 .black)) : Safe .white (position 0x500004000000060070c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x500000000000060070c00000006060004000000010000 .black)⟩]) (by decide) (.cons h8047 .nil)

theorem step8049 (h8015 : Safe .white (position 0x5000040000c0060000000000076060000000000010000 .white)) (h5787 : Safe .white (position 0x5000040000c0060000000000706060000000000010000 .white)) (h8040 : Safe .white (position 0x5000040007c0060000000000006060000000000010000 .white)) (h5790 : Safe .white (position 0x5000040070c0060000000000006060000000000010000 .white)) (h5791 : Safe .white (position 0x5000040700c0060000000000006060000000000010000 .white)) (h8048 : Safe .white (position 0x500004000000060070c00000006060000000000010000 .white)) : Safe .white (position 0x5000040000c0060070000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x5000040000c0060000000000076060000000000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x5000040000c0060000000000706060000000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x5000040007c0060000000000006060000000000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x5000040070c0060000000000006060000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x5000040700c0060000000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x500004000000060070c00000006060000000000010000 .white)⟩]) (by decide) (.cons h8015 (.cons h5787 (.cons h8040 (.cons h5790 (.cons h5791 (.cons h8048 .nil))))))

theorem step8050 (h8049 : Safe .white (position 0x5000040000c0060070000000006060000000000010000 .black)) : Safe .white (position 0x40000c0060570000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(4,5),none⟩,some (position 0x5000040000c0060070000000006060000000000010000 .black)⟩]) (by decide) (.cons h8049 .nil)

theorem step8051 (h8024 : Safe .white (position 0x40000c0060500000000006060000070000010000 .white)) (h8033 : Safe .white (position 0x40000c0060500000000007060000000000010000 .white)) (h8038 : Safe .white (position 0x40000c0060500000000706060000000000010000 .white)) (h8042 : Safe .white (position 0x40000c0060500700000006060000000000010000 .white)) (h8050 : Safe .white (position 0x40000c0060570000000006060000000000010000 .white)) : Safe .white (position 0x40000c0060500000000076060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x40000c0060500000000006060000070000010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x40000c0060500000000007060000000000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x40000c0060500000000706060000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060500700000006060000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x40000c0060570000000006060000000000010000 .white)⟩]) (by decide) (.cons h8024 (.cons h8033 (.cons h8038 (.cons h8042 (.cons h8050 .nil)))))

theorem step8052 (h8051 : Safe .white (position 0x40000c0060500000000076060000000000010000 .black)) : Safe .white (position 0x40000c0060000000000076060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(5,3),none⟩,some (position 0x40000c0060500000000076060000000000010000 .black)⟩]) (by decide) (.cons h8051 .nil)

theorem step8053  : Safe .white (position 0x400000000000000000000060000c00000076060005000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8054  : Safe .white (position 0x400000000000000000000060000c00007006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8055  : Safe .white (position 0x400000000000000000000060070c00000006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step8056 (h8053 : Safe .white (position 0x400000000000000000000060000c00000076060005000000010000 .white)) (h8054 : Safe .white (position 0x400000000000000000000060000c00007006060005000000010000 .white)) (h8055 : Safe .white (position 0x400000000000000000000060070c00000006060005000000010000 .white)) : Safe .white (position 0x400000000000000000000060000c00000706060005000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x400000000000000000000060000c00000076060005000000010000 .white)⟩, ⟨⟨(4,2),(5,2),none⟩,some (position 0x400000000000000000000060000c00007006060005000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x400000000000000000000060070c00000006060005000000010000 .white)⟩]) (by decide) (.cons h8053 (.cons h8054 (.cons h8055 .nil)))

theorem step8057 (h8056 : Safe .white (position 0x400000000000000000000060000c00000706060005000000010000 .black)) : Safe .white (position 0x4000000060000c00000706060005000000010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(5,6),none⟩,some (position 0x400000000000000000000060000c00000706060005000000010000 .black)⟩]) (by decide) (.cons h8056 .nil)

theorem step8058 (h8052 : Safe .white (position 0x40000c0060000000000076060005000000010000 .white)) (h5922 : Safe .white (position 0x40000c0060070000000006060005000000010000 .white)) (h8057 : Safe .white (position 0x4000000060000c00000706060005000000010000 .white)) : Safe .white (position 0x40000c0060000000000706060005000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x40000c0060000000000076060005000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x40000c0060070000000006060005000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060000c00000706060005000000010000 .white)⟩]) (by decide) (.cons h8052 (.cons h5922 (.cons h8057 .nil)))

theorem step8059 (h8058 : Safe .white (position 0x40000c0060000000000706060005000000010000 .black)) : Safe .white (position 0x40000c0060000000000706060000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(4,1),none⟩,some (position 0x40000c0060000000000706060005000000010000 .black)⟩]) (by decide) (.cons h8058 .nil)

end ChessEarlierStrategy
