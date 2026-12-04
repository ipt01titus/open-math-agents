import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step9934 (h9933 : Safe .white (position 0x700000000000000040000c0c60600006000006000000100005000000 .black)) : Safe .white (position 0x700000000000000040000c0c60600006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(4,0),(3,1),none⟩,some (position 0x700000000000000040000c0c60600006000006000000100005000000 .black)⟩]) (by decide) (.cons h9933 .nil)

theorem step9935 (h9077 : Safe .white (position 0x40700c0c60600006000006000000000005010000 .white)) (h9509 : Safe .white (position 0x70000c0c60600006000006000000000005010000 .white)) (h9637 : Safe .white (position 0x70000040000c0c60600006000006000000000005010000 .white)) (h9782 : Safe .white (position 0x7000000040000c0c60600006000006000000000005010000 .white)) (h9930 : Safe .white (position 0x70000000000000040000c0c60600006000006000000000005010000 .white)) (h9934 : Safe .white (position 0x700000000000000040000c0c60600006000006000000000005010000 .white)) : Safe .white (position 0x700000040000c0c60600006000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x40700c0c60600006000006000000000005010000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x70000c0c60600006000006000000000005010000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x70000040000c0c60600006000006000000000005010000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x7000000040000c0c60600006000006000000000005010000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x70000000000000040000c0c60600006000006000000000005010000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x700000000000000040000c0c60600006000006000000000005010000 .white)⟩]) (by decide) (.cons h9077 (.cons h9509 (.cons h9637 (.cons h9782 (.cons h9930 (.cons h9934 .nil))))))

theorem step9936 (h9935 : Safe .white (position 0x700000040000c0c60600006000006000000000005010000 .black)) : Safe .white (position 0x7000000c0000c0c60600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x700000040000c0c60600006000006000000000005010000 .black)⟩]) (by decide) (.cons h9935 .nil)

theorem step9937 (h7669 : Safe .white (position 0x7040000c0c60600606000000500000000000010000 .black)) : Safe .white (position 0x7040000c0c60600006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(2,3),none⟩,some (position 0x7040000c0c60600606000000500000000000010000 .black)⟩]) (by decide) (.cons h7669 .nil)

theorem step9938 (h947 : Safe .white (position 0x7000000004000000c60600006000006500000000000010000 .black)) : Safe .white (position 0x7000000004000050c60600006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x7000000004000000c60600006000006500000000000010000 .black)⟩]) (by decide) (.cons h947 .nil)

theorem step9939 (h938 : Safe .white (position 0x7000000004000000c60600006000006500000000000010000 .white)) (h939 : Safe .white (position 0x70000000004000000c60600006000006500000000000010000 .white)) (h946 : Safe .white (position 0x7000000000000000004000000c60600006000006500000000000010000 .white)) : Safe .white (position 0x700000000000000004000000c60600006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,7),(0,6),none⟩,some (position 0x7000000004000000c60600006000006500000000000010000 .white)⟩, ⟨⟨(0,7),(1,6),none⟩,some (position 0x70000000004000000c60600006000006500000000000010000 .white)⟩, ⟨⟨(0,7),(1,7),none⟩,some (position 0x7000000000000000004000000c60600006000006500000000000010000 .white)⟩]) (by decide) (.cons h938 (.cons h939 (.cons h946 .nil)))

theorem step9940 (h9939 : Safe .white (position 0x700000000000000004000000c60600006000006500000000000010000 .black)) : Safe .white (position 0x700000000000000004000050c60600006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x700000000000000004000000c60600006000006500000000000010000 .black)⟩]) (by decide) (.cons h9939 .nil)

theorem step9941 (h8883 : Safe .white (position 0x704000050c60600006000006000000000000010000 .white)) (h8884 : Safe .white (position 0x7004000050c60600006000006000000000000010000 .white)) (h9938 : Safe .white (position 0x7000000004000050c60600006000006000000000000010000 .white)) (h8894 : Safe .white (position 0x700000000004000050c60600006000006000000000000010000 .white)) (h9940 : Safe .white (position 0x700000000000000004000050c60600006000006000000000000010000 .white)) (h8886 : Safe .white (position 0x7000000000000000004000050c60600006000006000000000000010000 .white)) (h8888 : Safe .white (position 0x70000000000000000004000050c60600006000006000000000000010000 .white)) : Safe .white (position 0x70000000004000050c60600006000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,6),(1,5),none⟩,some (position 0x704000050c60600006000006000000000000010000 .white)⟩, ⟨⟨(1,6),(2,5),none⟩,some (position 0x7004000050c60600006000006000000000000010000 .white)⟩, ⟨⟨(1,6),(0,6),none⟩,some (position 0x7000000004000050c60600006000006000000000000010000 .white)⟩, ⟨⟨(1,6),(2,6),none⟩,some (position 0x700000000004000050c60600006000006000000000000010000 .white)⟩, ⟨⟨(1,6),(0,7),none⟩,some (position 0x700000000000000004000050c60600006000006000000000000010000 .white)⟩, ⟨⟨(1,6),(1,7),none⟩,some (position 0x7000000000000000004000050c60600006000006000000000000010000 .white)⟩, ⟨⟨(1,6),(2,7),none⟩,some (position 0x70000000000000000004000050c60600006000006000000000000010000 .white)⟩]) (by decide) (.cons h8883 (.cons h8884 (.cons h9938 (.cons h8894 (.cons h9940 (.cons h8886 (.cons h8888 .nil)))))))

theorem step9942 (h9941 : Safe .white (position 0x70000000004000050c60600006000006000000000000010000 .black)) : Safe .white (position 0x700000000040000c0c60600006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x70000000004000050c60600006000006000000000000010000 .black)⟩]) (by decide) (.cons h9941 .nil)

theorem step9943  : Safe .white (position 0x704000000560600c06000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9944 (h8774 : Safe .white (position 0x4000070560600c06000006000000000000010000 .white)) (h8880 : Safe .white (position 0x4000700560600c06000006000000000000010000 .white)) (h9943 : Safe .white (position 0x704000000560600c06000006000000000000010000 .white)) (h8758 : Safe .white (position 0x70004000000560600c06000006000000000000010000 .white)) (h8901 : Safe .white (position 0x700000000004000000560600c06000006000000000000010000 .white)) (h8902 : Safe .white (position 0x7000000000004000000560600c06000006000000000000010000 .white)) : Safe .white (position 0x7004000000560600c06000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(2,4),none⟩,some (position 0x4000070560600c06000006000000000000010000 .white)⟩, ⟨⟨(2,5),(3,4),none⟩,some (position 0x4000700560600c06000006000000000000010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x704000000560600c06000006000000000000010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x70004000000560600c06000006000000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x700000000004000000560600c06000006000000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x7000000000004000000560600c06000006000000000000010000 .white)⟩]) (by decide) (.cons h8774 (.cons h8880 (.cons h9943 (.cons h8758 (.cons h8901 (.cons h8902 .nil))))))

theorem step9945 (h9944 : Safe .white (position 0x7004000000560600c06000006000000000000010000 .black)) : Safe .white (position 0x7004000000c60600c06000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x7004000000560600c06000006000000000000010000 .black)⟩]) (by decide) (.cons h9944 .nil)

theorem step9946 (h8882 : Safe .white (position 0x40007c0c60600006000006500000000000010000 .white)) (h9937 : Safe .white (position 0x7040000c0c60600006000006500000000000010000 .white)) (h8760 : Safe .white (position 0x700040000c0c60600006000006500000000000010000 .white)) (h9942 : Safe .white (position 0x700000000040000c0c60600006000006500000000000010000 .white)) (h8893 : Safe .white (position 0x7000000000040000c0c60600006000006500000000000010000 .white)) (h8896 : Safe .white (position 0x70000000000040000c0c60600006000006500000000000010000 .white)) (h9945 : Safe .white (position 0x7004000000c60600c06000006500000000000010000 .white)) : Safe .white (position 0x70040000c0c60600006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(3,4),none⟩,some (position 0x40007c0c60600006000006500000000000010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x7040000c0c60600006000006500000000000010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x700040000c0c60600006000006500000000000010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x700000000040000c0c60600006000006500000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x7000000000040000c0c60600006000006500000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x70000000000040000c0c60600006000006500000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7004000000c60600c06000006500000000000010000 .white)⟩]) (by decide) (.cons h8882 (.cons h9937 (.cons h8760 (.cons h9942 (.cons h8893 (.cons h8896 (.cons h9945 .nil)))))))

theorem step9947 (h9946 : Safe .white (position 0x70040000c0c60600006000006500000000000010000 .black)) : Safe .white (position 0x70040000c0c60600006000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x70040000c0c60600006000006500000000000010000 .black)⟩]) (by decide) (.cons h9946 .nil)

theorem step9948 (h8906 : Safe .white (position 0x700040000c0c60600006000006500000000000010000 .black)) : Safe .white (position 0x700040000c0c60600006000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x700040000c0c60600006000006500000000000010000 .black)⟩]) (by decide) (.cons h8906 .nil)

theorem step9949 (h9517 : Safe .white (position 0x7000040000c0c60600006000006500000000000010000 .black)) : Safe .white (position 0x7000040000c0c60600006000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x7000040000c0c60600006000006500000000000010000 .black)⟩]) (by decide) (.cons h9517 .nil)

theorem step9950  : Safe .white (position 0x400000000007000000000c60600506000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9951 (h9950 : Safe .white (position 0x400000000007000000000c60600506000006000000000000010000 .white)) : Safe .white (position 0x400000000000000000070c60600506000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,4),(2,5),none⟩,some (position 0x400000000007000000000c60600506000006000000000000010000 .white)⟩]) (by decide) (.cons h9950 .nil)

theorem step9952 (h9951 : Safe .white (position 0x400000000000000000070c60600506000006000000000000010000 .black)) : Safe .white (position 0x400000000000000000070c60600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,some (position 0x400000000000000000070c60600506000006000000000000010000 .black)⟩]) (by decide) (.cons h9951 .nil)

theorem step9953  : Safe .white (position 0x400000000000000000070c60600506000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9954  : Safe .white (position 0x400070000000000000000c60600506000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9955  : Safe .white (position 0x400700000000000000000c60600506000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9956  : Safe .white (position 0x407000000000000000000c60600506000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9957 (h9953 : Safe .white (position 0x400000000000000000070c60600506000006000000000000010000 .white)) (h9954 : Safe .white (position 0x400070000000000000000c60600506000006000000000000010000 .white)) (h9955 : Safe .white (position 0x400700000000000000000c60600506000006000000000000010000 .white)) (h9956 : Safe .white (position 0x407000000000000000000c60600506000006000000000000010000 .white)) : Safe .white (position 0x400000000007000000000c60600506000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(2,4),none⟩,some (position 0x400000000000000000070c60600506000006000000000000010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x400070000000000000000c60600506000006000000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x400700000000000000000c60600506000006000000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x407000000000000000000c60600506000006000000000000010000 .white)⟩]) (by decide) (.cons h9953 (.cons h9954 (.cons h9955 (.cons h9956 .nil))))

theorem step9958 (h9957 : Safe .white (position 0x400000000007000000000c60600506000006000000000000010000 .black)) : Safe .white (position 0x400000000007000000000c60600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,some (position 0x400000000007000000000c60600506000006000000000000010000 .black)⟩]) (by decide) (.cons h9957 .nil)

theorem step9959  : Safe .white (position 0x470000000000000000000c60600506000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9960 (h9953 : Safe .white (position 0x400000000000000000070c60600506000006000000000000010000 .white)) (h9950 : Safe .white (position 0x400000000007000000000c60600506000006000000000000010000 .white)) (h9955 : Safe .white (position 0x400700000000000000000c60600506000006000000000000010000 .white)) (h9956 : Safe .white (position 0x407000000000000000000c60600506000006000000000000010000 .white)) (h9959 : Safe .white (position 0x470000000000000000000c60600506000006000000000000010000 .white)) : Safe .white (position 0x400000000070000000000c60600506000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(2,4),none⟩,some (position 0x400000000000000000070c60600506000006000000000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x400000000007000000000c60600506000006000000000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x400700000000000000000c60600506000006000000000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x407000000000000000000c60600506000006000000000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x470000000000000000000c60600506000006000000000000010000 .white)⟩]) (by decide) (.cons h9953 (.cons h9950 (.cons h9955 (.cons h9956 (.cons h9959 .nil)))))

theorem step9961 (h9960 : Safe .white (position 0x400000000070000000000c60600506000006000000000000010000 .black)) : Safe .white (position 0x400000000070000000000c60600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,some (position 0x400000000070000000000c60600506000006000000000000010000 .black)⟩]) (by decide) (.cons h9960 .nil)

theorem step9962 (h9952 : Safe .white (position 0x400000000000000000070c60600c06000006000000500000010000 .white)) (h9958 : Safe .white (position 0x400000000007000000000c60600c06000006000000500000010000 .white)) (h9961 : Safe .white (position 0x400000000070000000000c60600c06000006000000500000010000 .white)) : Safe .white (position 0x400000000000000000700c60600c06000006000000500000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x400000000000000000070c60600c06000006000000500000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x400000000007000000000c60600c06000006000000500000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x400000000070000000000c60600c06000006000000500000010000 .white)⟩]) (by decide) (.cons h9952 (.cons h9958 (.cons h9961 .nil)))

theorem step9963 (h9962 : Safe .white (position 0x400000000000000000700c60600c06000006000000500000010000 .black)) : Safe .white (position 0x4000700c60600c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(5,6),none⟩,some (position 0x400000000000000000700c60600c06000006000000500000010000 .black)⟩]) (by decide) (.cons h9962 .nil)

theorem step9964 (h9947 : Safe .white (position 0x70040000c0c60600006000006000000500000010000 .white)) (h9948 : Safe .white (position 0x700040000c0c60600006000006000000500000010000 .white)) (h9949 : Safe .white (position 0x7000040000c0c60600006000006000000500000010000 .white)) (h9963 : Safe .white (position 0x4000700c60600c06000006000000500000010000 .white)) : Safe .white (position 0x40007c0c60600006000006000000500000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,5),none⟩,some (position 0x70040000c0c60600006000006000000500000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700040000c0c60600006000006000000500000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x7000040000c0c60600006000006000000500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000700c60600c06000006000000500000010000 .white)⟩]) (by decide) (.cons h9947 (.cons h9948 (.cons h9949 (.cons h9963 .nil))))

theorem step9965 (h9964 : Safe .white (position 0x40007c0c60600006000006000000500000010000 .black)) : Safe .white (position 0x40007c0c60600006005006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x40007c0c60600006000006000000500000010000 .black)⟩]) (by decide) (.cons h9964 .nil)

theorem step9966  : Safe .white (position 0xc0060070006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9967  : Safe .white (position 0xc0060700006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9968  : Safe .white (position 0x60000c06000706500004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9969 (h9966 : Safe .white (position 0xc0060070006000006500004000000010000 .white)) (h9967 : Safe .white (position 0xc0060700006000006500004000000010000 .white)) (h9968 : Safe .white (position 0x60000c06000706500004000000010000 .white)) : Safe .white (position 0xc0060000006000706500004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0xc0060070006000006500004000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0xc0060700006000006500004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60000c06000706500004000000010000 .white)⟩]) (by decide) (.cons h9966 (.cons h9967 (.cons h9968 .nil)))

theorem step9970 (h9969 : Safe .white (position 0xc0060000006000706500004000000010000 .black)) : Safe .white (position 0xc0560000006000706000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0xc0060000006000706500004000000010000 .black)⟩]) (by decide) (.cons h9969 .nil)

theorem step9971  : Safe .white (position 0xc0060000006000006500704000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9972  : Safe .white (position 0xc0060000006000006507004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9973  : Safe .white (position 0xc0060000006700006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9974  : Safe .white (position 0xc0070000006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9975  : Safe .white (position 0x60000c06070006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9976 (h9971 : Safe .white (position 0xc0060000006000006500704000000010000 .white)) (h9972 : Safe .white (position 0xc0060000006000006507004000000010000 .white)) (h9973 : Safe .white (position 0xc0060000006700006500004000000010000 .white)) (h9967 : Safe .white (position 0xc0060700006000006500004000000010000 .white)) (h9974 : Safe .white (position 0xc0070000006000006500004000000010000 .white)) (h9975 : Safe .white (position 0x60000c06070006500004000000010000 .white)) : Safe .white (position 0xc0060000006070006500004000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0xc0060000006000006500704000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0xc0060000006000006507004000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0xc0060000006700006500004000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0xc0060700006000006500004000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0xc0070000006000006500004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60000c06070006500004000000010000 .white)⟩]) (by decide) (.cons h9971 (.cons h9972 (.cons h9973 (.cons h9967 (.cons h9974 (.cons h9975 .nil))))))

theorem step9977 (h9976 : Safe .white (position 0xc0060000006070006500004000000010000 .black)) : Safe .white (position 0xc0560000006070006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0xc0060000006070006500004000000010000 .black)⟩]) (by decide) (.cons h9976 .nil)

theorem step9978  : Safe .white (position 0xc0060000006000706500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9979  : Safe .white (position 0x7c0060000006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9980  : Safe .white (position 0x70c0060000006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9981  : Safe .white (position 0x700c0060000006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9982  : Safe .white (position 0x60070c06000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9983 (h9978 : Safe .white (position 0xc0060000006000706500004000000010000 .white)) (h9967 : Safe .white (position 0xc0060700006000006500004000000010000 .white)) (h9979 : Safe .white (position 0x7c0060000006000006500004000000010000 .white)) (h9980 : Safe .white (position 0x70c0060000006000006500004000000010000 .white)) (h9981 : Safe .white (position 0x700c0060000006000006500004000000010000 .white)) (h9982 : Safe .white (position 0x60070c06000006500004000000010000 .white)) : Safe .white (position 0xc0060070006000006500004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0xc0060000006000706500004000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0xc0060700006000006500004000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x7c0060000006000006500004000000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x70c0060000006000006500004000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x700c0060000006000006500004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60070c06000006500004000000010000 .white)⟩]) (by decide) (.cons h9978 (.cons h9967 (.cons h9979 (.cons h9980 (.cons h9981 (.cons h9982 .nil))))))

theorem step9984 (h9983 : Safe .white (position 0xc0060070006000006500004000000010000 .black)) : Safe .white (position 0xc0560070006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0xc0060070006000006500004000000010000 .black)⟩]) (by decide) (.cons h9983 .nil)

theorem step9985  : Safe .white (position 0x700000000c0060000006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9986  : Safe .white (position 0x7000000000c0060000006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9987  : Safe .white (position 0x70000000000c0060000006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9988  : Safe .white (position 0x7000060000c06000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9989 (h9966 : Safe .white (position 0xc0060070006000006500004000000010000 .white)) (h9967 : Safe .white (position 0xc0060700006000006500004000000010000 .white)) (h9979 : Safe .white (position 0x7c0060000006000006500004000000010000 .white)) (h9981 : Safe .white (position 0x700c0060000006000006500004000000010000 .white)) (h9985 : Safe .white (position 0x700000000c0060000006000006500004000000010000 .white)) (h9986 : Safe .white (position 0x7000000000c0060000006000006500004000000010000 .white)) (h9987 : Safe .white (position 0x70000000000c0060000006000006500004000000010000 .white)) (h9988 : Safe .white (position 0x7000060000c06000006500004000000010000 .white)) : Safe .white (position 0x70c0060000006000006500004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0xc0060070006000006500004000000010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0xc0060700006000006500004000000010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0x7c0060000006000006500004000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x700c0060000006000006500004000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x700000000c0060000006000006500004000000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x7000000000c0060000006000006500004000000010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x70000000000c0060000006000006500004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7000060000c06000006500004000000010000 .white)⟩]) (by decide) (.cons h9966 (.cons h9967 (.cons h9979 (.cons h9981 (.cons h9985 (.cons h9986 (.cons h9987 (.cons h9988 .nil))))))))

theorem step9990 (h9989 : Safe .white (position 0x70c0060000006000006500004000000010000 .black)) : Safe .white (position 0x70c0560000006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x70c0060000006000006500004000000010000 .black)⟩]) (by decide) (.cons h9989 .nil)

theorem step9991  : Safe .white (position 0x700000000000c0060000006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9992  : Safe .white (position 0x70000060000c06000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9993 (h9966 : Safe .white (position 0xc0060070006000006500004000000010000 .white)) (h9967 : Safe .white (position 0xc0060700006000006500004000000010000 .white)) (h9980 : Safe .white (position 0x70c0060000006000006500004000000010000 .white)) (h9986 : Safe .white (position 0x7000000000c0060000006000006500004000000010000 .white)) (h9987 : Safe .white (position 0x70000000000c0060000006000006500004000000010000 .white)) (h9991 : Safe .white (position 0x700000000000c0060000006000006500004000000010000 .white)) (h9992 : Safe .white (position 0x70000060000c06000006500004000000010000 .white)) : Safe .white (position 0x700c0060000006000006500004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc0060070006000006500004000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc0060700006000006500004000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x70c0060000006000006500004000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000000000c0060000006000006500004000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000000000c0060000006000006500004000000010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x700000000000c0060000006000006500004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000060000c06000006500004000000010000 .white)⟩]) (by decide) (.cons h9966 (.cons h9967 (.cons h9980 (.cons h9986 (.cons h9987 (.cons h9991 (.cons h9992 .nil)))))))

theorem step9994 (h9993 : Safe .white (position 0x700c0060000006000006500004000000010000 .black)) : Safe .white (position 0x700c0560000006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x700c0060000006000006500004000000010000 .black)⟩]) (by decide) (.cons h9993 .nil)

theorem step9995  : Safe .white (position 0x560700c06000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9996 (h9970 : Safe .white (position 0xc0560000006000706000004000000010000 .white)) (h9977 : Safe .white (position 0xc0560000006070006000004000000010000 .white)) (h9984 : Safe .white (position 0xc0560070006000006000004000000010000 .white)) (h9990 : Safe .white (position 0x70c0560000006000006000004000000010000 .white)) (h9994 : Safe .white (position 0x700c0560000006000006000004000000010000 .white)) (h9995 : Safe .white (position 0x560700c06000006000004000000010000 .white)) : Safe .white (position 0xc0560700006000006000004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc0560000006000706000004000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc0560000006070006000004000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc0560070006000006000004000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x70c0560000006000006000004000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x700c0560000006000006000004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x560700c06000006000004000000010000 .white)⟩]) (by decide) (.cons h9970 (.cons h9977 (.cons h9984 (.cons h9990 (.cons h9994 (.cons h9995 .nil))))))

theorem step9997 (h9996 : Safe .white (position 0xc0560700006000006000004000000010000 .black)) : Safe .white (position 0xc0c60700506000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(0,4),none⟩,some (position 0xc0560700006000006000004000000010000 .black)⟩]) (by decide) (.cons h9996 .nil)

theorem step9998  : Safe .white (position 0xc0060600006000706500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step9999  : Safe .white (position 0x7c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10000  : Safe .white (position 0x700c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10001  : Safe .white (position 0x60670c06000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10002 (h9998 : Safe .white (position 0xc0060600006000706500004000000010000 .white)) (h9967 : Safe .white (position 0xc0060700006000006500004000000010000 .white)) (h9999 : Safe .white (position 0x7c0060600006000006500004000000010000 .white)) (h10000 : Safe .white (position 0x700c0060600006000006500004000000010000 .white)) (h10001 : Safe .white (position 0x60670c06000006500004000000010000 .white)) : Safe .white (position 0xc0060670006000006500004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0xc0060600006000706500004000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0xc0060700006000006500004000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x7c0060600006000006500004000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x700c0060600006000006500004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60670c06000006500004000000010000 .white)⟩]) (by decide) (.cons h9998 (.cons h9967 (.cons h9999 (.cons h10000 (.cons h10001 .nil)))))

theorem step10003 (h10002 : Safe .white (position 0xc0060670006000006500004000000010000 .black)) : Safe .white (position 0xc0560670006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0xc0060670006000006500004000000010000 .black)⟩]) (by decide) (.cons h10002 .nil)

theorem step10004  : Safe .white (position 0x500000000000007c0060600006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10005  : Safe .white (position 0x500000070000000c0060600006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10006  : Safe .white (position 0x500007000000000c0060600006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10007  : Safe .white (position 0x7500000000000000c0060600006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10008  : Safe .white (position 0x70500000000000000c0060600006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10009  : Safe .white (position 0x700500000000000000c0060600006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10010 (h10004 : Safe .white (position 0x500000000000007c0060600006000006000004000000010000 .white)) (h10005 : Safe .white (position 0x500000070000000c0060600006000006000004000000010000 .white)) (h10006 : Safe .white (position 0x500007000000000c0060600006000006000004000000010000 .white)) (h10007 : Safe .white (position 0x7500000000000000c0060600006000006000004000000010000 .white)) (h10008 : Safe .white (position 0x70500000000000000c0060600006000006000004000000010000 .white)) (h10009 : Safe .white (position 0x700500000000000000c0060600006000006000004000000010000 .white)) : Safe .white (position 0x500000700000000c0060600006000006000004000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0x500000000000007c0060600006000006000004000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x500000070000000c0060600006000006000004000000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x500007000000000c0060600006000006000004000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7500000000000000c0060600006000006000004000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70500000000000000c0060600006000006000004000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700500000000000000c0060600006000006000004000000010000 .white)⟩]) (by decide) (.cons h10004 (.cons h10005 (.cons h10006 (.cons h10007 (.cons h10008 (.cons h10009 .nil))))))

theorem step10011 (h10010 : Safe .white (position 0x500000700000000c0060600006000006000004000000010000 .black)) : Safe .white (position 0x700000000c0560600006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,6),none⟩,some (position 0x500000700000000c0060600006000006000004000000010000 .black)⟩]) (by decide) (.cons h10010 .nil)

theorem step10012  : Safe .white (position 0x700000000c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10013  : Safe .white (position 0x70000000000c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10014  : Safe .white (position 0x70000000000000000c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10015  : Safe .white (position 0x700000000000000000c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10016  : Safe .white (position 0x7000000000000000000c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10017  : Safe .white (position 0x700000000000060600c06000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10018 (h9999 : Safe .white (position 0x7c0060600006000006500004000000010000 .white)) (h10000 : Safe .white (position 0x700c0060600006000006500004000000010000 .white)) (h10012 : Safe .white (position 0x700000000c0060600006000006500004000000010000 .white)) (h10013 : Safe .white (position 0x70000000000c0060600006000006500004000000010000 .white)) (h10014 : Safe .white (position 0x70000000000000000c0060600006000006500004000000010000 .white)) (h10015 : Safe .white (position 0x700000000000000000c0060600006000006500004000000010000 .white)) (h10016 : Safe .white (position 0x7000000000000000000c0060600006000006500004000000010000 .white)) (h10017 : Safe .white (position 0x700000000000060600c06000006500004000000010000 .white)) : Safe .white (position 0x7000000000c0060600006000006500004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0x7c0060600006000006500004000000010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x700c0060600006000006500004000000010000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x700000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x70000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x70000000000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x700000000000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x7000000000000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700000000000060600c06000006500004000000010000 .white)⟩]) (by decide) (.cons h9999 (.cons h10000 (.cons h10012 (.cons h10013 (.cons h10014 (.cons h10015 (.cons h10016 (.cons h10017 .nil))))))))

theorem step10019 (h10018 : Safe .white (position 0x7000000000c0060600006000006500004000000010000 .black)) : Safe .white (position 0x7000000000c0560600006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x7000000000c0060600006000006500004000000010000 .black)⟩]) (by decide) (.cons h10018 .nil)

theorem step10020  : Safe .white (position 0x700560600c06000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10021 (h10003 : Safe .white (position 0xc0560670006000006000004000000010000 .white)) (h10011 : Safe .white (position 0x700000000c0560600006000006000004000000010000 .white)) (h10019 : Safe .white (position 0x7000000000c0560600006000006000004000000010000 .white)) (h10020 : Safe .white (position 0x700560600c06000006000004000000010000 .white)) : Safe .white (position 0x7c0560600006000006000004000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0xc0560670006000006000004000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700000000c0560600006000006000004000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x7000000000c0560600006000006000004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700560600c06000006000004000000010000 .white)⟩]) (by decide) (.cons h10003 (.cons h10011 (.cons h10019 (.cons h10020 .nil))))

theorem step10022 (h10021 : Safe .white (position 0x7c0560600006000006000004000000010000 .black)) : Safe .white (position 0x7c0c60600506000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(0,4),none⟩,some (position 0x7c0560600006000006000004000000010000 .black)⟩]) (by decide) (.cons h10021 .nil)

theorem step10023  : Safe .white (position 0xc0060000006070006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10024  : Safe .white (position 0x60700c06000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10025 (h9978 : Safe .white (position 0xc0060000006000706500004000000010000 .white)) (h10023 : Safe .white (position 0xc0060000006070006500004000000010000 .white)) (h9966 : Safe .white (position 0xc0060070006000006500004000000010000 .white)) (h9980 : Safe .white (position 0x70c0060000006000006500004000000010000 .white)) (h9981 : Safe .white (position 0x700c0060000006000006500004000000010000 .white)) (h10024 : Safe .white (position 0x60700c06000006500004000000010000 .white)) : Safe .white (position 0xc0060700006000006500004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0xc0060000006000706500004000000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0xc0060000006070006500004000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0xc0060070006000006500004000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x70c0060000006000006500004000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x700c0060000006000006500004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x60700c06000006500004000000010000 .white)⟩]) (by decide) (.cons h9978 (.cons h10023 (.cons h9966 (.cons h9980 (.cons h9981 (.cons h10024 .nil))))))

theorem step10026 (h10025 : Safe .white (position 0xc0060700006000006500004000000010000 .black)) : Safe .white (position 0xc0560700006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0xc0060700006000006500004000000010000 .black)⟩]) (by decide) (.cons h10025 .nil)

theorem step10027  : Safe .white (position 0x7000000000c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10028  : Safe .white (position 0x700000000000c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10029  : Safe .white (position 0x70000000000000000000c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10030  : Safe .white (position 0x7000000000000060600c06000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10031 (h10000 : Safe .white (position 0x700c0060600006000006500004000000010000 .white)) (h10027 : Safe .white (position 0x7000000000c0060600006000006500004000000010000 .white)) (h10028 : Safe .white (position 0x700000000000c0060600006000006500004000000010000 .white)) (h10015 : Safe .white (position 0x700000000000000000c0060600006000006500004000000010000 .white)) (h10016 : Safe .white (position 0x7000000000000000000c0060600006000006500004000000010000 .white)) (h10029 : Safe .white (position 0x70000000000000000000c0060600006000006500004000000010000 .white)) (h10030 : Safe .white (position 0x7000000000000060600c06000006500004000000010000 .white)) : Safe .white (position 0x70000000000c0060600006000006500004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(5,4),none⟩,some (position 0x700c0060600006000006500004000000010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x7000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(5,5),(6,5),none⟩,some (position 0x700000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x700000000000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x7000000000000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x70000000000000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7000000000000060600c06000006500004000000010000 .white)⟩]) (by decide) (.cons h10000 (.cons h10027 (.cons h10028 (.cons h10015 (.cons h10016 (.cons h10029 (.cons h10030 .nil)))))))

theorem step10032 (h10031 : Safe .white (position 0x70000000000c0060600006000006500004000000010000 .black)) : Safe .white (position 0x70000000000c0560600006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x70000000000c0060600006000006500004000000010000 .black)⟩]) (by decide) (.cons h10031 .nil)

theorem step10033  : Safe .white (position 0x7000000000000c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10034  : Safe .white (position 0x700000000000000000000c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10035  : Safe .white (position 0x70000000000000060600c06000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10036 (h10000 : Safe .white (position 0x700c0060600006000006500004000000010000 .white)) (h10013 : Safe .white (position 0x70000000000c0060600006000006500004000000010000 .white)) (h10033 : Safe .white (position 0x7000000000000c0060600006000006500004000000010000 .white)) (h10016 : Safe .white (position 0x7000000000000000000c0060600006000006500004000000010000 .white)) (h10029 : Safe .white (position 0x70000000000000000000c0060600006000006500004000000010000 .white)) (h10034 : Safe .white (position 0x700000000000000000000c0060600006000006500004000000010000 .white)) (h10035 : Safe .white (position 0x70000000000000060600c06000006500004000000010000 .white)) : Safe .white (position 0x700000000000c0060600006000006500004000000010000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x700c0060600006000006500004000000010000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x70000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x7000000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x7000000000000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x70000000000000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x700000000000000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000000000000060600c06000006500004000000010000 .white)⟩]) (by decide) (.cons h10000 (.cons h10013 (.cons h10033 (.cons h10016 (.cons h10029 (.cons h10034 (.cons h10035 .nil)))))))

theorem step10037 (h10036 : Safe .white (position 0x700000000000c0060600006000006500004000000010000 .black)) : Safe .white (position 0x700000000000c0560600006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x700000000000c0060600006000006500004000000010000 .black)⟩]) (by decide) (.cons h10036 .nil)

theorem step10038  : Safe .white (position 0x70000560600c06000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10039 (h10003 : Safe .white (position 0xc0560670006000006000004000000010000 .white)) (h10026 : Safe .white (position 0xc0560700006000006000004000000010000 .white)) (h10019 : Safe .white (position 0x7000000000c0560600006000006000004000000010000 .white)) (h10032 : Safe .white (position 0x70000000000c0560600006000006000004000000010000 .white)) (h10037 : Safe .white (position 0x700000000000c0560600006000006000004000000010000 .white)) (h10038 : Safe .white (position 0x70000560600c06000006000004000000010000 .white)) : Safe .white (position 0x700c0560600006000006000004000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0xc0560670006000006000004000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0xc0560700006000006000004000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000000000c0560600006000006000004000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000000000c0560600006000006000004000000010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x700000000000c0560600006000006000004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000560600c06000006000004000000010000 .white)⟩]) (by decide) (.cons h10003 (.cons h10026 (.cons h10019 (.cons h10032 (.cons h10037 (.cons h10038 .nil))))))

theorem step10040 (h10039 : Safe .white (position 0x700c0560600006000006000004000000010000 .black)) : Safe .white (position 0x700c0c60600506000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(0,4),none⟩,some (position 0x700c0560600006000006000004000000010000 .black)⟩]) (by decide) (.cons h10039 .nil)

theorem step10041 (h9997 : Safe .white (position 0xc0c60700506000006000004000000010000 .white)) (h10022 : Safe .white (position 0x7c0c60600506000006000004000000010000 .white)) (h10040 : Safe .white (position 0x700c0c60600506000006000004000000010000 .white)) : Safe .white (position 0xc0c60670506000006000004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(5,3),none⟩,some (position 0xc0c60700506000006000004000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x7c0c60600506000006000004000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x700c0c60600506000006000004000000010000 .white)⟩]) (by decide) (.cons h9997 (.cons h10022 (.cons h10040 .nil)))

theorem step10042 (h10041 : Safe .white (position 0xc0c60670506000006000004000000010000 .black)) : Safe .white (position 0x50c0c60670006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,4),(2,3),none⟩,some (position 0xc0c60670506000006000004000000010000 .black)⟩]) (by decide) (.cons h10041 .nil)

theorem step10043  : Safe .white (position 0xc0060670006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10044  : Safe .white (position 0x70000000c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10045  : Safe .white (position 0x700060600c06000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10046 (h10043 : Safe .white (position 0xc0060670006000006500004000000010000 .white)) (h10044 : Safe .white (position 0x70000000c0060600006000006500004000000010000 .white)) (h10012 : Safe .white (position 0x700000000c0060600006000006500004000000010000 .white)) (h10027 : Safe .white (position 0x7000000000c0060600006000006500004000000010000 .white)) (h10045 : Safe .white (position 0x700060600c06000006500004000000010000 .white)) : Safe .white (position 0x7c0060600006000006500004000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0xc0060670006000006500004000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x70000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x7000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700060600c06000006500004000000010000 .white)⟩]) (by decide) (.cons h10043 (.cons h10044 (.cons h10012 (.cons h10027 (.cons h10045 .nil)))))

theorem step10047 (h10046 : Safe .white (position 0x7c0060600006000006500004000000010000 .black)) : Safe .white (position 0x7c0560600006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x7c0060600006000006500004000000010000 .black)⟩]) (by decide) (.cons h10046 .nil)

theorem step10048  : Safe .white (position 0x70000000000000c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10049  : Safe .white (position 0x700000000000000c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10050  : Safe .white (position 0x7000000000000000c0060600006000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10051  : Safe .white (position 0x700000000060600c06000006500004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step10052 (h10044 : Safe .white (position 0x70000000c0060600006000006500004000000010000 .white)) (h10048 : Safe .white (position 0x70000000000000c0060600006000006500004000000010000 .white)) (h10049 : Safe .white (position 0x700000000000000c0060600006000006500004000000010000 .white)) (h10050 : Safe .white (position 0x7000000000000000c0060600006000006500004000000010000 .white)) (h10051 : Safe .white (position 0x700000000060600c06000006500004000000010000 .white)) : Safe .white (position 0x7000000c0060600006000006500004000000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(2,5),none⟩,some (position 0x70000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x70000000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(1,5),(1,6),none⟩,some (position 0x700000000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x7000000000000000c0060600006000006500004000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700000000060600c06000006500004000000010000 .white)⟩]) (by decide) (.cons h10044 (.cons h10048 (.cons h10049 (.cons h10050 (.cons h10051 .nil)))))

theorem step10053 (h10052 : Safe .white (position 0x7000000c0060600006000006500004000000010000 .black)) : Safe .white (position 0x7000000c0560600006000006000004000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x7000000c0060600006000006500004000000010000 .black)⟩]) (by decide) (.cons h10052 .nil)

end ChessBareStrategy
