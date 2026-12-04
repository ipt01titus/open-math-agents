import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step5943  : Safe .white (position 0x7000000000040000c0060000600000050060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5944  : Safe .white (position 0x70000000000040000c0060000600000050060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5945  : Safe .white (position 0x700000000000040000c0060000600000050060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5946 (h5942 : Safe .white (position 0x70040000c0060000600000050060000000000010000 .white)) (h5915 : Safe .white (position 0x7000040000c0060000600000050060000000000010000 .white)) (h5943 : Safe .white (position 0x7000000000040000c0060000600000050060000000000010000 .white)) (h5944 : Safe .white (position 0x70000000000040000c0060000600000050060000000000010000 .white)) (h5945 : Safe .white (position 0x700000000000040000c0060000600000050060000000000010000 .white)) : Safe .white (position 0x700040000c0060000600000050060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(2,5),none⟩,some (position 0x70040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x7000040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000000000040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700000000000040000c0060000600000050060000000000010000 .white)⟩]) (by decide) (.cons h5942 (.cons h5915 (.cons h5943 (.cons h5944 (.cons h5945 .nil)))))

theorem step5947 (h5946 : Safe .white (position 0x700040000c0060000600000050060000000000010000 .black)) : Safe .white (position 0x700040000c0060500600000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x700040000c0060000600000050060000000000010000 .black)⟩]) (by decide) (.cons h5946 .nil)

theorem step5948  : Safe .white (position 0x70000000000000040000c0060000600000050060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5949 (h5890 : Safe .white (position 0x40700c0060000600000050060000000000010000 .white)) (h5915 : Safe .white (position 0x7000040000c0060000600000050060000000000010000 .white)) (h5945 : Safe .white (position 0x700000000000040000c0060000600000050060000000000010000 .white)) (h5948 : Safe .white (position 0x70000000000000040000c0060000600000050060000000000010000 .white)) : Safe .white (position 0x70000040000c0060000600000050060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(5,4),none⟩,some (position 0x40700c0060000600000050060000000000010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x7000040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x700000000000040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x70000000000000040000c0060000600000050060000000000010000 .white)⟩]) (by decide) (.cons h5890 (.cons h5915 (.cons h5945 (.cons h5948 .nil))))

theorem step5950 (h5949 : Safe .white (position 0x70000040000c0060000600000050060000000000010000 .black)) : Safe .white (position 0x70000040000c0060500600000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x70000040000c0060000600000050060000000000010000 .black)⟩]) (by decide) (.cons h5949 .nil)

theorem step5951  : Safe .white (position 0x700000000000000000040000c0060000600000050060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5952  : Safe .white (position 0x7000000000000000000040000c0060000600000050060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5953 (h5942 : Safe .white (position 0x70040000c0060000600000050060000000000010000 .white)) (h5914 : Safe .white (position 0x700040000c0060000600000050060000000000010000 .white)) (h5915 : Safe .white (position 0x7000040000c0060000600000050060000000000010000 .white)) (h5943 : Safe .white (position 0x7000000000040000c0060000600000050060000000000010000 .white)) (h5945 : Safe .white (position 0x700000000000040000c0060000600000050060000000000010000 .white)) (h5951 : Safe .white (position 0x700000000000000000040000c0060000600000050060000000000010000 .white)) (h5952 : Safe .white (position 0x7000000000000000000040000c0060000600000050060000000000010000 .white)) : Safe .white (position 0x70000000000040000c0060000600000050060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,5),none⟩,some (position 0x70040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(3,6),(3,5),none⟩,some (position 0x700040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x7000040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x7000000000040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(3,6),(4,6),none⟩,some (position 0x700000000000040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(3,6),(2,7),none⟩,some (position 0x700000000000000000040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x7000000000000000000040000c0060000600000050060000000000010000 .white)⟩]) (by decide) (.cons h5942 (.cons h5914 (.cons h5915 (.cons h5943 (.cons h5945 (.cons h5951 (.cons h5952 .nil)))))))

theorem step5954 (h5953 : Safe .white (position 0x70000000000040000c0060000600000050060000000000010000 .black)) : Safe .white (position 0x70000000000040000c0060500600000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x70000000000040000c0060000600000050060000000000010000 .black)⟩]) (by decide) (.cons h5953 .nil)

theorem step5955  : Safe .white (position 0x700000000000000000000040000c0060000600000050060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5956 (h5914 : Safe .white (position 0x700040000c0060000600000050060000000000010000 .white)) (h5915 : Safe .white (position 0x7000040000c0060000600000050060000000000010000 .white)) (h5916 : Safe .white (position 0x70000040000c0060000600000050060000000000010000 .white)) (h5944 : Safe .white (position 0x70000000000040000c0060000600000050060000000000010000 .white)) (h5952 : Safe .white (position 0x7000000000000000000040000c0060000600000050060000000000010000 .white)) (h5955 : Safe .white (position 0x700000000000000000000040000c0060000600000050060000000000010000 .white)) : Safe .white (position 0x700000000000040000c0060000600000050060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,6),(3,5),none⟩,some (position 0x700040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(4,6),(4,5),none⟩,some (position 0x7000040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(4,6),(5,5),none⟩,some (position 0x70000040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(4,6),(3,6),none⟩,some (position 0x70000000000040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(4,6),(3,7),none⟩,some (position 0x7000000000000000000040000c0060000600000050060000000000010000 .white)⟩, ⟨⟨(4,6),(5,7),none⟩,some (position 0x700000000000000000000040000c0060000600000050060000000000010000 .white)⟩]) (by decide) (.cons h5914 (.cons h5915 (.cons h5916 (.cons h5944 (.cons h5952 (.cons h5955 .nil))))))

theorem step5957 (h5956 : Safe .white (position 0x700000000000040000c0060000600000050060000000000010000 .black)) : Safe .white (position 0x700000000000040000c0060500600000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x700000000000040000c0060000600000050060000000000010000 .black)⟩]) (by decide) (.cons h5956 .nil)

theorem step5958 (h5939 : Safe .white (position 0x40070c0060500600000000060000000000010000 .white)) (h5941 : Safe .white (position 0x40700c0060500600000000060000000000010000 .white)) (h5947 : Safe .white (position 0x700040000c0060500600000000060000000000010000 .white)) (h5950 : Safe .white (position 0x70000040000c0060500600000000060000000000010000 .white)) (h5954 : Safe .white (position 0x70000000000040000c0060500600000000060000000000010000 .white)) (h5957 : Safe .white (position 0x700000000000040000c0060500600000000060000000000010000 .white)) : Safe .white (position 0x7000040000c0060500600000000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(4,4),none⟩,some (position 0x40070c0060500600000000060000000000010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x40700c0060500600000000060000000000010000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x700040000c0060500600000000060000000000010000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x70000040000c0060500600000000060000000000010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x70000000000040000c0060500600000000060000000000010000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x700000000000040000c0060500600000000060000000000010000 .white)⟩]) (by decide) (.cons h5939 (.cons h5941 (.cons h5947 (.cons h5950 (.cons h5954 (.cons h5957 .nil))))))

theorem step5959 (h5958 : Safe .white (position 0x7000040000c0060500600000000060000000000010000 .black)) : Safe .white (position 0x7000040000c0060000600000000060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(5,3),none⟩,some (position 0x7000040000c0060500600000000060000000000010000 .black)⟩]) (by decide) (.cons h5958 .nil)

theorem step5960  : Safe .white (position 0x7000000040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5961  : Safe .white (position 0x700000000000000040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5962  : Safe .white (position 0x7000000000000000000000040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5963  : Safe .white (position 0x70000000000000000000000040000c0060000600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5964 (h5896 : Safe .white (position 0x70000040000c0060000600000000560000000000010000 .white)) (h5960 : Safe .white (position 0x7000000040000c0060000600000000560000000000010000 .white)) (h5961 : Safe .white (position 0x700000000000000040000c0060000600000000560000000000010000 .white)) (h5934 : Safe .white (position 0x700000000000000000000040000c0060000600000000560000000000010000 .white)) (h5962 : Safe .white (position 0x7000000000000000000000040000c0060000600000000560000000000010000 .white)) (h5963 : Safe .white (position 0x70000000000000000000000040000c0060000600000000560000000000010000 .white)) : Safe .white (position 0x70000000000000040000c0060000600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,6),(5,5),none⟩,some (position 0x70000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(6,6),(7,5),none⟩,some (position 0x7000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(6,6),(7,6),none⟩,some (position 0x700000000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(6,6),(5,7),none⟩,some (position 0x700000000000000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(6,6),(6,7),none⟩,some (position 0x7000000000000000000000040000c0060000600000000560000000000010000 .white)⟩, ⟨⟨(6,6),(7,7),none⟩,some (position 0x70000000000000000000000040000c0060000600000000560000000000010000 .white)⟩]) (by decide) (.cons h5896 (.cons h5960 (.cons h5961 (.cons h5934 (.cons h5962 (.cons h5963 .nil))))))

theorem step5965 (h5964 : Safe .white (position 0x70000000000000040000c0060000600000000560000000000010000 .black)) : Safe .white (position 0x70000000000000040000c0060000600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x70000000000000040000c0060000600000000560000000000010000 .black)⟩]) (by decide) (.cons h5964 .nil)

theorem step5966 (h5918 : Safe .white (position 0x40070c0060000600000000060000000000010500 .white)) (h5898 : Safe .white (position 0x40700c0060000600000000060000000000010500 .white)) (h5907 : Safe .white (position 0x7000040000c0060000600000000060000000000010500 .white)) (h5936 : Safe .white (position 0x700000000000040000c0060000600000000060000000000010500 .white)) (h5965 : Safe .white (position 0x70000000000000040000c0060000600000000060000000000010500 .white)) : Safe .white (position 0x70000040000c0060000600000000060000000000010500 .black) :=
  node_sound (es := [⟨⟨(5,5),(4,4),none⟩,some (position 0x40070c0060000600000000060000000000010500 .white)⟩, ⟨⟨(5,5),(5,4),none⟩,some (position 0x40700c0060000600000000060000000000010500 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x7000040000c0060000600000000060000000000010500 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x700000000000040000c0060000600000000060000000000010500 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x70000000000000040000c0060000600000000060000000000010500 .white)⟩]) (by decide) (.cons h5918 (.cons h5898 (.cons h5907 (.cons h5936 (.cons h5965 .nil)))))

theorem step5967 (h5966 : Safe .white (position 0x70000040000c0060000600000000060000000000010500 .black)) : Safe .white (position 0x70000040000c0060000600000000060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,0),none⟩,some (position 0x70000040000c0060000600000000060000000000010500 .black)⟩]) (by decide) (.cons h5966 .nil)

theorem step5968 (h5872 : Safe .white (position 0x40000c0060070600000000060005000000010000 .white)) (h5920 : Safe .white (position 0x40700c0060000600000000060005000000010000 .white)) (h5938 : Safe .white (position 0x700040000c0060000600000000060005000000010000 .white)) (h5959 : Safe .white (position 0x7000040000c0060000600000000060005000000010000 .white)) (h5967 : Safe .white (position 0x70000040000c0060000600000000060005000000010000 .white)) : Safe .white (position 0x40070c0060000600000000060005000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x40000c0060070600000000060005000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x40700c0060000600000000060005000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x700040000c0060000600000000060005000000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x7000040000c0060000600000000060005000000010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x70000040000c0060000600000000060005000000010000 .white)⟩]) (by decide) (.cons h5872 (.cons h5920 (.cons h5938 (.cons h5959 (.cons h5967 .nil)))))

theorem step5969 (h5968 : Safe .white (position 0x40070c0060000600000000060005000000010000 .black)) : Safe .white (position 0x40070c0060000000000006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(2,3),none⟩,some (position 0x40070c0060000600000000060005000000010000 .black)⟩]) (by decide) (.cons h5968 .nil)

theorem step5970  : Safe .white (position 0x40000c0060000000000076560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5971  : Safe .white (position 0x40000c0060000000000706560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5972  : Safe .white (position 0x40007c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5973  : Safe .white (position 0x40070c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5974  : Safe .white (position 0x40700c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5975  : Safe .white (position 0x4000000060000c00000076060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5976  : Safe .white (position 0x4000000060000c00000706060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5977  : Safe .white (position 0x4000700060000c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5978  : Safe .white (position 0x4007000060000c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5979  : Safe .white (position 0x4070000060000c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5980 (h5975 : Safe .white (position 0x4000000060000c00000076060000500000010000 .white)) (h5976 : Safe .white (position 0x4000000060000c00000706060000500000010000 .white)) (h5660 : Safe .white (position 0x4000000060700c00000006060000500000010000 .white)) (h5977 : Safe .white (position 0x4000700060000c00000006060000500000010000 .white)) (h5978 : Safe .white (position 0x4007000060000c00000006060000500000010000 .white)) (h5979 : Safe .white (position 0x4070000060000c00000006060000500000010000 .white)) : Safe .white (position 0x4000000060070c00000006060000500000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x4000000060000c00000076060000500000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x4000000060000c00000706060000500000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x4000000060700c00000006060000500000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x4000700060000c00000006060000500000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x4007000060000c00000006060000500000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x4070000060000c00000006060000500000010000 .white)⟩]) (by decide) (.cons h5975 (.cons h5976 (.cons h5660 (.cons h5977 (.cons h5978 (.cons h5979 .nil))))))

theorem step5981 (h5980 : Safe .white (position 0x4000000060070c00000006060000500000010000 .black)) : Safe .white (position 0x4000000060070c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x4000000060070c00000006060000500000010000 .black)⟩]) (by decide) (.cons h5980 .nil)

theorem step5982 (h5970 : Safe .white (position 0x40000c0060000000000076560000000000010000 .white)) (h5971 : Safe .white (position 0x40000c0060000000000706560000000000010000 .white)) (h5658 : Safe .white (position 0x40000c0060700000000006560000000000010000 .white)) (h5972 : Safe .white (position 0x40007c0060000000000006560000000000010000 .white)) (h5973 : Safe .white (position 0x40070c0060000000000006560000000000010000 .white)) (h5974 : Safe .white (position 0x40700c0060000000000006560000000000010000 .white)) (h5981 : Safe .white (position 0x4000000060070c00000006560000000000010000 .white)) : Safe .white (position 0x40000c0060070000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000c0060000000000076560000000000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0060000000000706560000000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x40000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x40007c0060000000000006560000000000010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x40070c0060000000000006560000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0060000000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060070c00000006560000000000010000 .white)⟩]) (by decide) (.cons h5970 (.cons h5971 (.cons h5658 (.cons h5972 (.cons h5973 (.cons h5974 (.cons h5981 .nil)))))))

theorem step5983 (h5982 : Safe .white (position 0x40000c0060070000000006560000000000010000 .black)) : Safe .white (position 0x40000c0060075000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x40000c0060070000000006560000000000010000 .black)⟩]) (by decide) (.cons h5982 .nil)

theorem step5984  : Safe .white (position 0x40000c0060070000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5985  : Safe .white (position 0x700040000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5986  : Safe .white (position 0x7000040000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5987  : Safe .white (position 0x70000040000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5988  : Safe .white (position 0x70004000000060000c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5989  : Safe .white (position 0x700004000000060000c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5990  : Safe .white (position 0x7000004000000060000c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5991 (h5660 : Safe .white (position 0x4000000060700c00000006060000500000010000 .white)) (h5977 : Safe .white (position 0x4000700060000c00000006060000500000010000 .white)) (h5979 : Safe .white (position 0x4070000060000c00000006060000500000010000 .white)) (h5988 : Safe .white (position 0x70004000000060000c00000006060000500000010000 .white)) (h5989 : Safe .white (position 0x700004000000060000c00000006060000500000010000 .white)) (h5990 : Safe .white (position 0x7000004000000060000c00000006060000500000010000 .white)) : Safe .white (position 0x4007000060000c00000006060000500000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(5,3),none⟩,some (position 0x4000000060700c00000006060000500000010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0x4000700060000c00000006060000500000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x4070000060000c00000006060000500000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x70004000000060000c00000006060000500000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x700004000000060000c00000006060000500000010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x7000004000000060000c00000006060000500000010000 .white)⟩]) (by decide) (.cons h5660 (.cons h5977 (.cons h5979 (.cons h5988 (.cons h5989 (.cons h5990 .nil))))))

theorem step5992 (h5991 : Safe .white (position 0x4007000060000c00000006060000500000010000 .black)) : Safe .white (position 0x4007000060000c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x4007000060000c00000006060000500000010000 .black)⟩]) (by decide) (.cons h5991 .nil)

theorem step5993 (h5984 : Safe .white (position 0x40000c0060070000000006560000000000010000 .white)) (h5658 : Safe .white (position 0x40000c0060700000000006560000000000010000 .white)) (h5972 : Safe .white (position 0x40007c0060000000000006560000000000010000 .white)) (h5974 : Safe .white (position 0x40700c0060000000000006560000000000010000 .white)) (h5985 : Safe .white (position 0x700040000c0060000000000006560000000000010000 .white)) (h5986 : Safe .white (position 0x7000040000c0060000000000006560000000000010000 .white)) (h5987 : Safe .white (position 0x70000040000c0060000000000006560000000000010000 .white)) (h5992 : Safe .white (position 0x4007000060000c00000006560000000000010000 .white)) : Safe .white (position 0x40070c0060000000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x40000c0060070000000006560000000000010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x40000c0060700000000006560000000000010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0x40007c0060000000000006560000000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x40700c0060000000000006560000000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x700040000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x7000040000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x70000040000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4007000060000c00000006560000000000010000 .white)⟩]) (by decide) (.cons h5984 (.cons h5658 (.cons h5972 (.cons h5974 (.cons h5985 (.cons h5986 (.cons h5987 (.cons h5992 .nil))))))))

theorem step5994 (h5993 : Safe .white (position 0x40070c0060000000000006560000000000010000 .black)) : Safe .white (position 0x40070c0060005000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x40070c0060000000000006560000000000010000 .black)⟩]) (by decide) (.cons h5993 .nil)

theorem step5995  : Safe .white (position 0x700000000000040000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5996  : Safe .white (position 0x70000000000000040000c0060000000000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5997  : Safe .white (position 0x70000000000004000000060000c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5998  : Safe .white (position 0x7000000000000004000000060000c00000006060000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5999 (h5978 : Safe .white (position 0x4007000060000c00000006060000500000010000 .white)) (h5979 : Safe .white (position 0x4070000060000c00000006060000500000010000 .white)) (h5989 : Safe .white (position 0x700004000000060000c00000006060000500000010000 .white)) (h5997 : Safe .white (position 0x70000000000004000000060000c00000006060000500000010000 .white)) (h5998 : Safe .white (position 0x7000000000000004000000060000c00000006060000500000010000 .white)) : Safe .white (position 0x7000004000000060000c00000006060000500000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(4,4),none⟩,some (position 0x4007000060000c00000006060000500000010000 .white)⟩, ⟨⟨(5,5),(5,4),none⟩,some (position 0x4070000060000c00000006060000500000010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x700004000000060000c00000006060000500000010000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x70000000000004000000060000c00000006060000500000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x7000000000000004000000060000c00000006060000500000010000 .white)⟩]) (by decide) (.cons h5978 (.cons h5979 (.cons h5989 (.cons h5997 (.cons h5998 .nil)))))

theorem step6000 (h5999 : Safe .white (position 0x7000004000000060000c00000006060000500000010000 .black)) : Safe .white (position 0x7000004000000060000c00000006560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(3,1),none⟩,some (position 0x7000004000000060000c00000006060000500000010000 .black)⟩]) (by decide) (.cons h5999 .nil)

theorem step6001 (h5973 : Safe .white (position 0x40070c0060000000000006560000000000010000 .white)) (h5974 : Safe .white (position 0x40700c0060000000000006560000000000010000 .white)) (h5986 : Safe .white (position 0x7000040000c0060000000000006560000000000010000 .white)) (h5995 : Safe .white (position 0x700000000000040000c0060000000000006560000000000010000 .white)) (h5996 : Safe .white (position 0x70000000000000040000c0060000000000006560000000000010000 .white)) (h6000 : Safe .white (position 0x7000004000000060000c00000006560000000000010000 .white)) : Safe .white (position 0x70000040000c0060000000000006560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(4,4),none⟩,some (position 0x40070c0060000000000006560000000000010000 .white)⟩, ⟨⟨(5,5),(5,4),none⟩,some (position 0x40700c0060000000000006560000000000010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x7000040000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x700000000000040000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x70000000000000040000c0060000000000006560000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7000004000000060000c00000006560000000000010000 .white)⟩]) (by decide) (.cons h5973 (.cons h5974 (.cons h5986 (.cons h5995 (.cons h5996 (.cons h6000 .nil))))))

theorem step6002 (h6001 : Safe .white (position 0x70000040000c0060000000000006560000000000010000 .black)) : Safe .white (position 0x70000040000c0060005000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(1,2),none⟩,some (position 0x70000040000c0060000000000006560000000000010000 .black)⟩]) (by decide) (.cons h6001 .nil)

theorem step6003  : Safe .white (position 0x407000006000c000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6004 (h5983 : Safe .white (position 0x40000c0060075000000006060000000000010000 .white)) (h5793 : Safe .white (position 0x40000c0060705000000006060000000000010000 .white)) (h5994 : Safe .white (position 0x40070c0060005000000006060000000000010000 .white)) (h6002 : Safe .white (position 0x70000040000c0060005000000006060000000000010000 .white)) (h6003 : Safe .white (position 0x407000006000c000000006060000000000010000 .white)) : Safe .white (position 0x40700c0060005000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x40000c0060075000000006060000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x40000c0060705000000006060000000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x40070c0060005000000006060000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000040000c0060005000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x407000006000c000000006060000000000010000 .white)⟩]) (by decide) (.cons h5983 (.cons h5793 (.cons h5994 (.cons h6002 (.cons h6003 .nil)))))

theorem step6005 (h6004 : Safe .white (position 0x40700c0060005000000006060000000000010000 .black)) : Safe .white (position 0x40700c0060000000000006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(3,3),none⟩,some (position 0x40700c0060005000000006060000000000010000 .black)⟩]) (by decide) (.cons h6004 .nil)

theorem step6006 (h5874 : Safe .white (position 0x40000c0060000000000706060005000000010000 .white)) (h5922 : Safe .white (position 0x40000c0060070000000006060005000000010000 .white)) (h5969 : Safe .white (position 0x40070c0060000000000006060005000000010000 .white)) (h6005 : Safe .white (position 0x40700c0060000000000006060005000000010000 .white)) : Safe .white (position 0x40000c0060700000000006060005000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x40000c0060000000000706060005000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x40000c0060070000000006060005000000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x40070c0060000000000006060005000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x40700c0060000000000006060005000000010000 .white)⟩]) (by decide) (.cons h5874 (.cons h5922 (.cons h5969 (.cons h6005 .nil))))

theorem step6007 (h6006 : Safe .white (position 0x40000c0060700000000006060005000000010000 .black)) : Safe .white (position 0x40000c0060700000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,0),(4,1),none⟩,some (position 0x40000c0060700000000006060005000000010000 .black)⟩]) (by decide) (.cons h6006 .nil)

theorem step6008  : Safe .white (position 0x40000c0060600605000000060000070000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6009  : Safe .white (position 0x40000c0060600605000700060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6010  : Safe .white (position 0x40000c0060600705000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6011  : Safe .white (position 0x40000c0060607605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6012  : Safe .white (position 0x40000c0060670605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6013 (h6008 : Safe .white (position 0x40000c0060600605000000060000070000010000 .white)) (h6009 : Safe .white (position 0x40000c0060600605000700060000000000010000 .white)) (h6010 : Safe .white (position 0x40000c0060600705000000060000000000010000 .white)) (h6011 : Safe .white (position 0x40000c0060607605000000060000000000010000 .white)) (h6012 : Safe .white (position 0x40000c0060670605000000060000000000010000 .white)) : Safe .white (position 0x40000c0060600605000070060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x40000c0060600605000000060000070000010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x40000c0060600605000700060000000000010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060600705000000060000000000010000 .white)⟩, ⟨⟨(3,2),(3,3),none⟩,some (position 0x40000c0060607605000000060000000000010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x40000c0060670605000000060000000000010000 .white)⟩]) (by decide) (.cons h6008 (.cons h6009 (.cons h6010 (.cons h6011 (.cons h6012 .nil)))))

theorem step6014 (h6013 : Safe .white (position 0x40000c0060600605000070060000000000010000 .black)) : Safe .white (position 0x40000c0060600600000075060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x40000c0060600605000070060000000000010000 .black)⟩]) (by decide) (.cons h6013 .nil)

theorem step6015  : Safe .white (position 0x40000c0060600605000070060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6016 (h6015 : Safe .white (position 0x40000c0060600605000070060000000000010000 .white)) (h6011 : Safe .white (position 0x40000c0060607605000000060000000000010000 .white)) (h6012 : Safe .white (position 0x40000c0060670605000000060000000000010000 .white)) (h5854 : Safe .white (position 0x40000c0060700605000000060000000000010000 .white)) : Safe .white (position 0x40000c0060600605000700060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x40000c0060600605000070060000000000010000 .white)⟩, ⟨⟨(4,2),(3,3),none⟩,some (position 0x40000c0060607605000000060000000000010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x40000c0060670605000000060000000000010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x40000c0060700605000000060000000000010000 .white)⟩]) (by decide) (.cons h6015 (.cons h6011 (.cons h6012 (.cons h5854 .nil))))

theorem step6017 (h6016 : Safe .white (position 0x40000c0060600605000700060000000000010000 .black)) : Safe .white (position 0x40000c0060600600000705060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x40000c0060600605000700060000000000010000 .black)⟩]) (by decide) (.cons h6016 .nil)

theorem step6018 (h6015 : Safe .white (position 0x40000c0060600605000070060000000000010000 .white)) (h6009 : Safe .white (position 0x40000c0060600605000700060000000000010000 .white)) (h6010 : Safe .white (position 0x40000c0060600705000000060000000000010000 .white)) (h6012 : Safe .white (position 0x40000c0060670605000000060000000000010000 .white)) : Safe .white (position 0x40000c0060607605000000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(3,2),none⟩,some (position 0x40000c0060600605000070060000000000010000 .white)⟩, ⟨⟨(3,3),(4,2),none⟩,some (position 0x40000c0060600605000700060000000000010000 .white)⟩, ⟨⟨(3,3),(2,3),none⟩,some (position 0x40000c0060600705000000060000000000010000 .white)⟩, ⟨⟨(3,3),(4,3),none⟩,some (position 0x40000c0060670605000000060000000000010000 .white)⟩]) (by decide) (.cons h6015 (.cons h6009 (.cons h6010 (.cons h6012 .nil))))

theorem step6019 (h6018 : Safe .white (position 0x40000c0060607605000000060000000000010000 .black)) : Safe .white (position 0x40000c0060607600000005060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x40000c0060607605000000060000000000010000 .black)⟩]) (by decide) (.cons h6018 .nil)

theorem step6020  : Safe .white (position 0x7000040000c0060600605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6021  : Safe .white (position 0x70000040000c0060600605000000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6022 (h6012 : Safe .white (position 0x40000c0060670605000000060000000000010000 .white)) (h5854 : Safe .white (position 0x40000c0060700605000000060000000000010000 .white)) (h6020 : Safe .white (position 0x7000040000c0060600605000000060000000000010000 .white)) (h6021 : Safe .white (position 0x70000040000c0060600605000000060000000000010000 .white)) : Safe .white (position 0x40700c0060600605000000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x40000c0060670605000000060000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x40000c0060700605000000060000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000040000c0060600605000000060000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000040000c0060600605000000060000000000010000 .white)⟩]) (by decide) (.cons h6012 (.cons h5854 (.cons h6020 (.cons h6021 .nil))))

theorem step6023 (h6022 : Safe .white (position 0x40700c0060600605000000060000000000010000 .black)) : Safe .white (position 0x40700c0060600600000005060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,3),none⟩,some (position 0x40700c0060600605000000060000000000010000 .black)⟩]) (by decide) (.cons h6022 .nil)

theorem step6024 (h6014 : Safe .white (position 0x40000c0060600600000075060000000000010000 .white)) (h6017 : Safe .white (position 0x40000c0060600600000705060000000000010000 .white)) (h6019 : Safe .white (position 0x40000c0060607600000005060000000000010000 .white)) (h5863 : Safe .white (position 0x40000c0060700600000005060000000000010000 .white)) (h6023 : Safe .white (position 0x40700c0060600600000005060000000000010000 .white)) : Safe .white (position 0x40000c0060670600000005060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000c0060600600000075060000000000010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0060600600000705060000000000010000 .white)⟩, ⟨⟨(4,3),(3,3),none⟩,some (position 0x40000c0060607600000005060000000000010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x40000c0060700600000005060000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0060600600000005060000000000010000 .white)⟩]) (by decide) (.cons h6014 (.cons h6017 (.cons h6019 (.cons h5863 (.cons h6023 .nil)))))

theorem step6025 (h6024 : Safe .white (position 0x40000c0060670600000005060000000000010000 .black)) : Safe .white (position 0x40000c0060670600000000060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,2),none⟩,some (position 0x40000c0060670600000005060000000000010000 .black)⟩]) (by decide) (.cons h6024 .nil)

theorem step6026  : Safe .white (position 0x40000c0060670600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6027  : Safe .white (position 0x7000040000c0060600600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6028  : Safe .white (position 0x70000040000c0060600600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6029 (h6026 : Safe .white (position 0x40000c0060670600000000560000000000010000 .white)) (h5883 : Safe .white (position 0x40000c0060700600000000560000000000010000 .white)) (h6027 : Safe .white (position 0x7000040000c0060600600000000560000000000010000 .white)) (h6028 : Safe .white (position 0x70000040000c0060600600000000560000000000010000 .white)) : Safe .white (position 0x40700c0060600600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x40000c0060670600000000560000000000010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x40000c0060700600000000560000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000040000c0060600600000000560000000000010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000040000c0060600600000000560000000000010000 .white)⟩]) (by decide) (.cons h6026 (.cons h5883 (.cons h6027 (.cons h6028 .nil))))

theorem step6030 (h6029 : Safe .white (position 0x40700c0060600600000000560000000000010000 .black)) : Safe .white (position 0x40700c0060600600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x40700c0060600600000000560000000000010000 .black)⟩]) (by decide) (.cons h6029 .nil)

theorem step6031  : Safe .white (position 0x70040000c0060600600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6032  : Safe .white (position 0x7000000000040000c0060600600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6033  : Safe .white (position 0x70000000000040000c0060600600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6034  : Safe .white (position 0x700000000000040000c0060600600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6035 (h6031 : Safe .white (position 0x70040000c0060600600000000560000000000010000 .white)) (h6027 : Safe .white (position 0x7000040000c0060600600000000560000000000010000 .white)) (h6032 : Safe .white (position 0x7000000000040000c0060600600000000560000000000010000 .white)) (h6033 : Safe .white (position 0x70000000000040000c0060600600000000560000000000010000 .white)) (h6034 : Safe .white (position 0x700000000000040000c0060600600000000560000000000010000 .white)) : Safe .white (position 0x700040000c0060600600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(2,5),none⟩,some (position 0x70040000c0060600600000000560000000000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x7000040000c0060600600000000560000000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000000000040000c0060600600000000560000000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000040000c0060600600000000560000000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700000000000040000c0060600600000000560000000000010000 .white)⟩]) (by decide) (.cons h6031 (.cons h6027 (.cons h6032 (.cons h6033 (.cons h6034 .nil)))))

theorem step6036 (h6035 : Safe .white (position 0x700040000c0060600600000000560000000000010000 .black)) : Safe .white (position 0x700040000c0060600600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x700040000c0060600600000000560000000000010000 .black)⟩]) (by decide) (.cons h6035 .nil)

theorem step6037  : Safe .white (position 0x40700c0060600600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6038  : Safe .white (position 0x70000000000000040000c0060600600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6039 (h6037 : Safe .white (position 0x40700c0060600600000000560000000000010000 .white)) (h6027 : Safe .white (position 0x7000040000c0060600600000000560000000000010000 .white)) (h6034 : Safe .white (position 0x700000000000040000c0060600600000000560000000000010000 .white)) (h6038 : Safe .white (position 0x70000000000000040000c0060600600000000560000000000010000 .white)) : Safe .white (position 0x70000040000c0060600600000000560000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,5),(5,4),none⟩,some (position 0x40700c0060600600000000560000000000010000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x7000040000c0060600600000000560000000000010000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x700000000000040000c0060600600000000560000000000010000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x70000000000000040000c0060600600000000560000000000010000 .white)⟩]) (by decide) (.cons h6037 (.cons h6027 (.cons h6034 (.cons h6038 .nil))))

theorem step6040 (h6039 : Safe .white (position 0x70000040000c0060600600000000560000000000010000 .black)) : Safe .white (position 0x70000040000c0060600600000000060000000000010500 .white) :=
  node_sound (es := [⟨⟨(2,0),(1,2),none⟩,some (position 0x70000040000c0060600600000000560000000000010000 .black)⟩]) (by decide) (.cons h6039 .nil)

theorem step6041  : Safe .white (position 0x700040000c0060600600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6042  : Safe .white (position 0x700000000000000000040000c0060600600000000560000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessEarlierStrategy
