import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step2990  : Safe .white (position 0x406007c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2991  : Safe .white (position 0x7000406000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2992  : Safe .white (position 0x70000000000406000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2993  : Safe .white (position 0x700000000000406000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2994  : Safe .white (position 0x70040600000060000c00000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2995 (h2990 : Safe .white (position 0x406007c0060000000000056060000000000010000 .white)) (h2984 : Safe .white (position 0x70406000c0060000000000056060000000000010000 .white)) (h2991 : Safe .white (position 0x7000406000c0060000000000056060000000000010000 .white)) (h2986 : Safe .white (position 0x7000000000406000c0060000000000056060000000000010000 .white)) (h2992 : Safe .white (position 0x70000000000406000c0060000000000056060000000000010000 .white)) (h2993 : Safe .white (position 0x700000000000406000c0060000000000056060000000000010000 .white)) (h2994 : Safe .white (position 0x70040600000060000c00000056060000000000010000 .white)) : Safe .white (position 0x700406000c0060000000000056060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0x406007c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x70406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x7000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70040600000060000c00000056060000000000010000 .white)⟩]) (by decide) (.cons h2990 (.cons h2984 (.cons h2991 (.cons h2986 (.cons h2992 (.cons h2993 (.cons h2994 .nil)))))))

theorem step2996 (h2995 : Safe .white (position 0x700406000c0060000000000056060000000000010000 .black)) : Safe .white (position 0x700406000c0060500000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x700406000c0060000000000056060000000000010000 .black)⟩]) (by decide) (.cons h2995 .nil)

theorem step2997  : Safe .white (position 0x5007406000c0060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2998  : Safe .white (position 0x5070406000c0060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2999  : Safe .white (position 0x5700406000c0060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3000  : Safe .white (position 0x70000005000406000c0060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3001  : Safe .white (position 0x70000000000005000406000c0060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3002 (h2997 : Safe .white (position 0x5007406000c0060000000000006060000000000010000 .white)) (h2998 : Safe .white (position 0x5070406000c0060000000000006060000000000010000 .white)) (h2999 : Safe .white (position 0x5700406000c0060000000000006060000000000010000 .white)) (h3000 : Safe .white (position 0x70000005000406000c0060000000000006060000000000010000 .white)) (h3001 : Safe .white (position 0x70000000000005000406000c0060000000000006060000000000010000 .white)) : Safe .white (position 0x7000005000406000c0060000000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(1,5),none⟩,some (position 0x5007406000c0060000000000006060000000000010000 .white)⟩, ⟨⟨(2,6),(2,5),none⟩,some (position 0x5070406000c0060000000000006060000000000010000 .white)⟩, ⟨⟨(2,6),(3,5),none⟩,some (position 0x5700406000c0060000000000006060000000000010000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x70000005000406000c0060000000000006060000000000010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x70000000000005000406000c0060000000000006060000000000010000 .white)⟩]) (by decide) (.cons h2997 (.cons h2998 (.cons h2999 (.cons h3000 (.cons h3001 .nil)))))

theorem step3003 (h3002 : Safe .white (position 0x7000005000406000c0060000000000006060000000000010000 .black)) : Safe .white (position 0x7000000000406000c0060500000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(4,5),none⟩,some (position 0x7000005000406000c0060000000000006060000000000010000 .black)⟩]) (by decide) (.cons h3002 .nil)

theorem step3004  : Safe .white (position 0x700406000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3005  : Safe .white (position 0x7000000000000000000406000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3006  : Safe .white (position 0x70000000000000000000406000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3007  : Safe .white (position 0x7000000000040600000060000c00000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3008 (h2984 : Safe .white (position 0x70406000c0060000000000056060000000000010000 .white)) (h3004 : Safe .white (position 0x700406000c0060000000000056060000000000010000 .white)) (h2991 : Safe .white (position 0x7000406000c0060000000000056060000000000010000 .white)) (h2986 : Safe .white (position 0x7000000000406000c0060000000000056060000000000010000 .white)) (h2993 : Safe .white (position 0x700000000000406000c0060000000000056060000000000010000 .white)) (h3005 : Safe .white (position 0x7000000000000000000406000c0060000000000056060000000000010000 .white)) (h3006 : Safe .white (position 0x70000000000000000000406000c0060000000000056060000000000010000 .white)) (h3007 : Safe .white (position 0x7000000000040600000060000c00000056060000000000010000 .white)) : Safe .white (position 0x70000000000406000c0060000000000056060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,5),none⟩,some (position 0x70406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,6),(3,5),none⟩,some (position 0x700406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x7000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x7000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,6),(4,6),none⟩,some (position 0x700000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x7000000000000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(3,6),(4,7),none⟩,some (position 0x70000000000000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7000000000040600000060000c00000056060000000000010000 .white)⟩]) (by decide) (.cons h2984 (.cons h3004 (.cons h2991 (.cons h2986 (.cons h2993 (.cons h3005 (.cons h3006 (.cons h3007 .nil))))))))

theorem step3009 (h3008 : Safe .white (position 0x70000000000406000c0060000000000056060000000000010000 .black)) : Safe .white (position 0x70000000000406000c0060500000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x70000000000406000c0060000000000056060000000000010000 .black)⟩]) (by decide) (.cons h3008 .nil)

theorem step3010  : Safe .white (position 0x7040600000060500c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3011 (h2989 : Safe .white (position 0x7406000c0060500000000006060000000000010000 .white)) (h2996 : Safe .white (position 0x700406000c0060500000000006060000000000010000 .white)) (h3003 : Safe .white (position 0x7000000000406000c0060500000000006060000000000010000 .white)) (h3009 : Safe .white (position 0x70000000000406000c0060500000000006060000000000010000 .white)) (h3010 : Safe .white (position 0x7040600000060500c00000006060000000000010000 .white)) : Safe .white (position 0x70406000c0060500000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(1,5),none⟩,some (position 0x7406000c0060500000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x700406000c0060500000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x7000000000406000c0060500000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x70000000000406000c0060500000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7040600000060500c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2989 (.cons h2996 (.cons h3003 (.cons h3009 (.cons h3010 .nil)))))

theorem step3012 (h3011 : Safe .white (position 0x70406000c0060500000000006060000000000010000 .black)) : Safe .white (position 0x70456000c0060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(5,3),none⟩,some (position 0x70406000c0060500000000006060000000000010000 .black)⟩]) (by decide) (.cons h3011 .nil)

theorem step3013  : Safe .white (position 0x406000c0060070000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3014  : Safe .white (position 0x406700c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3015 (h3013 : Safe .white (position 0x406000c0060070000000056060000000000010000 .white)) (h2990 : Safe .white (position 0x406007c0060000000000056060000000000010000 .white)) (h3014 : Safe .white (position 0x406700c0060000000000056060000000000010000 .white)) (h3004 : Safe .white (position 0x700406000c0060000000000056060000000000010000 .white)) (h2991 : Safe .white (position 0x7000406000c0060000000000056060000000000010000 .white)) : Safe .white (position 0x406070c0060000000000056060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x406000c0060070000000056060000000000010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0x406007c0060000000000056060000000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x406700c0060000000000056060000000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x700406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x7000406000c0060000000000056060000000000010000 .white)⟩]) (by decide) (.cons h3013 (.cons h2990 (.cons h3014 (.cons h3004 (.cons h2991 .nil)))))

theorem step3016 (h3015 : Safe .white (position 0x406070c0060000000000056060000000000010000 .black)) : Safe .white (position 0x406070c0060500000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x406070c0060000000000056060000000000010000 .black)⟩]) (by decide) (.cons h3015 .nil)

theorem step3017  : Safe .white (position 0x7406000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3018  : Safe .white (position 0x7040600000060000c00000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3019 (h2990 : Safe .white (position 0x406007c0060000000000056060000000000010000 .white)) (h3017 : Safe .white (position 0x7406000c0060000000000056060000000000010000 .white)) (h3004 : Safe .white (position 0x700406000c0060000000000056060000000000010000 .white)) (h2986 : Safe .white (position 0x7000000000406000c0060000000000056060000000000010000 .white)) (h2992 : Safe .white (position 0x70000000000406000c0060000000000056060000000000010000 .white)) (h3018 : Safe .white (position 0x7040600000060000c00000056060000000000010000 .white)) : Safe .white (position 0x70406000c0060000000000056060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(3,4),none⟩,some (position 0x406007c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x7406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x700406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x7000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x70000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7040600000060000c00000056060000000000010000 .white)⟩]) (by decide) (.cons h2990 (.cons h3017 (.cons h3004 (.cons h2986 (.cons h2992 (.cons h3018 .nil))))))

theorem step3020 (h3019 : Safe .white (position 0x70406000c0060000000000056060000000000010000 .black)) : Safe .white (position 0x70406000c0060500000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x70406000c0060000000000056060000000000010000 .black)⟩]) (by decide) (.cons h3019 .nil)

theorem step3021  : Safe .white (position 0x7000000000000406000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3022  : Safe .white (position 0x700000000000000000000406000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3023  : Safe .white (position 0x70000000000040600000060000c00000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3024 (h3004 : Safe .white (position 0x700406000c0060000000000056060000000000010000 .white)) (h2991 : Safe .white (position 0x7000406000c0060000000000056060000000000010000 .white)) (h2992 : Safe .white (position 0x70000000000406000c0060000000000056060000000000010000 .white)) (h3021 : Safe .white (position 0x7000000000000406000c0060000000000056060000000000010000 .white)) (h3005 : Safe .white (position 0x7000000000000000000406000c0060000000000056060000000000010000 .white)) (h3006 : Safe .white (position 0x70000000000000000000406000c0060000000000056060000000000010000 .white)) (h3022 : Safe .white (position 0x700000000000000000000406000c0060000000000056060000000000010000 .white)) (h3023 : Safe .white (position 0x70000000000040600000060000c00000056060000000000010000 .white)) : Safe .white (position 0x700000000000406000c0060000000000056060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,6),(3,5),none⟩,some (position 0x700406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(4,6),(4,5),none⟩,some (position 0x7000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(4,6),(3,6),none⟩,some (position 0x70000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(4,6),(5,6),none⟩,some (position 0x7000000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(4,6),(3,7),none⟩,some (position 0x7000000000000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(4,6),(4,7),none⟩,some (position 0x70000000000000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(4,6),(5,7),none⟩,some (position 0x700000000000000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000000000040600000060000c00000056060000000000010000 .white)⟩]) (by decide) (.cons h3004 (.cons h2991 (.cons h2992 (.cons h3021 (.cons h3005 (.cons h3006 (.cons h3022 (.cons h3023 .nil))))))))

theorem step3025 (h3024 : Safe .white (position 0x700000000000406000c0060000000000056060000000000010000 .black)) : Safe .white (position 0x700000000000406000c0060500000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x700000000000406000c0060000000000056060000000000010000 .black)⟩]) (by decide) (.cons h3024 .nil)

theorem step3026  : Safe .white (position 0x70040600000060500c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3027 (h3016 : Safe .white (position 0x406070c0060500000000006060000000000010000 .white)) (h3020 : Safe .white (position 0x70406000c0060500000000006060000000000010000 .white)) (h3003 : Safe .white (position 0x7000000000406000c0060500000000006060000000000010000 .white)) (h3009 : Safe .white (position 0x70000000000406000c0060500000000006060000000000010000 .white)) (h3025 : Safe .white (position 0x700000000000406000c0060500000000006060000000000010000 .white)) (h3026 : Safe .white (position 0x70040600000060500c00000006060000000000010000 .white)) : Safe .white (position 0x700406000c0060500000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(4,4),none⟩,some (position 0x406070c0060500000000006060000000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x70406000c0060500000000006060000000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000000000406000c0060500000000006060000000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000406000c0060500000000006060000000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700000000000406000c0060500000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70040600000060500c00000006060000000000010000 .white)⟩]) (by decide) (.cons h3016 (.cons h3020 (.cons h3003 (.cons h3009 (.cons h3025 (.cons h3026 .nil))))))

theorem step3028 (h3027 : Safe .white (position 0x700406000c0060500000000006060000000000010000 .black)) : Safe .white (position 0x700456000c0060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(5,3),none⟩,some (position 0x700406000c0060500000000006060000000000010000 .black)⟩]) (by decide) (.cons h3027 .nil)

theorem step3029  : Safe .white (position 0x406000c0067000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3030  : Safe .white (position 0x700000406000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3031  : Safe .white (position 0x40670000060000c00000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3032 (h3013 : Safe .white (position 0x406000c0060070000000056060000000000010000 .white)) (h3029 : Safe .white (position 0x406000c0067000000000056060000000000010000 .white)) (h2991 : Safe .white (position 0x7000406000c0060000000000056060000000000010000 .white)) (h3030 : Safe .white (position 0x700000406000c0060000000000056060000000000010000 .white)) (h3031 : Safe .white (position 0x40670000060000c00000056060000000000010000 .white)) : Safe .white (position 0x406700c0060000000000056060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x406000c0060070000000056060000000000010000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x406000c0067000000000056060000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x700000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x40670000060000c00000056060000000000010000 .white)⟩]) (by decide) (.cons h3013 (.cons h3029 (.cons h2991 (.cons h3030 (.cons h3031 .nil)))))

theorem step3033 (h3032 : Safe .white (position 0x406700c0060000000000056060000000000010000 .black)) : Safe .white (position 0x406700c0060500000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x406700c0060000000000056060000000000010000 .black)⟩]) (by decide) (.cons h3032 .nil)

theorem step3034  : Safe .white (position 0x70000000000000406000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3035  : Safe .white (position 0x7000000000000000000000406000c0060000000000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3036  : Safe .white (position 0x700000000000040600000060000c00000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3037 (h2991 : Safe .white (position 0x7000406000c0060000000000056060000000000010000 .white)) (h3030 : Safe .white (position 0x700000406000c0060000000000056060000000000010000 .white)) (h2993 : Safe .white (position 0x700000000000406000c0060000000000056060000000000010000 .white)) (h3034 : Safe .white (position 0x70000000000000406000c0060000000000056060000000000010000 .white)) (h3006 : Safe .white (position 0x70000000000000000000406000c0060000000000056060000000000010000 .white)) (h3022 : Safe .white (position 0x700000000000000000000406000c0060000000000056060000000000010000 .white)) (h3035 : Safe .white (position 0x7000000000000000000000406000c0060000000000056060000000000010000 .white)) (h3036 : Safe .white (position 0x700000000000040600000060000c00000056060000000000010000 .white)) : Safe .white (position 0x7000000000000406000c0060000000000056060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,6),(4,5),none⟩,some (position 0x7000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(5,6),(6,5),none⟩,some (position 0x700000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(5,6),(4,6),none⟩,some (position 0x700000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(5,6),(6,6),none⟩,some (position 0x70000000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(5,6),(4,7),none⟩,some (position 0x70000000000000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(5,6),(5,7),none⟩,some (position 0x700000000000000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(5,6),(6,7),none⟩,some (position 0x7000000000000000000000406000c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700000000000040600000060000c00000056060000000000010000 .white)⟩]) (by decide) (.cons h2991 (.cons h3030 (.cons h2993 (.cons h3034 (.cons h3006 (.cons h3022 (.cons h3035 (.cons h3036 .nil))))))))

theorem step3038 (h3037 : Safe .white (position 0x7000000000000406000c0060000000000056060000000000010000 .black)) : Safe .white (position 0x7000000000000406000c0060500000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x7000000000000406000c0060000000000056060000000000010000 .black)⟩]) (by decide) (.cons h3037 .nil)

theorem step3039 (h3016 : Safe .white (position 0x406070c0060500000000006060000000000010000 .white)) (h3033 : Safe .white (position 0x406700c0060500000000006060000000000010000 .white)) (h2996 : Safe .white (position 0x700406000c0060500000000006060000000000010000 .white)) (h3009 : Safe .white (position 0x70000000000406000c0060500000000006060000000000010000 .white)) (h3025 : Safe .white (position 0x700000000000406000c0060500000000006060000000000010000 .white)) (h3038 : Safe .white (position 0x7000000000000406000c0060500000000006060000000000010000 .white)) : Safe .white (position 0x7000406000c0060500000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(4,4),none⟩,some (position 0x406070c0060500000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x406700c0060500000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x700406000c0060500000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x70000000000406000c0060500000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x700000000000406000c0060500000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x7000000000000406000c0060500000000006060000000000010000 .white)⟩]) (by decide) (.cons h3016 (.cons h3033 (.cons h2996 (.cons h3009 (.cons h3025 (.cons h3038 .nil))))))

theorem step3040 (h3039 : Safe .white (position 0x7000406000c0060500000000006060000000000010000 .black)) : Safe .white (position 0x7000456000c0060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(5,3),none⟩,some (position 0x7000406000c0060500000000006060000000000010000 .black)⟩]) (by decide) (.cons h3039 .nil)

theorem step3041  : Safe .white (position 0x45600700060000c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3042 (h2964 : Safe .white (position 0x456000c0060070000000006060000000000010000 .white)) (h2981 : Safe .white (position 0x456070c0060000000000006060000000000010000 .white)) (h3012 : Safe .white (position 0x70456000c0060000000000006060000000000010000 .white)) (h3028 : Safe .white (position 0x700456000c0060000000000006060000000000010000 .white)) (h3040 : Safe .white (position 0x7000456000c0060000000000006060000000000010000 .white)) (h3041 : Safe .white (position 0x45600700060000c00000006060000000000010000 .white)) : Safe .white (position 0x456007c0060000000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0x456000c0060070000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,4),none⟩,some (position 0x456070c0060000000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x70456000c0060000000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700456000c0060000000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x7000456000c0060000000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x45600700060000c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2964 (.cons h2981 (.cons h3012 (.cons h3028 (.cons h3040 (.cons h3041 .nil))))))

theorem step3043 (h3042 : Safe .white (position 0x456007c0060000000000006060000000000010000 .black)) : Safe .white (position 0x4c6007c0060000000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,some (position 0x456007c0060000000000006060000000000010000 .black)⟩]) (by decide) (.cons h3042 .nil)

theorem step3044  : Safe .white (position 0x406000c0060000000000756060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3045  : Safe .white (position 0x406000c0060000000007056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3046  : Safe .white (position 0x40600000060070c00000056060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3047 (h3044 : Safe .white (position 0x406000c0060000000000756060000000000010000 .white)) (h3045 : Safe .white (position 0x406000c0060000000007056060000000000010000 .white)) (h2990 : Safe .white (position 0x406007c0060000000000056060000000000010000 .white)) (h3014 : Safe .white (position 0x406700c0060000000000056060000000000010000 .white)) (h3046 : Safe .white (position 0x40600000060070c00000056060000000000010000 .white)) : Safe .white (position 0x406000c0060070000000056060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x406000c0060000000000756060000000000010000 .white)⟩, ⟨⟨(4,3),(5,2),none⟩,some (position 0x406000c0060000000007056060000000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x406007c0060000000000056060000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x406700c0060000000000056060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x40600000060070c00000056060000000000010000 .white)⟩]) (by decide) (.cons h3044 (.cons h3045 (.cons h2990 (.cons h3014 (.cons h3046 .nil)))))

theorem step3048 (h3047 : Safe .white (position 0x406000c0060070000000056060000000000010000 .black)) : Safe .white (position 0x406000c0060570000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,3),(3,2),none⟩,some (position 0x406000c0060070000000056060000000000010000 .black)⟩]) (by decide) (.cons h3047 .nil)

theorem step3049 (h3048 : Safe .white (position 0x406000c0060570000000006060000000000010000 .white)) (h3016 : Safe .white (position 0x406070c0060500000000006060000000000010000 .white)) (h3020 : Safe .white (position 0x70406000c0060500000000006060000000000010000 .white)) (h2996 : Safe .white (position 0x700406000c0060500000000006060000000000010000 .white)) : Safe .white (position 0x406007c0060500000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0x406000c0060570000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,4),none⟩,some (position 0x406070c0060500000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x70406000c0060500000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700406000c0060500000000006060000000000010000 .white)⟩]) (by decide) (.cons h3048 (.cons h3016 (.cons h3020 (.cons h2996 .nil))))

theorem step3050 (h3049 : Safe .white (position 0x406007c0060500000000006060000000000010000 .black)) : Safe .white (position 0x456007c0060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(5,3),none⟩,some (position 0x406007c0060500000000006060000000000010000 .black)⟩]) (by decide) (.cons h3049 .nil)

theorem step3051  : Safe .white (position 0x476000c0060050000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3052  : Safe .white (position 0x70000000000000406000c0060050000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3053  : Safe .white (position 0x700000000000000406000c0060050000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3054  : Safe .white (position 0x70000040600000060050c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3055 (h2974 : Safe .white (position 0x406700c0060050000000006060000000000010000 .white)) (h3051 : Safe .white (position 0x476000c0060050000000006060000000000010000 .white)) (h2975 : Safe .white (position 0x7000000000000406000c0060050000000006060000000000010000 .white)) (h3052 : Safe .white (position 0x70000000000000406000c0060050000000006060000000000010000 .white)) (h3053 : Safe .white (position 0x700000000000000406000c0060050000000006060000000000010000 .white)) (h3054 : Safe .white (position 0x70000040600000060050c00000006060000000000010000 .white)) : Safe .white (position 0x700000406000c0060050000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x406700c0060050000000006060000000000010000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x476000c0060050000000006060000000000010000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x7000000000000406000c0060050000000006060000000000010000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x70000000000000406000c0060050000000006060000000000010000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x700000000000000406000c0060050000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000040600000060050c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2974 (.cons h3051 (.cons h2975 (.cons h3052 (.cons h3053 (.cons h3054 .nil))))))

theorem step3056 (h3055 : Safe .white (position 0x700000406000c0060050000000006060000000000010000 .black)) : Safe .white (position 0x750000406000c0060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(4,3),none⟩,some (position 0x700000406000c0060050000000006060000000000010000 .black)⟩]) (by decide) (.cons h3055 .nil)

theorem step3057  : Safe .white (position 0x5000040670000060000c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3058 (h2953 : Safe .white (position 0x50000406000c0060700000000006060000000000010000 .white)) (h2958 : Safe .white (position 0x50000406070c0060000000000006060000000000010000 .white)) (h2978 : Safe .white (position 0x57000406000c0060000000000006060000000000010000 .white)) (h3056 : Safe .white (position 0x750000406000c0060000000000006060000000000010000 .white)) (h3057 : Safe .white (position 0x5000040670000060000c00000006060000000000010000 .white)) : Safe .white (position 0x50000406700c0060000000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(5,3),none⟩,some (position 0x50000406000c0060700000000006060000000000010000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x50000406070c0060000000000006060000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x57000406000c0060000000000006060000000000010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x750000406000c0060000000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x5000040670000060000c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2953 (.cons h2958 (.cons h2978 (.cons h3056 (.cons h3057 .nil)))))

theorem step3059 (h3058 : Safe .white (position 0x50000406700c0060000000000006060000000000010000 .black)) : Safe .white (position 0x456700c0060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(5,5),none⟩,some (position 0x50000406700c0060000000000006060000000000010000 .black)⟩]) (by decide) (.cons h3058 .nil)

theorem step3060  : Safe .white (position 0x45607000060000c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3061 (h2964 : Safe .white (position 0x456000c0060070000000006060000000000010000 .white)) (h3050 : Safe .white (position 0x456007c0060000000000006060000000000010000 .white)) (h3059 : Safe .white (position 0x456700c0060000000000006060000000000010000 .white)) (h3028 : Safe .white (position 0x700456000c0060000000000006060000000000010000 .white)) (h3040 : Safe .white (position 0x7000456000c0060000000000006060000000000010000 .white)) (h3060 : Safe .white (position 0x45607000060000c00000006060000000000010000 .white)) : Safe .white (position 0x456070c0060000000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x456000c0060070000000006060000000000010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0x456007c0060000000000006060000000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x456700c0060000000000006060000000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x700456000c0060000000000006060000000000010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x7000456000c0060000000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x45607000060000c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2964 (.cons h3050 (.cons h3059 (.cons h3028 (.cons h3040 (.cons h3060 .nil))))))

theorem step3062 (h3061 : Safe .white (position 0x456070c0060000000000006060000000000010000 .black)) : Safe .white (position 0x4c6070c0060000000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,some (position 0x456070c0060000000000006060000000000010000 .black)⟩]) (by decide) (.cons h3061 .nil)

theorem step3063  : Safe .white (position 0xc600700060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3064  : Safe .white (position 0x70c600000060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3065  : Safe .white (position 0x700c600000060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3066  : Safe .white (position 0x7000c600000060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3067 (h3063 : Safe .white (position 0xc600700060000000000006060004000000010000 .white)) (h3064 : Safe .white (position 0x70c600000060000000000006060004000000010000 .white)) (h3065 : Safe .white (position 0x700c600000060000000000006060004000000010000 .white)) (h3066 : Safe .white (position 0x7000c600000060000000000006060004000000010000 .white)) : Safe .white (position 0xc600070060000000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,4),(3,4),none⟩,some (position 0xc600700060000000000006060004000000010000 .white)⟩, ⟨⟨(2,4),(1,5),none⟩,some (position 0x70c600000060000000000006060004000000010000 .white)⟩, ⟨⟨(2,4),(2,5),none⟩,some (position 0x700c600000060000000000006060004000000010000 .white)⟩, ⟨⟨(2,4),(3,5),none⟩,some (position 0x7000c600000060000000000006060004000000010000 .white)⟩]) (by decide) (.cons h3063 (.cons h3064 (.cons h3065 (.cons h3066 .nil))))

theorem step3068 (h3067 : Safe .white (position 0xc600070060000000000006060004000000010000 .black)) : Safe .white (position 0x4c600070060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc600070060000000000006060004000000010000 .black)⟩]) (by decide) (.cons h3067 .nil)

theorem step3069  : Safe .white (position 0xc600050060700000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3070  : Safe .white (position 0xc600750060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3071  : Safe .white (position 0xc670050060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3072  : Safe .white (position 0x7000c600050060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3073 (h3069 : Safe .white (position 0xc600050060700000000006060004000000010000 .white)) (h3070 : Safe .white (position 0xc600750060000000000006060004000000010000 .white)) (h3071 : Safe .white (position 0xc670050060000000000006060004000000010000 .white)) (h3072 : Safe .white (position 0x7000c600050060000000000006060004000000010000 .white)) : Safe .white (position 0xc607050060000000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(5,3),none⟩,some (position 0xc600050060700000000006060004000000010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0xc600750060000000000006060004000000010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0xc670050060000000000006060004000000010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x7000c600050060000000000006060004000000010000 .white)⟩]) (by decide) (.cons h3069 (.cons h3070 (.cons h3071 (.cons h3072 .nil))))

theorem step3074 (h3073 : Safe .white (position 0xc607050060000000000006060004000000010000 .black)) : Safe .white (position 0x4c607050060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc607050060000000000006060004000000010000 .black)⟩]) (by decide) (.cons h3073 .nil)

theorem step3075  : Safe .white (position 0xc600070060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3076  : Safe .white (position 0x70c600050060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3077  : Safe .white (position 0x70000000000c600050060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3078 (h3075 : Safe .white (position 0xc600070060000000000006060004000000010000 .white)) (h3070 : Safe .white (position 0xc600750060000000000006060004000000010000 .white)) (h3076 : Safe .white (position 0x70c600050060000000000006060004000000010000 .white)) (h3072 : Safe .white (position 0x7000c600050060000000000006060004000000010000 .white)) (h3077 : Safe .white (position 0x70000000000c600050060000000000006060004000000010000 .white)) : Safe .white (position 0x700c600050060000000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(2,4),none⟩,some (position 0xc600070060000000000006060004000000010000 .white)⟩, ⟨⟨(2,5),(3,4),none⟩,some (position 0xc600750060000000000006060004000000010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x70c600050060000000000006060004000000010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x7000c600050060000000000006060004000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x70000000000c600050060000000000006060004000000010000 .white)⟩]) (by decide) (.cons h3075 (.cons h3070 (.cons h3076 (.cons h3072 (.cons h3077 .nil)))))

theorem step3079 (h3078 : Safe .white (position 0x700c600050060000000000006060004000000010000 .black)) : Safe .white (position 0x704c600050060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0x700c600050060000000000006060004000000010000 .black)⟩]) (by decide) (.cons h3078 .nil)

theorem step3080  : Safe .white (position 0xc607050060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3081  : Safe .white (position 0x700c600050060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3082  : Safe .white (position 0x7000000000000c600050060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3083 (h3075 : Safe .white (position 0xc600070060000000000006060004000000010000 .white)) (h3070 : Safe .white (position 0xc600750060000000000006060004000000010000 .white)) (h3080 : Safe .white (position 0xc607050060000000000006060004000000010000 .white)) (h3081 : Safe .white (position 0x700c600050060000000000006060004000000010000 .white)) (h3077 : Safe .white (position 0x70000000000c600050060000000000006060004000000010000 .white)) (h3082 : Safe .white (position 0x7000000000000c600050060000000000006060004000000010000 .white)) : Safe .white (position 0x7000c600050060000000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(2,4),none⟩,some (position 0xc600070060000000000006060004000000010000 .white)⟩, ⟨⟨(3,5),(3,4),none⟩,some (position 0xc600750060000000000006060004000000010000 .white)⟩, ⟨⟨(3,5),(4,4),none⟩,some (position 0xc607050060000000000006060004000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x700c600050060000000000006060004000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x70000000000c600050060000000000006060004000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x7000000000000c600050060000000000006060004000000010000 .white)⟩]) (by decide) (.cons h3075 (.cons h3070 (.cons h3080 (.cons h3081 (.cons h3077 (.cons h3082 .nil))))))

theorem step3084 (h3083 : Safe .white (position 0x7000c600050060000000000006060004000000010000 .black)) : Safe .white (position 0x7004c600050060000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0x7000c600050060000000000006060004000000010000 .black)⟩]) (by decide) (.cons h3083 .nil)

theorem step3085 (h3068 : Safe .white (position 0x4c600070060000000000006060000000000010000 .white)) (h3074 : Safe .white (position 0x4c607050060000000000006060000000000010000 .white)) (h3079 : Safe .white (position 0x704c600050060000000000006060000000000010000 .white)) (h3084 : Safe .white (position 0x7004c600050060000000000006060000000000010000 .white)) : Safe .white (position 0x4c600750060000000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x4c600070060000000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,4),none⟩,some (position 0x4c607050060000000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x704c600050060000000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x7004c600050060000000000006060000000000010000 .white)⟩]) (by decide) (.cons h3068 (.cons h3074 (.cons h3079 (.cons h3084 .nil))))

theorem step3086 (h3085 : Safe .white (position 0x4c600750060000000000006060000000000010000 .black)) : Safe .white (position 0x4c6007c0060050000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(4,3),(2,4),none⟩,some (position 0x4c600750060000000000006060000000000010000 .black)⟩]) (by decide) (.cons h3085 .nil)

theorem step3087 (h3076 : Safe .white (position 0x70c600050060000000000006060004000000010000 .white)) : Safe .white (position 0xc600050760000000000006060004000000010000 .black) :=
  node_sound (es := [⟨⟨(0,4),(1,5),none⟩,some (position 0x70c600050060000000000006060004000000010000 .white)⟩]) (by decide) (.cons h3076 .nil)

theorem step3088 (h3087 : Safe .white (position 0xc600050760000000000006060004000000010000 .black)) : Safe .white (position 0x4c600050760000000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(4,1),none⟩,some (position 0xc600050760000000000006060004000000010000 .black)⟩]) (by decide) (.cons h3087 .nil)

theorem step3089  : Safe .white (position 0x70000000000000000c600050060000000000006060004000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessEarlierStrategy
