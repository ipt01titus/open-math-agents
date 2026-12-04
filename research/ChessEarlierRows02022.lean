import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step2022 (h2000 : Safe .white (position 0xc000700060600060000000060004000005010000 .white)) (h2005 : Safe .white (position 0xc070000060600060000000060004000005010000 .white)) (h2009 : Safe .white (position 0x7000c000000060600060000000060004000005010000 .white)) (h2020 : Safe .white (position 0x700000c000000060600060000000060004000005010000 .white)) (h2012 : Safe .white (position 0x700000000000c000000060600060000000060004000005010000 .white)) (h2017 : Safe .white (position 0x7000000000000c000000060600060000000060004000005010000 .white)) (h2021 : Safe .white (position 0x70000000000000c000000060600060000000060004000005010000 .white)) : Safe .white (position 0x70000c000000060600060000000060004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0xc000700060600060000000060004000005010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0xc070000060600060000000060004000005010000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x7000c000000060600060000000060004000005010000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x700000c000000060600060000000060004000005010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x700000000000c000000060600060000000060004000005010000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x7000000000000c000000060600060000000060004000005010000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x70000000000000c000000060600060000000060004000005010000 .white)⟩]) (by decide) (.cons h2000 (.cons h2005 (.cons h2009 (.cons h2020 (.cons h2012 (.cons h2017 (.cons h2021 .nil)))))))

theorem step2023 (h2022 : Safe .white (position 0x70000c000000060600060000000060004000005010000 .black)) : Safe .white (position 0x70000c000000060600060000000060000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0x70000c000000060600060000000060004000005010000 .black)⟩]) (by decide) (.cons h2022 .nil)

theorem step2024 (h2002 : Safe .white (position 0xc000000060607060000000060000000005410000 .white)) (h2007 : Safe .white (position 0xc000000060670060000000060000000005410000 .white)) (h2014 : Safe .white (position 0x700c000000060600060000000060000000005410000 .white)) (h2019 : Safe .white (position 0x7000c000000060600060000000060000000005410000 .white)) (h2023 : Safe .white (position 0x70000c000000060600060000000060000000005410000 .white)) : Safe .white (position 0xc000700060600060000000060000000005410000 .black) :=
  node_sound (es := [⟨⟨(3,4),(3,3),none⟩,some (position 0xc000000060607060000000060000000005410000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0xc000000060670060000000060000000005410000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x700c000000060600060000000060000000005410000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x7000c000000060600060000000060000000005410000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x70000c000000060600060000000060000000005410000 .white)⟩]) (by decide) (.cons h2002 (.cons h2007 (.cons h2014 (.cons h2019 (.cons h2023 .nil)))))

theorem step2025 (h2024 : Safe .white (position 0xc000700060600060000000060000000005410000 .black)) : Safe .white (position 0xc0007000606000c0000006060000000005410000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,some (position 0xc000700060600060000000060000000005410000 .black)⟩]) (by decide) (.cons h2024 .nil)

theorem step2026  : Safe .white (position 0x6060004c000706060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2027  : Safe .white (position 0x6060074c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2028  : Safe .white (position 0x6067004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2029 (h2026 : Safe .white (position 0x6060004c000706060000000005014000 .white)) (h2027 : Safe .white (position 0x6060074c000006060000000005014000 .white)) (h2028 : Safe .white (position 0x6067004c000006060000000005014000 .white)) : Safe .white (position 0x6060004c000076060000000005014000 .black) :=
  node_sound (es := [⟨⟨(3,2),(4,2),none⟩,some (position 0x6060004c000706060000000005014000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x6060074c000006060000000005014000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x6067004c000006060000000005014000 .white)⟩]) (by decide) (.cons h2026 (.cons h2027 (.cons h2028 .nil)))

theorem step2030 (h2029 : Safe .white (position 0x6060004c000076060000000005014000 .black)) : Safe .white (position 0x400000006060004c000076060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(3,0),none⟩,some (position 0x6060004c000076060000000005014000 .black)⟩]) (by decide) (.cons h2029 .nil)

theorem step2031  : Safe .white (position 0x6060004c000076060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2032  : Safe .white (position 0x6070004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2033 (h2031 : Safe .white (position 0x6060004c000076060000000005014000 .white)) (h2028 : Safe .white (position 0x6067004c000006060000000005014000 .white)) (h2032 : Safe .white (position 0x6070004c000006060000000005014000 .white)) : Safe .white (position 0x6060004c000706060000000005014000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x6060004c000076060000000005014000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x6067004c000006060000000005014000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x6070004c000006060000000005014000 .white)⟩]) (by decide) (.cons h2031 (.cons h2028 (.cons h2032 .nil)))

theorem step2034 (h2033 : Safe .white (position 0x6060004c000706060000000005014000 .black)) : Safe .white (position 0x400000006060004c000706060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(3,0),none⟩,some (position 0x6060004c000706060000000005014000 .black)⟩]) (by decide) (.cons h2033 .nil)

theorem step2035  : Safe .white (position 0x6000004c000706060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2036  : Safe .white (position 0x6000004c070006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2037  : Safe .white (position 0x6007004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2038  : Safe .white (position 0x700006000004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2039  : Safe .white (position 0x7000006000004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2040 (h2035 : Safe .white (position 0x6000004c000706060000000005014000 .white)) (h2036 : Safe .white (position 0x6000004c070006060000000005014000 .white)) (h2037 : Safe .white (position 0x6007004c000006060000000005014000 .white)) (h2038 : Safe .white (position 0x700006000004c000006060000000005014000 .white)) (h2039 : Safe .white (position 0x7000006000004c000006060000000005014000 .white)) : Safe .white (position 0x6070004c000006060000000005014000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x6000004c000706060000000005014000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x6000004c070006060000000005014000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x6007004c000006060000000005014000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x700006000004c000006060000000005014000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x7000006000004c000006060000000005014000 .white)⟩]) (by decide) (.cons h2035 (.cons h2036 (.cons h2037 (.cons h2038 (.cons h2039 .nil)))))

theorem step2041 (h2040 : Safe .white (position 0x6070004c000006060000000005014000 .black)) : Safe .white (position 0x400000006070004c000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(3,0),none⟩,some (position 0x6070004c000006060000000005014000 .black)⟩]) (by decide) (.cons h2040 .nil)

theorem step2042  : Safe .white (position 0x700000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2043  : Safe .white (position 0x70000000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2044 (h2027 : Safe .white (position 0x6060074c000006060000000005014000 .white)) (h2028 : Safe .white (position 0x6067004c000006060000000005014000 .white)) (h2042 : Safe .white (position 0x700000000006060004c000006060000000005014000 .white)) (h2043 : Safe .white (position 0x70000000000006060004c000006060000000005014000 .white)) : Safe .white (position 0x70006060004c000006060000000005014000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x6060074c000006060000000005014000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0x6067004c000006060000000005014000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x700000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x70000000000006060004c000006060000000005014000 .white)⟩]) (by decide) (.cons h2027 (.cons h2028 (.cons h2042 (.cons h2043 .nil))))

theorem step2045 (h2044 : Safe .white (position 0x70006060004c000006060000000005014000 .black)) : Safe .white (position 0x400070006060004c000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(3,0),none⟩,some (position 0x70006060004c000006060000000005014000 .black)⟩]) (by decide) (.cons h2044 .nil)

theorem step2046  : Safe .white (position 0x700000000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2047  : Safe .white (position 0x7000000000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2048 (h2028 : Safe .white (position 0x6067004c000006060000000005014000 .white)) (h2032 : Safe .white (position 0x6070004c000006060000000005014000 .white)) (h2043 : Safe .white (position 0x70000000000006060004c000006060000000005014000 .white)) (h2046 : Safe .white (position 0x700000000000006060004c000006060000000005014000 .white)) (h2047 : Safe .white (position 0x7000000000000006060004c000006060000000005014000 .white)) : Safe .white (position 0x7000006060004c000006060000000005014000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x6067004c000006060000000005014000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x6070004c000006060000000005014000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000000000006060004c000006060000000005014000 .white)⟩]) (by decide) (.cons h2028 (.cons h2032 (.cons h2043 (.cons h2046 (.cons h2047 .nil)))))

theorem step2049 (h2048 : Safe .white (position 0x7000006060004c000006060000000005014000 .black)) : Safe .white (position 0x407000006060004c000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(3,0),none⟩,some (position 0x7000006060004c000006060000000005014000 .black)⟩]) (by decide) (.cons h2048 .nil)

theorem step2050 (h2030 : Safe .white (position 0x400000006060004c000076060000000005010000 .white)) (h2034 : Safe .white (position 0x400000006060004c000706060000000005010000 .white)) (h2041 : Safe .white (position 0x400000006070004c000006060000000005010000 .white)) (h2045 : Safe .white (position 0x400070006060004c000006060000000005010000 .white)) (h2049 : Safe .white (position 0x407000006060004c000006060000000005010000 .white)) : Safe .white (position 0x400000006067004c000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x400000006060004c000076060000000005010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x400000006060004c000706060000000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x400000006070004c000006060000000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x400070006060004c000006060000000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x407000006060004c000006060000000005010000 .white)⟩]) (by decide) (.cons h2030 (.cons h2034 (.cons h2041 (.cons h2045 (.cons h2049 .nil)))))

theorem step2051 (h2050 : Safe .white (position 0x400000006067004c000006060000000005010000 .black)) : Safe .white (position 0xc00000006067004c000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x400000006067004c000006060000000005010000 .black)⟩]) (by decide) (.cons h2050 .nil)

theorem step2052  : Safe .white (position 0x7000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2053  : Safe .white (position 0x70000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2054 (h2027 : Safe .white (position 0x6060074c000006060000000005014000 .white)) (h2052 : Safe .white (position 0x7000000006060004c000006060000000005014000 .white)) (h2053 : Safe .white (position 0x70000000006060004c000006060000000005014000 .white)) (h2042 : Safe .white (position 0x700000000006060004c000006060000000005014000 .white)) : Safe .white (position 0x706060004c000006060000000005014000 .black) :=
  node_sound (es := [⟨⟨(1,4),(2,3),none⟩,some (position 0x6060074c000006060000000005014000 .white)⟩, ⟨⟨(1,4),(0,5),none⟩,some (position 0x7000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(1,4),(1,5),none⟩,some (position 0x70000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(1,4),(2,5),none⟩,some (position 0x700000000006060004c000006060000000005014000 .white)⟩]) (by decide) (.cons h2027 (.cons h2052 (.cons h2053 (.cons h2042 .nil))))

theorem step2055 (h2054 : Safe .white (position 0x706060004c000006060000000005014000 .black)) : Safe .white (position 0x400000706060004c000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(3,0),none⟩,some (position 0x706060004c000006060000000005014000 .black)⟩]) (by decide) (.cons h2054 .nil)

theorem step2056  : Safe .white (position 0x706060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2057  : Safe .white (position 0x700000000000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2058  : Safe .white (position 0x7000000000000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2059  : Safe .white (position 0x70000000000000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2060 (h2056 : Safe .white (position 0x706060004c000006060000000005014000 .white)) (h2052 : Safe .white (position 0x7000000006060004c000006060000000005014000 .white)) (h2042 : Safe .white (position 0x700000000006060004c000006060000000005014000 .white)) (h2057 : Safe .white (position 0x700000000000000006060004c000006060000000005014000 .white)) (h2058 : Safe .white (position 0x7000000000000000006060004c000006060000000005014000 .white)) (h2059 : Safe .white (position 0x70000000000000000006060004c000006060000000005014000 .white)) : Safe .white (position 0x70000000006060004c000006060000000005014000 .black) :=
  node_sound (es := [⟨⟨(1,5),(1,4),none⟩,some (position 0x706060004c000006060000000005014000 .white)⟩, ⟨⟨(1,5),(0,5),none⟩,some (position 0x7000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x700000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x700000000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(1,5),(1,6),none⟩,some (position 0x7000000000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x70000000000000000006060004c000006060000000005014000 .white)⟩]) (by decide) (.cons h2056 (.cons h2052 (.cons h2042 (.cons h2057 (.cons h2058 (.cons h2059 .nil))))))

theorem step2061 (h2060 : Safe .white (position 0x70000000006060004c000006060000000005014000 .black)) : Safe .white (position 0x70400000006060004c000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(3,0),none⟩,some (position 0x70000000006060004c000006060000000005014000 .black)⟩]) (by decide) (.cons h2060 .nil)

theorem step2062  : Safe .white (position 0x70000000000000000000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2063  : Safe .white (position 0x700000000000000000000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2064  : Safe .white (position 0x7000000000000000000000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2065 (h2052 : Safe .white (position 0x7000000006060004c000006060000000005014000 .white)) (h2053 : Safe .white (position 0x70000000006060004c000006060000000005014000 .white)) (h2042 : Safe .white (position 0x700000000006060004c000006060000000005014000 .white)) (h2057 : Safe .white (position 0x700000000000000006060004c000006060000000005014000 .white)) (h2059 : Safe .white (position 0x70000000000000000006060004c000006060000000005014000 .white)) (h2062 : Safe .white (position 0x70000000000000000000000006060004c000006060000000005014000 .white)) (h2063 : Safe .white (position 0x700000000000000000000000006060004c000006060000000005014000 .white)) (h2064 : Safe .white (position 0x7000000000000000000000000006060004c000006060000000005014000 .white)) : Safe .white (position 0x7000000000000000006060004c000006060000000005014000 .black) :=
  node_sound (es := [⟨⟨(1,6),(0,5),none⟩,some (position 0x7000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(1,6),(1,5),none⟩,some (position 0x70000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(1,6),(2,5),none⟩,some (position 0x700000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(1,6),(0,6),none⟩,some (position 0x700000000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(1,6),(2,6),none⟩,some (position 0x70000000000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(1,6),(0,7),none⟩,some (position 0x70000000000000000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(1,6),(1,7),none⟩,some (position 0x700000000000000000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(1,6),(2,7),none⟩,some (position 0x7000000000000000000000000006060004c000006060000000005014000 .white)⟩]) (by decide) (.cons h2052 (.cons h2053 (.cons h2042 (.cons h2057 (.cons h2059 (.cons h2062 (.cons h2063 (.cons h2064 .nil))))))))

theorem step2066 (h2065 : Safe .white (position 0x7000000000000000006060004c000006060000000005014000 .black)) : Safe .white (position 0x7000000000400000006060004c000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(3,0),none⟩,some (position 0x7000000000000000006060004c000006060000000005014000 .black)⟩]) (by decide) (.cons h2065 .nil)

theorem step2067  : Safe .white (position 0x700000000000000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2068  : Safe .white (position 0x70000000000000000000000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2069 (h2053 : Safe .white (position 0x70000000006060004c000006060000000005014000 .white)) (h2042 : Safe .white (position 0x700000000006060004c000006060000000005014000 .white)) (h2058 : Safe .white (position 0x7000000000000000006060004c000006060000000005014000 .white)) (h2067 : Safe .white (position 0x700000000000000000006060004c000006060000000005014000 .white)) (h2063 : Safe .white (position 0x700000000000000000000000006060004c000006060000000005014000 .white)) (h2064 : Safe .white (position 0x7000000000000000000000000006060004c000006060000000005014000 .white)) (h2068 : Safe .white (position 0x70000000000000000000000000006060004c000006060000000005014000 .white)) : Safe .white (position 0x70000000000000000006060004c000006060000000005014000 .black) :=
  node_sound (es := [⟨⟨(2,6),(1,5),none⟩,some (position 0x70000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(2,6),(2,5),none⟩,some (position 0x700000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(2,6),(1,6),none⟩,some (position 0x7000000000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x700000000000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x700000000000000000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(2,6),(2,7),none⟩,some (position 0x7000000000000000000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x70000000000000000000000000006060004c000006060000000005014000 .white)⟩]) (by decide) (.cons h2053 (.cons h2042 (.cons h2058 (.cons h2067 (.cons h2063 (.cons h2064 (.cons h2068 .nil)))))))

theorem step2070 (h2069 : Safe .white (position 0x70000000000000000006060004c000006060000000005014000 .black)) : Safe .white (position 0x70000000000400000006060004c000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(3,0),none⟩,some (position 0x70000000000000000006060004c000006060000000005014000 .black)⟩]) (by decide) (.cons h2069 .nil)

theorem step2071  : Safe .white (position 0x700000000000000000000000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2072 (h2042 : Safe .white (position 0x700000000006060004c000006060000000005014000 .white)) (h2043 : Safe .white (position 0x70000000000006060004c000006060000000005014000 .white)) (h2059 : Safe .white (position 0x70000000000000000006060004c000006060000000005014000 .white)) (h2064 : Safe .white (position 0x7000000000000000000000000006060004c000006060000000005014000 .white)) (h2068 : Safe .white (position 0x70000000000000000000000000006060004c000006060000000005014000 .white)) (h2071 : Safe .white (position 0x700000000000000000000000000006060004c000006060000000005014000 .white)) : Safe .white (position 0x700000000000000000006060004c000006060000000005014000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,5),none⟩,some (position 0x700000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x70000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x70000000000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(3,6),(2,7),none⟩,some (position 0x7000000000000000000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x70000000000000000000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(3,6),(4,7),none⟩,some (position 0x700000000000000000000000000006060004c000006060000000005014000 .white)⟩]) (by decide) (.cons h2042 (.cons h2043 (.cons h2059 (.cons h2064 (.cons h2068 (.cons h2071 .nil))))))

theorem step2073 (h2072 : Safe .white (position 0x700000000000000000006060004c000006060000000005014000 .black)) : Safe .white (position 0x700000000000400000006060004c000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(3,0),none⟩,some (position 0x700000000000000000006060004c000006060000000005014000 .black)⟩]) (by decide) (.cons h2072 .nil)

theorem step2074 (h2055 : Safe .white (position 0x400000706060004c000006060000000005010000 .white)) (h2045 : Safe .white (position 0x400070006060004c000006060000000005010000 .white)) (h2061 : Safe .white (position 0x70400000006060004c000006060000000005010000 .white)) (h2066 : Safe .white (position 0x7000000000400000006060004c000006060000000005010000 .white)) (h2070 : Safe .white (position 0x70000000000400000006060004c000006060000000005010000 .white)) (h2073 : Safe .white (position 0x700000000000400000006060004c000006060000000005010000 .white)) : Safe .white (position 0x700400000006060004c000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(1,4),none⟩,some (position 0x400000706060004c000006060000000005010000 .white)⟩, ⟨⟨(2,5),(3,4),none⟩,some (position 0x400070006060004c000006060000000005010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x70400000006060004c000006060000000005010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x7000000000400000006060004c000006060000000005010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x70000000000400000006060004c000006060000000005010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x700000000000400000006060004c000006060000000005010000 .white)⟩]) (by decide) (.cons h2055 (.cons h2045 (.cons h2061 (.cons h2066 (.cons h2070 (.cons h2073 .nil))))))

theorem step2075 (h2074 : Safe .white (position 0x700400000006060004c000006060000000005010000 .black)) : Safe .white (position 0x700c00000006060004c000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x700400000006060004c000006060000000005010000 .black)⟩]) (by decide) (.cons h2074 .nil)

theorem step2076  : Safe .white (position 0x7000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2077  : Safe .white (position 0x70000000000000000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2078  : Safe .white (position 0x700000000000000000000006060004c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2079 (h2076 : Safe .white (position 0x7000006060004c000006060000000005014000 .white)) (h2043 : Safe .white (position 0x70000000000006060004c000006060000000005014000 .white)) (h2047 : Safe .white (position 0x7000000000000006060004c000006060000000005014000 .white)) (h2077 : Safe .white (position 0x70000000000000000000006060004c000006060000000005014000 .white)) (h2078 : Safe .white (position 0x700000000000000000000006060004c000006060000000005014000 .white)) : Safe .white (position 0x700000000000006060004c000006060000000005014000 .black) :=
  node_sound (es := [⟨⟨(5,5),(5,4),none⟩,some (position 0x7000006060004c000006060000000005014000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x70000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(5,5),(6,5),none⟩,some (position 0x7000000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x70000000000000000000006060004c000006060000000005014000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x700000000000000000000006060004c000006060000000005014000 .white)⟩]) (by decide) (.cons h2076 (.cons h2043 (.cons h2047 (.cons h2077 (.cons h2078 .nil)))))

theorem step2080 (h2079 : Safe .white (position 0x700000000000006060004c000006060000000005014000 .black)) : Safe .white (position 0x700000400000006060004c000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(3,0),none⟩,some (position 0x700000000000006060004c000006060000000005014000 .black)⟩]) (by decide) (.cons h2079 .nil)

theorem step2081 (h2045 : Safe .white (position 0x400070006060004c000006060000000005010000 .white)) (h2049 : Safe .white (position 0x407000006060004c000006060000000005010000 .white)) (h2080 : Safe .white (position 0x700000400000006060004c000006060000000005010000 .white)) (h2073 : Safe .white (position 0x700000000000400000006060004c000006060000000005010000 .white)) : Safe .white (position 0x70000400000006060004c000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0x400070006060004c000006060000000005010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x407000006060004c000006060000000005010000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x700000400000006060004c000006060000000005010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x700000000000400000006060004c000006060000000005010000 .white)⟩]) (by decide) (.cons h2045 (.cons h2049 (.cons h2080 (.cons h2073 .nil))))

theorem step2082 (h2081 : Safe .white (position 0x70000400000006060004c000006060000000005010000 .black)) : Safe .white (position 0x70000c00000006060004c000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x70000400000006060004c000006060000000005010000 .black)⟩]) (by decide) (.cons h2081 .nil)

theorem step2083 (h2051 : Safe .white (position 0xc00000006067004c000006060004000005010000 .white)) (h2075 : Safe .white (position 0x700c00000006060004c000006060004000005010000 .white)) (h2082 : Safe .white (position 0x70000c00000006060004c000006060004000005010000 .white)) : Safe .white (position 0xc00070006060004c000006060004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0xc00000006067004c000006060004000005010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x700c00000006060004c000006060004000005010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x70000c00000006060004c000006060004000005010000 .white)⟩]) (by decide) (.cons h2051 (.cons h2075 (.cons h2082 .nil)))

theorem step2084 (h2083 : Safe .white (position 0xc00070006060004c000006060004000005010000 .black)) : Safe .white (position 0xc00070006060004c000006060000000005410000 .white) :=
  node_sound (es := [⟨⟨(5,0),(4,1),none⟩,some (position 0xc00070006060004c000006060004000005010000 .black)⟩]) (by decide) (.cons h2083 .nil)

theorem step2085 (h1965 : Safe .white (position 0xc000000c60670040000006060000000005410000 .white)) (h1983 : Safe .white (position 0x700c000000c60600040000006060000000005410000 .white)) (h1996 : Safe .white (position 0x70000c000000c60600040000006060000000005410000 .white)) (h2025 : Safe .white (position 0xc0007000606000c0000006060000000005410000 .white)) (h2084 : Safe .white (position 0xc00070006060004c000006060000000005410000 .white)) : Safe .white (position 0xc000700c60600040000006060000000005410000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0xc000000c60670040000006060000000005410000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x700c000000c60600040000006060000000005410000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x70000c000000c60600040000006060000000005410000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0xc0007000606000c0000006060000000005410000 .white)⟩, ⟨⟨(0,4),(0,3),none⟩,some (position 0xc00070006060004c000006060000000005410000 .white)⟩]) (by decide) (.cons h1965 (.cons h1983 (.cons h1996 (.cons h2025 (.cons h2084 .nil)))))

theorem step2086 (h2085 : Safe .white (position 0xc000700c60600040000006060000000005410000 .black)) : Safe .white (position 0xc000740c60600000000006060000000005410000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,3),none⟩,some (position 0xc000700c60600040000006060000000005410000 .black)⟩]) (by decide) (.cons h2085 .nil)

theorem step2087 (e11684 : Safe .white (position 0xc070040c60600006000006000000000005410000 .black)) : Safe .white (position 0xc070040c60600000000006060000000005410000 .white) :=
  node_sound (es := [⟨⟨(0,2),(0,3),none⟩,some (position 0xc070040c60600006000006000000000005410000 .black)⟩]) (by decide) (.cons e11684 .nil)

theorem step2088 (e2793 : Safe .white (position 0x4000040c60600006000076000000000005010000 .white)) (e2068 : Safe .white (position 0x4000040c60700006000006000000000005010000 .white)) (e1004 : Safe .white (position 0x4000740c60600006000006000000000005010000 .white)) (e2072 : Safe .white (position 0x4070040c60600006000006000000000005010000 .white)) : Safe .white (position 0x4000040c60670006000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x4000040c60600006000076000000000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x4000040c60700006000006000000000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x4000740c60600006000006000000000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x4070040c60600006000006000000000005010000 .white)⟩]) (by decide) (.cons e2793 (.cons e2068 (.cons e1004 (.cons e2072 .nil))))

theorem step2089 (h2088 : Safe .white (position 0x4000040c60670006000006000000000005010000 .black)) : Safe .white (position 0x4000040c60670000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,2),(0,3),none⟩,some (position 0x4000040c60670006000006000000000005010000 .black)⟩]) (by decide) (.cons h2088 .nil)

theorem step2090 (e2916 : Safe .white (position 0x4000040c60700006000006000000000005010000 .black)) : Safe .white (position 0x4000040c60700000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,2),(0,3),none⟩,some (position 0x4000040c60700006000006000000000005010000 .black)⟩]) (by decide) (.cons e2916 .nil)

theorem step2091 (e2080 : Safe .white (position 0x700004000040c60600006000006000000000005010000 .black)) : Safe .white (position 0x700004000040c60600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,2),(0,3),none⟩,some (position 0x700004000040c60600006000006000000000005010000 .black)⟩]) (by decide) (.cons e2080 .nil)

theorem step2092 (e2073 : Safe .white (position 0x7000004000040c60600006000006000000000005010000 .black)) : Safe .white (position 0x7000004000040c60600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,2),(0,3),none⟩,some (position 0x7000004000040c60600006000006000000000005010000 .black)⟩]) (by decide) (.cons e2073 .nil)

theorem step2093  : Safe .white (position 0x4006067000c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2094  : Safe .white (position 0x4006070000c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2095  : Safe .white (position 0x70000000004006060000c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2096  : Safe .white (position 0x700000000004006060000c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2097  : Safe .white (position 0x7000000000004006060000c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2098 (h2093 : Safe .white (position 0x4006067000c000006060000000005014000 .white)) (h2094 : Safe .white (position 0x4006070000c000006060000000005014000 .white)) (h2095 : Safe .white (position 0x70000000004006060000c000006060000000005014000 .white)) (h2096 : Safe .white (position 0x700000000004006060000c000006060000000005014000 .white)) (h2097 : Safe .white (position 0x7000000000004006060000c000006060000000005014000 .white)) : Safe .white (position 0x7004006060000c000006060000000005014000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x4006067000c000006060000000005014000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x4006070000c000006060000000005014000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x70000000004006060000c000006060000000005014000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x700000000004006060000c000006060000000005014000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x7000000000004006060000c000006060000000005014000 .white)⟩]) (by decide) (.cons h2093 (.cons h2094 (.cons h2095 (.cons h2096 (.cons h2097 .nil)))))

theorem step2099 (h2098 : Safe .white (position 0x7004006060000c000006060000000005014000 .black)) : Safe .white (position 0x407004006060000c000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(3,0),none⟩,some (position 0x7004006060000c000006060000000005014000 .black)⟩]) (by decide) (.cons h2098 .nil)

theorem step2100 (h2089 : Safe .white (position 0x4000040c60670000000006060000000005010000 .white)) (h2090 : Safe .white (position 0x4000040c60700000000006060000000005010000 .white)) (h2091 : Safe .white (position 0x700004000040c60600000000006060000000005010000 .white)) (h2092 : Safe .white (position 0x7000004000040c60600000000006060000000005010000 .white)) (h2099 : Safe .white (position 0x407004006060000c000006060000000005010000 .white)) : Safe .white (position 0x4070040c60600000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x4000040c60670000000006060000000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x4000040c60700000000006060000000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700004000040c60600000000006060000000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000004000040c60600000000006060000000005010000 .white)⟩, ⟨⟨(0,4),(0,3),none⟩,some (position 0x407004006060000c000006060000000005010000 .white)⟩]) (by decide) (.cons h2089 (.cons h2090 (.cons h2091 (.cons h2092 (.cons h2099 .nil)))))

theorem step2101 (h2100 : Safe .white (position 0x4070040c60600000000006060000000005010000 .black)) : Safe .white (position 0xc070040c60600000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x4070040c60600000000006060000000005010000 .black)⟩]) (by decide) (.cons h2100 .nil)

theorem step2102 (e2078 : Safe .white (position 0x70000c000040c60600006000006000004000005010000 .black)) : Safe .white (position 0x70000c000040c60600000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,2),(0,3),none⟩,some (position 0x70000c000040c60600006000006000004000005010000 .black)⟩]) (by decide) (.cons e2078 .nil)

theorem step2103 (e2097 : Safe .white (position 0x7000000c000040c60600006000006000004000005010000 .black)) : Safe .white (position 0x7000000c000040c60600000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,2),(0,3),none⟩,some (position 0x7000000c000040c60600006000006000004000005010000 .black)⟩]) (by decide) (.cons e2097 .nil)

theorem step2104 (e1858 : Safe .white (position 0x7000000000000004000040c60600006000006000000000005010000 .black)) : Safe .white (position 0x7000000000000004000040c60600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,2),(0,3),none⟩,some (position 0x7000000000000004000040c60600006000006000000000005010000 .black)⟩]) (by decide) (.cons e1858 .nil)

theorem step2105 (e2099 : Safe .white (position 0x700000000000000000000004000040c60600006000006000000000005010000 .black)) : Safe .white (position 0x700000000000000000000004000040c60600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,2),(0,3),none⟩,some (position 0x700000000000000000000004000040c60600006000006000000000005010000 .black)⟩]) (by decide) (.cons e2099 .nil)

theorem step2106 (h2091 : Safe .white (position 0x700004000040c60600000000006060000000005010000 .white)) (h2092 : Safe .white (position 0x7000004000040c60600000000006060000000005010000 .white)) (h2104 : Safe .white (position 0x7000000000000004000040c60600000000006060000000005010000 .white)) (h2105 : Safe .white (position 0x700000000000000000000004000040c60600000000006060000000005010000 .white)) : Safe .white (position 0x700000000000004000040c60600000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,6),(4,5),none⟩,some (position 0x700004000040c60600000000006060000000005010000 .white)⟩, ⟨⟨(5,6),(5,5),none⟩,some (position 0x7000004000040c60600000000006060000000005010000 .white)⟩, ⟨⟨(5,6),(6,6),none⟩,some (position 0x7000000000000004000040c60600000000006060000000005010000 .white)⟩, ⟨⟨(5,6),(6,7),none⟩,some (position 0x700000000000000000000004000040c60600000000006060000000005010000 .white)⟩]) (by decide) (.cons h2091 (.cons h2092 (.cons h2104 (.cons h2105 .nil))))

theorem step2107 (h2106 : Safe .white (position 0x700000000000004000040c60600000000006060000000005010000 .black)) : Safe .white (position 0x70000000000000c000040c60600000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x700000000000004000040c60600000000006060000000005010000 .black)⟩]) (by decide) (.cons h2106 .nil)

theorem step2108 (e2094 : Safe .white (position 0x700000004000040c60600006000006000000000005010000 .black)) : Safe .white (position 0x700000004000040c60600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,2),(0,3),none⟩,some (position 0x700000004000040c60600006000006000000000005010000 .black)⟩]) (by decide) (.cons e2094 .nil)

theorem step2109 (e1862 : Safe .white (position 0x70000000000000004000040c60600006000006000000000005010000 .black)) : Safe .white (position 0x70000000000000004000040c60600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,2),(0,3),none⟩,some (position 0x70000000000000004000040c60600006000006000000000005010000 .black)⟩]) (by decide) (.cons e1862 .nil)

theorem step2110 (e1864 : Safe .white (position 0x7000000000000000000000004000040c60600006000006000000000005010000 .black)) : Safe .white (position 0x7000000000000000000000004000040c60600000000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,2),(0,3),none⟩,some (position 0x7000000000000000000000004000040c60600006000006000000000005010000 .black)⟩]) (by decide) (.cons e1864 .nil)

theorem step2111  : Safe .white (position 0x70000000000004006060000c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2112  : Safe .white (position 0x70000000000000000004006060000c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2113  : Safe .white (position 0x7000000000000000000004006060000c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2114  : Safe .white (position 0x70000000000000000000000000004006060000c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2115  : Safe .white (position 0x700000000000000000000000000004006060000c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2116 (h2096 : Safe .white (position 0x700000000004006060000c000006060000000005014000 .white)) (h2097 : Safe .white (position 0x7000000000004006060000c000006060000000005014000 .white)) (h2111 : Safe .white (position 0x70000000000004006060000c000006060000000005014000 .white)) (h2112 : Safe .white (position 0x70000000000000000004006060000c000006060000000005014000 .white)) (h2113 : Safe .white (position 0x7000000000000000000004006060000c000006060000000005014000 .white)) (h2114 : Safe .white (position 0x70000000000000000000000000004006060000c000006060000000005014000 .white)) (h2115 : Safe .white (position 0x700000000000000000000000000004006060000c000006060000000005014000 .white)) : Safe .white (position 0x700000000000000000004006060000c000006060000000005014000 .black) :=
  node_sound (es := [⟨⟨(6,6),(5,5),none⟩,some (position 0x700000000004006060000c000006060000000005014000 .white)⟩, ⟨⟨(6,6),(6,5),none⟩,some (position 0x7000000000004006060000c000006060000000005014000 .white)⟩, ⟨⟨(6,6),(7,5),none⟩,some (position 0x70000000000004006060000c000006060000000005014000 .white)⟩, ⟨⟨(6,6),(5,6),none⟩,some (position 0x70000000000000000004006060000c000006060000000005014000 .white)⟩, ⟨⟨(6,6),(7,6),none⟩,some (position 0x7000000000000000000004006060000c000006060000000005014000 .white)⟩, ⟨⟨(6,6),(6,7),none⟩,some (position 0x70000000000000000000000000004006060000c000006060000000005014000 .white)⟩, ⟨⟨(6,6),(7,7),none⟩,some (position 0x700000000000000000000000000004006060000c000006060000000005014000 .white)⟩]) (by decide) (.cons h2096 (.cons h2097 (.cons h2111 (.cons h2112 (.cons h2113 (.cons h2114 (.cons h2115 .nil)))))))

theorem step2117 (h2116 : Safe .white (position 0x700000000000000000004006060000c000006060000000005014000 .black)) : Safe .white (position 0x700000000000000400004006060000c000006060000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(3,0),none⟩,some (position 0x700000000000000000004006060000c000006060000000005014000 .black)⟩]) (by decide) (.cons h2116 .nil)

theorem step2118 (h2092 : Safe .white (position 0x7000004000040c60600000000006060000000005010000 .white)) (h2108 : Safe .white (position 0x700000004000040c60600000000006060000000005010000 .white)) (h2109 : Safe .white (position 0x70000000000000004000040c60600000000006060000000005010000 .white)) (h2105 : Safe .white (position 0x700000000000000000000004000040c60600000000006060000000005010000 .white)) (h2110 : Safe .white (position 0x7000000000000000000000004000040c60600000000006060000000005010000 .white)) (h2117 : Safe .white (position 0x700000000000000400004006060000c000006060000000005010000 .white)) : Safe .white (position 0x7000000000000004000040c60600000000006060000000005010000 .black) :=
  node_sound (es := [⟨⟨(6,6),(5,5),none⟩,some (position 0x7000004000040c60600000000006060000000005010000 .white)⟩, ⟨⟨(6,6),(7,5),none⟩,some (position 0x700000004000040c60600000000006060000000005010000 .white)⟩, ⟨⟨(6,6),(7,6),none⟩,some (position 0x70000000000000004000040c60600000000006060000000005010000 .white)⟩, ⟨⟨(6,6),(6,7),none⟩,some (position 0x700000000000000000000004000040c60600000000006060000000005010000 .white)⟩, ⟨⟨(6,6),(7,7),none⟩,some (position 0x7000000000000000000000004000040c60600000000006060000000005010000 .white)⟩, ⟨⟨(0,4),(0,3),none⟩,some (position 0x700000000000000400004006060000c000006060000000005010000 .white)⟩]) (by decide) (.cons h2092 (.cons h2108 (.cons h2109 (.cons h2105 (.cons h2110 (.cons h2117 .nil))))))

theorem step2119 (h2118 : Safe .white (position 0x7000000000000004000040c60600000000006060000000005010000 .black)) : Safe .white (position 0x700000000000000c000040c60600000000006060004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x7000000000000004000040c60600000000006060000000005010000 .black)⟩]) (by decide) (.cons h2118 .nil)

theorem step2120  : Safe .white (position 0x74006060000c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2121  : Safe .white (position 0x7004006060000c000006060000000005014000 .white) :=
  node_sound (es := [⟨⟨(3,0),(0,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessEarlierStrategy
