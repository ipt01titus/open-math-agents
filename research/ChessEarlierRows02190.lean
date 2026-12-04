import ChessBareBoard

namespace ChessEarlierStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessBareStrategy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step2190  : Safe .white (position 0x450000c0060674000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2191  : Safe .white (position 0x70450000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2192  : Safe .white (position 0x700450000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2193  : Safe .white (position 0x7000450000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2194  : Safe .white (position 0x4500070006060c000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2195  : Safe .white (position 0x45000700060604c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2196 (h2190 : Safe .white (position 0x450000c0060674000000006060000000000010000 .white)) (h2191 : Safe .white (position 0x70450000c0060604000000006060000000000010000 .white)) (h2192 : Safe .white (position 0x700450000c0060604000000006060000000000010000 .white)) (h2193 : Safe .white (position 0x7000450000c0060604000000006060000000000010000 .white)) (h2194 : Safe .white (position 0x4500070006060c000000006060000000000010000 .white)) (h2195 : Safe .white (position 0x45000700060604c00000006060000000000010000 .white)) : Safe .white (position 0x450007c0060604000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0x450000c0060674000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x70450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x7000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x4500070006060c000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x45000700060604c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2190 (.cons h2191 (.cons h2192 (.cons h2193 (.cons h2194 (.cons h2195 .nil))))))

theorem step2197 (h2196 : Safe .white (position 0x450007c0060604000000006060000000000010000 .black)) : Safe .white (position 0x40000450007c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x450007c0060604000000006060000000000010000 .black)⟩]) (by decide) (.cons h2196 .nil)

theorem step2198  : Safe .white (position 0x450000c0760604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2199  : Safe .white (position 0x750000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2200  : Safe .white (position 0x70000000450000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2201  : Safe .white (position 0x7000000000450000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2202  : Safe .white (position 0x74500000006060c000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2203 (h2198 : Safe .white (position 0x450000c0760604000000006060000000000010000 .white)) (h2199 : Safe .white (position 0x750000c0060604000000006060000000000010000 .white)) (h2191 : Safe .white (position 0x70450000c0060604000000006060000000000010000 .white)) (h2200 : Safe .white (position 0x70000000450000c0060604000000006060000000000010000 .white)) (h2201 : Safe .white (position 0x7000000000450000c0060604000000006060000000000010000 .white)) (h2202 : Safe .white (position 0x74500000006060c000000006060000000000010000 .white)) : Safe .white (position 0x7450000c0060604000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,some (position 0x450000c0760604000000006060000000000010000 .white)⟩, ⟨⟨(1,5),(0,5),none⟩,some (position 0x750000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x70450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x70000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x7000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x74500000006060c000000006060000000000010000 .white)⟩]) (by decide) (.cons h2198 (.cons h2199 (.cons h2191 (.cons h2200 (.cons h2201 (.cons h2202 .nil))))))

theorem step2204 (h2203 : Safe .white (position 0x7450000c0060604000000006060000000000010000 .black)) : Safe .white (position 0x40007450000c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x7450000c0060604000000006060000000000010000 .black)⟩]) (by decide) (.cons h2203 .nil)

theorem step2205  : Safe .white (position 0x450007c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2206  : Safe .white (position 0x70000000000450000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2207  : Safe .white (position 0x700000000000450000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2208  : Safe .white (position 0x7004500000006060c000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2209  : Safe .white (position 0x70045000000060604c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2210 (h2205 : Safe .white (position 0x450007c0060604000000006060000000000010000 .white)) (h2191 : Safe .white (position 0x70450000c0060604000000006060000000000010000 .white)) (h2193 : Safe .white (position 0x7000450000c0060604000000006060000000000010000 .white)) (h2201 : Safe .white (position 0x7000000000450000c0060604000000006060000000000010000 .white)) (h2206 : Safe .white (position 0x70000000000450000c0060604000000006060000000000010000 .white)) (h2207 : Safe .white (position 0x700000000000450000c0060604000000006060000000000010000 .white)) (h2208 : Safe .white (position 0x7004500000006060c000000006060000000000010000 .white)) (h2209 : Safe .white (position 0x70045000000060604c00000006060000000000010000 .white)) : Safe .white (position 0x700450000c0060604000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0x450007c0060604000000006060000000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x70450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x7000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x7004500000006060c000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70045000000060604c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2205 (.cons h2191 (.cons h2193 (.cons h2201 (.cons h2206 (.cons h2207 (.cons h2208 (.cons h2209 .nil))))))))

theorem step2211 (h2210 : Safe .white (position 0x700450000c0060604000000006060000000000010000 .black)) : Safe .white (position 0x40700450000c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x700450000c0060604000000006060000000000010000 .black)⟩]) (by decide) (.cons h2210 .nil)

theorem step2212  : Safe .white (position 0x7450000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2213  : Safe .white (position 0x70000000000000000450000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2214  : Safe .white (position 0x7000000000000000000450000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2215  : Safe .white (position 0x70000000004500000006060c000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2216  : Safe .white (position 0x700000000045000000060604c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2217 (h2212 : Safe .white (position 0x7450000c0060604000000006060000000000010000 .white)) (h2191 : Safe .white (position 0x70450000c0060604000000006060000000000010000 .white)) (h2192 : Safe .white (position 0x700450000c0060604000000006060000000000010000 .white)) (h2206 : Safe .white (position 0x70000000000450000c0060604000000006060000000000010000 .white)) (h2213 : Safe .white (position 0x70000000000000000450000c0060604000000006060000000000010000 .white)) (h2214 : Safe .white (position 0x7000000000000000000450000c0060604000000006060000000000010000 .white)) (h2215 : Safe .white (position 0x70000000004500000006060c000000006060000000000010000 .white)) (h2216 : Safe .white (position 0x700000000045000000060604c00000006060000000000010000 .white)) : Safe .white (position 0x7000000000450000c0060604000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(1,5),none⟩,some (position 0x7450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,6),(2,5),none⟩,some (position 0x70450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,6),(3,5),none⟩,some (position 0x700450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x70000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x70000000000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x7000000000000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x70000000004500000006060c000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700000000045000000060604c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2212 (.cons h2191 (.cons h2192 (.cons h2206 (.cons h2213 (.cons h2214 (.cons h2215 (.cons h2216 .nil))))))))

theorem step2218 (h2217 : Safe .white (position 0x7000000000450000c0060604000000006060000000000010000 .black)) : Safe .white (position 0x7000040000450000c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x7000000000450000c0060604000000006060000000000010000 .black)⟩]) (by decide) (.cons h2217 .nil)

theorem step2219  : Safe .white (position 0x70000000000000000000450000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2220  : Safe .white (position 0x700000000004500000006060c000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2221  : Safe .white (position 0x7000000000045000000060604c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2222 (h2191 : Safe .white (position 0x70450000c0060604000000006060000000000010000 .white)) (h2192 : Safe .white (position 0x700450000c0060604000000006060000000000010000 .white)) (h2193 : Safe .white (position 0x7000450000c0060604000000006060000000000010000 .white)) (h2201 : Safe .white (position 0x7000000000450000c0060604000000006060000000000010000 .white)) (h2207 : Safe .white (position 0x700000000000450000c0060604000000006060000000000010000 .white)) (h2214 : Safe .white (position 0x7000000000000000000450000c0060604000000006060000000000010000 .white)) (h2219 : Safe .white (position 0x70000000000000000000450000c0060604000000006060000000000010000 .white)) (h2220 : Safe .white (position 0x700000000004500000006060c000000006060000000000010000 .white)) (h2221 : Safe .white (position 0x7000000000045000000060604c00000006060000000000010000 .white)) : Safe .white (position 0x70000000000450000c0060604000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,5),none⟩,some (position 0x70450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(3,6),(3,5),none⟩,some (position 0x700450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x7000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x7000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(3,6),(4,6),none⟩,some (position 0x700000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x7000000000000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(3,6),(4,7),none⟩,some (position 0x70000000000000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x700000000004500000006060c000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7000000000045000000060604c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2191 (.cons h2192 (.cons h2193 (.cons h2201 (.cons h2207 (.cons h2214 (.cons h2219 (.cons h2220 (.cons h2221 .nil)))))))))

theorem step2223 (h2222 : Safe .white (position 0x70000000000450000c0060604000000006060000000000010000 .black)) : Safe .white (position 0x70000040000450000c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x70000000000450000c0060604000000006060000000000010000 .black)⟩]) (by decide) (.cons h2222 .nil)

theorem step2224  : Safe .white (position 0x4007045000000060600c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2225 (h2197 : Safe .white (position 0x40000450007c0060600000000006060000000000010000 .white)) (h2204 : Safe .white (position 0x40007450000c0060600000000006060000000000010000 .white)) (h2211 : Safe .white (position 0x40700450000c0060600000000006060000000000010000 .white)) (h2218 : Safe .white (position 0x7000040000450000c0060600000000006060000000000010000 .white)) (h2223 : Safe .white (position 0x70000040000450000c0060600000000006060000000000010000 .white)) (h2224 : Safe .white (position 0x4007045000000060600c00000006060000000000010000 .white)) : Safe .white (position 0x40070450000c0060600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(3,4),none⟩,some (position 0x40000450007c0060600000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x40007450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x40700450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x7000040000450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x70000040000450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4007045000000060600c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2197 (.cons h2204 (.cons h2211 (.cons h2218 (.cons h2223 (.cons h2224 .nil))))))

theorem step2226 (h2225 : Safe .white (position 0x40070450000c0060600000000006060000000000010000 .black)) : Safe .white (position 0x400704c0000c0060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,some (position 0x40070450000c0060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h2225 .nil)

theorem step2227  : Safe .white (position 0x704500000006060c000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2228  : Safe .white (position 0x7045000000060604c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2229 (h2205 : Safe .white (position 0x450007c0060604000000006060000000000010000 .white)) (h2212 : Safe .white (position 0x7450000c0060604000000006060000000000010000 .white)) (h2192 : Safe .white (position 0x700450000c0060604000000006060000000000010000 .white)) (h2201 : Safe .white (position 0x7000000000450000c0060604000000006060000000000010000 .white)) (h2206 : Safe .white (position 0x70000000000450000c0060604000000006060000000000010000 .white)) (h2227 : Safe .white (position 0x704500000006060c000000006060000000000010000 .white)) (h2228 : Safe .white (position 0x7045000000060604c00000006060000000000010000 .white)) : Safe .white (position 0x70450000c0060604000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(3,4),none⟩,some (position 0x450007c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x7450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x700450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x7000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x70000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x704500000006060c000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7045000000060604c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2205 (.cons h2212 (.cons h2192 (.cons h2201 (.cons h2206 (.cons h2227 (.cons h2228 .nil)))))))

theorem step2230 (h2229 : Safe .white (position 0x70450000c0060604000000006060000000000010000 .black)) : Safe .white (position 0x40070450000c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x70450000c0060604000000006060000000000010000 .black)⟩]) (by decide) (.cons h2229 .nil)

theorem step2231  : Safe .white (position 0x450700c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2232  : Safe .white (position 0x7000000000000450000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2233  : Safe .white (position 0x70004500000006060c000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2234  : Safe .white (position 0x700045000000060604c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2235 (h2205 : Safe .white (position 0x450007c0060604000000006060000000000010000 .white)) (h2231 : Safe .white (position 0x450700c0060604000000006060000000000010000 .white)) (h2192 : Safe .white (position 0x700450000c0060604000000006060000000000010000 .white)) (h2206 : Safe .white (position 0x70000000000450000c0060604000000006060000000000010000 .white)) (h2207 : Safe .white (position 0x700000000000450000c0060604000000006060000000000010000 .white)) (h2232 : Safe .white (position 0x7000000000000450000c0060604000000006060000000000010000 .white)) (h2233 : Safe .white (position 0x70004500000006060c000000006060000000000010000 .white)) (h2234 : Safe .white (position 0x700045000000060604c00000006060000000000010000 .white)) : Safe .white (position 0x7000450000c0060604000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0x450007c0060604000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x450700c0060604000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x700450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x70000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x700000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x7000000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x70004500000006060c000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700045000000060604c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2205 (.cons h2231 (.cons h2192 (.cons h2206 (.cons h2207 (.cons h2232 (.cons h2233 (.cons h2234 .nil))))))))

theorem step2236 (h2235 : Safe .white (position 0x7000450000c0060604000000006060000000000010000 .black)) : Safe .white (position 0x47000450000c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x7000450000c0060604000000006060000000000010000 .black)⟩]) (by decide) (.cons h2235 .nil)

theorem step2237  : Safe .white (position 0x4070045000000060600c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2238 (h2197 : Safe .white (position 0x40000450007c0060600000000006060000000000010000 .white)) (h2230 : Safe .white (position 0x40070450000c0060600000000006060000000000010000 .white)) (h2236 : Safe .white (position 0x47000450000c0060600000000006060000000000010000 .white)) (h2218 : Safe .white (position 0x7000040000450000c0060600000000006060000000000010000 .white)) (h2223 : Safe .white (position 0x70000040000450000c0060600000000006060000000000010000 .white)) (h2237 : Safe .white (position 0x4070045000000060600c00000006060000000000010000 .white)) : Safe .white (position 0x40700450000c0060600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0x40000450007c0060600000000006060000000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x40070450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x47000450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000040000450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000040000450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4070045000000060600c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2197 (.cons h2230 (.cons h2236 (.cons h2218 (.cons h2223 (.cons h2237 .nil))))))

theorem step2239 (h2238 : Safe .white (position 0x40700450000c0060600000000006060000000000010000 .black)) : Safe .white (position 0x407004c0000c0060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,some (position 0x40700450000c0060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h2238 .nil)

theorem step2240  : Safe .white (position 0x450000c0067604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2241  : Safe .white (position 0x700000450000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2242  : Safe .white (position 0x4507000006060c000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2243  : Safe .white (position 0x45070000060604c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2244 (h2190 : Safe .white (position 0x450000c0060674000000006060000000000010000 .white)) (h2240 : Safe .white (position 0x450000c0067604000000006060000000000010000 .white)) (h2193 : Safe .white (position 0x7000450000c0060604000000006060000000000010000 .white)) (h2241 : Safe .white (position 0x700000450000c0060604000000006060000000000010000 .white)) (h2242 : Safe .white (position 0x4507000006060c000000006060000000000010000 .white)) (h2243 : Safe .white (position 0x45070000060604c00000006060000000000010000 .white)) : Safe .white (position 0x450700c0060604000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x450000c0060674000000006060000000000010000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x450000c0067604000000006060000000000010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x700000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x4507000006060c000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x45070000060604c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2190 (.cons h2240 (.cons h2193 (.cons h2241 (.cons h2242 (.cons h2243 .nil))))))

theorem step2245 (h2244 : Safe .white (position 0x450700c0060604000000006060000000000010000 .black)) : Safe .white (position 0x40000450700c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x450700c0060604000000006060000000000010000 .black)⟩]) (by decide) (.cons h2244 .nil)

theorem step2246  : Safe .white (position 0x700000000000000000000450000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2247  : Safe .white (position 0x7000000000000000000000450000c0060604000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2248  : Safe .white (position 0x70000000000004500000006060c000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2249  : Safe .white (position 0x700000000000045000000060604c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2250 (h2193 : Safe .white (position 0x7000450000c0060604000000006060000000000010000 .white)) (h2241 : Safe .white (position 0x700000450000c0060604000000006060000000000010000 .white)) (h2207 : Safe .white (position 0x700000000000450000c0060604000000006060000000000010000 .white)) (h2219 : Safe .white (position 0x70000000000000000000450000c0060604000000006060000000000010000 .white)) (h2246 : Safe .white (position 0x700000000000000000000450000c0060604000000006060000000000010000 .white)) (h2247 : Safe .white (position 0x7000000000000000000000450000c0060604000000006060000000000010000 .white)) (h2248 : Safe .white (position 0x70000000000004500000006060c000000006060000000000010000 .white)) (h2249 : Safe .white (position 0x700000000000045000000060604c00000006060000000000010000 .white)) : Safe .white (position 0x7000000000000450000c0060604000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,6),(4,5),none⟩,some (position 0x7000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(5,6),(6,5),none⟩,some (position 0x700000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(5,6),(4,6),none⟩,some (position 0x700000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(5,6),(4,7),none⟩,some (position 0x70000000000000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(5,6),(5,7),none⟩,some (position 0x700000000000000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(5,6),(6,7),none⟩,some (position 0x7000000000000000000000450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x70000000000004500000006060c000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x700000000000045000000060604c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2193 (.cons h2241 (.cons h2207 (.cons h2219 (.cons h2246 (.cons h2247 (.cons h2248 (.cons h2249 .nil))))))))

theorem step2251 (h2250 : Safe .white (position 0x7000000000000450000c0060604000000006060000000000010000 .black)) : Safe .white (position 0x7000000040000450000c0060600000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x7000000000000450000c0060604000000006060000000000010000 .black)⟩]) (by decide) (.cons h2250 .nil)

theorem step2252  : Safe .white (position 0x4700045000000060600c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2253 (h2197 : Safe .white (position 0x40000450007c0060600000000006060000000000010000 .white)) (h2245 : Safe .white (position 0x40000450700c0060600000000006060000000000010000 .white)) (h2211 : Safe .white (position 0x40700450000c0060600000000006060000000000010000 .white)) (h2223 : Safe .white (position 0x70000040000450000c0060600000000006060000000000010000 .white)) (h2251 : Safe .white (position 0x7000000040000450000c0060600000000006060000000000010000 .white)) (h2252 : Safe .white (position 0x4700045000000060600c00000006060000000000010000 .white)) : Safe .white (position 0x47000450000c0060600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0x40000450007c0060600000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x40000450700c0060600000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x40700450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x70000040000450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x7000000040000450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4700045000000060600c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2197 (.cons h2245 (.cons h2211 (.cons h2223 (.cons h2251 (.cons h2252 .nil))))))

theorem step2254 (h2253 : Safe .white (position 0x47000450000c0060600000000006060000000000010000 .black)) : Safe .white (position 0x470004c0000c0060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,some (position 0x47000450000c0060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h2253 .nil)

theorem step2255  : Safe .white (position 0x400000c000000060600700050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2256  : Safe .white (position 0x400000c000070060600400050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2257  : Safe .white (position 0x400700c000000060600400050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2258  : Safe .white (position 0x407000c000000060600400050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2259 (h2255 : Safe .white (position 0x400000c000000060600700050006060000000000010000 .white)) (h2256 : Safe .white (position 0x400000c000070060600400050006060000000000010000 .white)) (h2257 : Safe .white (position 0x400700c000000060600400050006060000000000010000 .white)) (h2258 : Safe .white (position 0x407000c000000060600400050006060000000000010000 .white)) : Safe .white (position 0x400000c000700060600400050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x400000c000000060600700050006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,4),none⟩,some (position 0x400000c000070060600400050006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x400700c000000060600400050006060000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x407000c000000060600400050006060000000000010000 .white)⟩]) (by decide) (.cons h2255 (.cons h2256 (.cons h2257 (.cons h2258 .nil))))

theorem step2260 (h2259 : Safe .white (position 0x400000c000700060600400050006060000000000010000 .black)) : Safe .white (position 0x400004c000700060600c00050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,some (position 0x400000c000700060600400050006060000000000010000 .black)⟩]) (by decide) (.cons h2259 .nil)

theorem step2261 (h2226 : Safe .white (position 0x400704c0000c0060600000050006060000000000010000 .white)) (h2239 : Safe .white (position 0x407004c0000c0060600000050006060000000000010000 .white)) (h2254 : Safe .white (position 0x470004c0000c0060600000050006060000000000010000 .white)) (h2260 : Safe .white (position 0x400004c000700060600c00050006060000000000010000 .white)) : Safe .white (position 0x400004c0007c0060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,5),none⟩,some (position 0x400704c0000c0060600000050006060000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x407004c0000c0060600000050006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x470004c0000c0060600000050006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x400004c000700060600c00050006060000000000010000 .white)⟩]) (by decide) (.cons h2226 (.cons h2239 (.cons h2254 (.cons h2260 .nil))))

theorem step2262 (h2261 : Safe .white (position 0x400004c0007c0060600000050006060000000000010000 .black)) : Safe .white (position 0x400004c0007c0060600000000006060005000000010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(6,2),none⟩,some (position 0x400004c0007c0060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h2261 .nil)

theorem step2263  : Safe .white (position 0x450000c0060604000007006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2264  : Safe .white (position 0x4500000006067c000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2265  : Safe .white (position 0x45000000060674c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2266 (h2263 : Safe .white (position 0x450000c0060604000007006060000000000010000 .white)) (h2205 : Safe .white (position 0x450007c0060604000000006060000000000010000 .white)) (h2231 : Safe .white (position 0x450700c0060604000000006060000000000010000 .white)) (h2264 : Safe .white (position 0x4500000006067c000000006060000000000010000 .white)) (h2265 : Safe .white (position 0x45000000060674c00000006060000000000010000 .white)) : Safe .white (position 0x450000c0060674000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(5,2),none⟩,some (position 0x450000c0060604000007006060000000000010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x450007c0060604000000006060000000000010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x450700c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x4500000006067c000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x45000000060674c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2263 (.cons h2205 (.cons h2231 (.cons h2264 (.cons h2265 .nil)))))

theorem step2267 (h2266 : Safe .white (position 0x450000c0060674000000006060000000000010000 .black)) : Safe .white (position 0x40000450000c0060670000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x450000c0060674000000006060000000000010000 .black)⟩]) (by decide) (.cons h2266 .nil)

theorem step2268  : Safe .white (position 0x4000045000700060600c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2269 (h2267 : Safe .white (position 0x40000450000c0060670000000006060000000000010000 .white)) (h2230 : Safe .white (position 0x40070450000c0060600000000006060000000000010000 .white)) (h2211 : Safe .white (position 0x40700450000c0060600000000006060000000000010000 .white)) (h2236 : Safe .white (position 0x47000450000c0060600000000006060000000000010000 .white)) (h2268 : Safe .white (position 0x4000045000700060600c00000006060000000000010000 .white)) : Safe .white (position 0x40000450007c0060600000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0x40000450000c0060670000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x40070450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x40700450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x47000450000c0060600000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000045000700060600c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2267 (.cons h2230 (.cons h2211 (.cons h2236 (.cons h2268 .nil)))))

theorem step2270 (h2269 : Safe .white (position 0x40000450007c0060600000000006060000000000010000 .black)) : Safe .white (position 0x400004c0007c0060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,some (position 0x40000450007c0060600000000006060000000000010000 .black)⟩]) (by decide) (.cons h2269 .nil)

theorem step2271  : Safe .white (position 0x450000c0060604007000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2272  : Safe .white (position 0x4500000076060c000000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2273  : Safe .white (position 0x45000000760604c00000006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,5),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2274 (h2271 : Safe .white (position 0x450000c0060604007000006060000000000010000 .white)) (h2199 : Safe .white (position 0x750000c0060604000000006060000000000010000 .white)) (h2212 : Safe .white (position 0x7450000c0060604000000006060000000000010000 .white)) (h2272 : Safe .white (position 0x4500000076060c000000006060000000000010000 .white)) (h2273 : Safe .white (position 0x45000000760604c00000006060000000000010000 .white)) : Safe .white (position 0x450000c0760604000000006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,4),(0,3),none⟩,some (position 0x450000c0060604007000006060000000000010000 .white)⟩, ⟨⟨(0,4),(0,5),none⟩,some (position 0x750000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(0,4),(1,5),none⟩,some (position 0x7450000c0060604000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x4500000076060c000000006060000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x45000000760604c00000006060000000000010000 .white)⟩]) (by decide) (.cons h2271 (.cons h2199 (.cons h2212 (.cons h2272 (.cons h2273 .nil)))))

theorem step2275 (h2274 : Safe .white (position 0x450000c0760604000000006060000000000010000 .black)) : Safe .white (position 0x4c0000c0760604000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,some (position 0x450000c0760604000000006060000000000010000 .black)⟩]) (by decide) (.cons h2274 .nil)

theorem step2276 (h677 : Safe .white (position 0x7c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x7c0000c0060604000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,some (position 0x7c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h677 .nil)

theorem step2277 (h2229 : Safe .white (position 0x70450000c0060604000000006060000000000010000 .black)) : Safe .white (position 0x704c0000c0060604000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,some (position 0x70450000c0060604000000006060000000000010000 .black)⟩]) (by decide) (.cons h2229 .nil)

theorem step2278 (h671 : Safe .white (position 0x7c000040060600000050006060000000000010000 .white)) (h690 : Safe .white (position 0x70000000000000004c000040060600000050006060000000000010000 .white)) (h680 : Safe .white (position 0x700000000000000004c000040060600000050006060000000000010000 .white)) : Safe .white (position 0x700000004c000040060600000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,6),(0,5),none⟩,some (position 0x7c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(0,6),(0,7),none⟩,some (position 0x70000000000000004c000040060600000050006060000000000010000 .white)⟩, ⟨⟨(0,6),(1,7),none⟩,some (position 0x700000000000000004c000040060600000050006060000000000010000 .white)⟩]) (by decide) (.cons h671 (.cons h690 (.cons h680 .nil)))

theorem step2279 (h2278 : Safe .white (position 0x700000004c000040060600000050006060000000000010000 .black)) : Safe .white (position 0x700000004c0000c0060604000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(3,3),(2,4),none⟩,some (position 0x700000004c000040060600000050006060000000000010000 .black)⟩]) (by decide) (.cons h2278 .nil)

theorem step2280 (h2217 : Safe .white (position 0x7000000000450000c0060604000000006060000000000010000 .black)) : Safe .white (position 0x70000000004c0000c0060604000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,some (position 0x7000000000450000c0060604000000006060000000000010000 .black)⟩]) (by decide) (.cons h2217 .nil)

theorem step2281  : Safe .white (position 0x4c000000760606000050000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2282  : Safe .white (position 0x7c000000060606000050000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2283  : Safe .white (position 0x704c000000060606000050000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2284  : Safe .white (position 0x700000004c000000060606000050000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2285  : Safe .white (position 0x70000000004c000000060606000050000060000000000010000 .white) :=
  node_sound (es := [⟨⟨(6,2),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step2286 (h2281 : Safe .white (position 0x4c000000760606000050000060000000000010000 .white)) (h2282 : Safe .white (position 0x7c000000060606000050000060000000000010000 .white)) (h2283 : Safe .white (position 0x704c000000060606000050000060000000000010000 .white)) (h2284 : Safe .white (position 0x700000004c000000060606000050000060000000000010000 .white)) (h2285 : Safe .white (position 0x70000000004c000000060606000050000060000000000010000 .white)) : Safe .white (position 0x74c000000060606000050000060000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,some (position 0x4c000000760606000050000060000000000010000 .white)⟩, ⟨⟨(1,5),(0,5),none⟩,some (position 0x7c000000060606000050000060000000000010000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x704c000000060606000050000060000000000010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x700000004c000000060606000050000060000000000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x70000000004c000000060606000050000060000000000010000 .white)⟩]) (by decide) (.cons h2281 (.cons h2282 (.cons h2283 (.cons h2284 (.cons h2285 .nil)))))

theorem step2287 (h2286 : Safe .white (position 0x74c000000060606000050000060000000000010000 .black)) : Safe .white (position 0x74c00000006060c000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(3,3),none⟩,some (position 0x74c000000060606000050000060000000000010000 .black)⟩]) (by decide) (.cons h2286 .nil)

theorem step2288 (h2275 : Safe .white (position 0x4c0000c0760604000050006060000000000010000 .white)) (h2276 : Safe .white (position 0x7c0000c0060604000050006060000000000010000 .white)) (h2277 : Safe .white (position 0x704c0000c0060604000050006060000000000010000 .white)) (h2279 : Safe .white (position 0x700000004c0000c0060604000050006060000000000010000 .white)) (h2280 : Safe .white (position 0x70000000004c0000c0060604000050006060000000000010000 .white)) (h2287 : Safe .white (position 0x74c00000006060c000050006060000000000010000 .white)) : Safe .white (position 0x74c0000c0060604000050006060000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(0,4),none⟩,some (position 0x4c0000c0760604000050006060000000000010000 .white)⟩, ⟨⟨(1,5),(0,5),none⟩,some (position 0x7c0000c0060604000050006060000000000010000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x704c0000c0060604000050006060000000000010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x700000004c0000c0060604000050006060000000000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x70000000004c0000c0060604000050006060000000000010000 .white)⟩, ⟨⟨(2,4),(3,3),none⟩,some (position 0x74c00000006060c000050006060000000000010000 .white)⟩]) (by decide) (.cons h2275 (.cons h2276 (.cons h2277 (.cons h2279 (.cons h2280 (.cons h2287 .nil))))))

theorem step2289 (h2288 : Safe .white (position 0x74c0000c0060604000050006060000000000010000 .black)) : Safe .white (position 0x400074c0000c0060600000050006060000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,5),(3,3),none⟩,some (position 0x74c0000c0060604000050006060000000000010000 .black)⟩]) (by decide) (.cons h2288 .nil)

end ChessEarlierStrategy
