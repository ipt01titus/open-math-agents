import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step6224 (h6223 : Safe .white (position 0x600001c60000006000006000000700005000000 .black)) : Safe .white (position 0x600010c60000006000006000000700005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x600001c60000006000006000000700005000000 .black)⟩]) (by decide) (.cons h6223 .nil)

theorem step6225 (h6221 : Safe .white (position 0x600001c60000006000006000000070005000000 .white)) (h6122 : Safe .white (position 0x600001c60000006000006000000700005000000 .white)) (h6222 : Safe .white (position 0x600001c60000006000007000000000005000000 .white)) (h6156 : Safe .white (position 0x600001c60000006000706000000000005000000 .white)) (h6144 : Safe .white (position 0x600001c60070006000006000000000005000000 .white)) : Safe .white (position 0x600001c60000006000076000000000005000000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x600001c60000006000006000000070005000000 .white)⟩, ⟨⟨(3,2),(3,1),none⟩,some (position 0x600001c60000006000006000000700005000000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x600001c60000006000007000000000005000000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x600001c60000006000706000000000005000000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x600001c60070006000006000000000005000000 .white)⟩]) (by decide) (.cons h6221 (.cons h6122 (.cons h6222 (.cons h6156 (.cons h6144 .nil)))))

theorem step6226 (h6225 : Safe .white (position 0x600001c60000006000076000000000005000000 .black)) : Safe .white (position 0x600010c60000006000076000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x600001c60000006000076000000000005000000 .black)⟩]) (by decide) (.cons h6225 .nil)

theorem step6227 (h6224 : Safe .white (position 0x600010c60000006000006000000700005000000 .white)) (h6158 : Safe .white (position 0x600010c60000006000006000070000005000000 .white)) (h6226 : Safe .white (position 0x600010c60000006000076000000000005000000 .white)) (h6169 : Safe .white (position 0x600010c60070006000006000000000005000000 .white)) (h6183 : Safe .white (position 0x600010c60700006000006000000000005000000 .white)) : Safe .white (position 0x600010c60000006000706000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,1),none⟩,some (position 0x600010c60000006000006000000700005000000 .white)⟩, ⟨⟨(4,2),(5,1),none⟩,some (position 0x600010c60000006000006000070000005000000 .white)⟩, ⟨⟨(4,2),(3,2),none⟩,some (position 0x600010c60000006000076000000000005000000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x600010c60070006000006000000000005000000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x600010c60700006000006000000000005000000 .white)⟩]) (by decide) (.cons h6224 (.cons h6158 (.cons h6226 (.cons h6169 (.cons h6183 .nil)))))

theorem step6228 (h6227 : Safe .white (position 0x600010c60000006000706000000000005000000 .black)) : Safe .white (position 0x6000c0c60000106000706000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x600010c60000006000706000000000005000000 .black)⟩]) (by decide) (.cons h6227 .nil)

theorem step6229 (h6158 : Safe .white (position 0x600010c60000006000006000070000005000000 .white)) (h6142 : Safe .white (position 0x600010c60000006000006000700000005000000 .white)) (h6160 : Safe .white (position 0x600010c60000006000006007000000005000000 .white)) (h6183 : Safe .white (position 0x600010c60700006000006000000000005000000 .white)) (h6172 : Safe .white (position 0x600010c67000006000006000000000005000000 .white)) (h6189 : Safe .white (position 0x600010c70000006000006000000000005000000 .white)) : Safe .white (position 0x600010c60000006070006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,2),(5,1),none⟩,some (position 0x600010c60000006000006000070000005000000 .white)⟩, ⟨⟨(6,2),(6,1),none⟩,some (position 0x600010c60000006000006000700000005000000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x600010c60000006000006007000000005000000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x600010c60700006000006000000000005000000 .white)⟩, ⟨⟨(6,2),(6,3),none⟩,some (position 0x600010c67000006000006000000000005000000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x600010c70000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6158 (.cons h6142 (.cons h6160 (.cons h6183 (.cons h6172 (.cons h6189 .nil))))))

theorem step6230 (h6229 : Safe .white (position 0x600010c60000006070006000000000005000000 .black)) : Safe .white (position 0x6000c0c60000106070006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x600010c60000006070006000000000005000000 .black)⟩]) (by decide) (.cons h6229 .nil)

theorem step6231 (h6226 : Safe .white (position 0x600010c60000006000076000000000005000000 .white)) (h6147 : Safe .white (position 0x600010c60000006000706000000000005000000 .white)) (h6183 : Safe .white (position 0x600010c60700006000006000000000005000000 .white)) (h6176 : Safe .white (position 0x607010c60000006000006000000000005000000 .white)) (h6179 : Safe .white (position 0x670010c60000006000006000000000005000000 .white)) : Safe .white (position 0x600010c60070006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x600010c60000006000076000000000005000000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x600010c60000006000706000000000005000000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x600010c60700006000006000000000005000000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x607010c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x670010c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6226 (.cons h6147 (.cons h6183 (.cons h6176 (.cons h6179 .nil)))))

theorem step6232 (h6231 : Safe .white (position 0x600010c60070006000006000000000005000000 .black)) : Safe .white (position 0x6000c0c60070106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x600010c60070006000006000000000005000000 .black)⟩]) (by decide) (.cons h6231 .nil)

theorem step6233  : Safe .white (position 0x7000000000000600001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6234  : Safe .white (position 0x70000000000000600001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6235  : Safe .white (position 0x700000000000000600001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6236 (h6165 : Safe .white (position 0x600701c60000006000006000000000005000000 .white)) (h6166 : Safe .white (position 0x607001c60000006000006000000000005000000 .white)) (h6167 : Safe .white (position 0x670001c60000006000006000000000005000000 .white)) (h6173 : Safe .white (position 0x70000600001c60000006000006000000000005000000 .white)) (h6233 : Safe .white (position 0x7000000000000600001c60000006000006000000000005000000 .white)) (h6234 : Safe .white (position 0x70000000000000600001c60000006000006000000000005000000 .white)) (h6235 : Safe .white (position 0x700000000000000600001c60000006000006000000000005000000 .white)) : Safe .white (position 0x700000600001c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0x600701c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(4,4),none⟩,some (position 0x607001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x670001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(3,5),none⟩,some (position 0x70000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x7000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x70000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x700000000000000600001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6165 (.cons h6166 (.cons h6167 (.cons h6173 (.cons h6233 (.cons h6234 (.cons h6235 .nil)))))))

theorem step6237 (h6236 : Safe .white (position 0x700000600001c60000006000006000000000005000000 .black)) : Safe .white (position 0x700000600010c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x700000600001c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6236 .nil)

theorem step6238 (h6169 : Safe .white (position 0x600010c60070006000006000000000005000000 .white)) (h6183 : Safe .white (position 0x600010c60700006000006000000000005000000 .white)) (h6179 : Safe .white (position 0x670010c60000006000006000000000005000000 .white)) (h6237 : Safe .white (position 0x700000600010c60000006000006000000000005000000 .white)) : Safe .white (position 0x607010c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,4),(4,3),none⟩,some (position 0x600010c60070006000006000000000005000000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x600010c60700006000006000000000005000000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x670010c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x700000600010c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6169 (.cons h6183 (.cons h6179 (.cons h6237 .nil))))

theorem step6239 (h6238 : Safe .white (position 0x607010c60000006000006000000000005000000 .black)) : Safe .white (position 0x6070c0c60000106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x607010c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6238 .nil)

theorem step6240  : Safe .white (position 0x7000000000000000600001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6241  : Safe .white (position 0x70000000000000000600001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6242 (h6167 : Safe .white (position 0x670001c60000006000006000000000005000000 .white)) (h6170 : Safe .white (position 0x7600001c60000006000006000000000005000000 .white)) (h6235 : Safe .white (position 0x700000000000000600001c60000006000006000000000005000000 .white)) (h6240 : Safe .white (position 0x7000000000000000600001c60000006000006000000000005000000 .white)) (h6241 : Safe .white (position 0x70000000000000000600001c60000006000006000000000005000000 .white)) : Safe .white (position 0x70000000600001c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x670001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x7600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x700000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x7000000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x70000000000000000600001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6167 (.cons h6170 (.cons h6235 (.cons h6240 (.cons h6241 .nil)))))

theorem step6243 (h6242 : Safe .white (position 0x70000000600001c60000006000006000000000005000000 .black)) : Safe .white (position 0x70000000600010c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x70000000600001c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6242 .nil)

theorem step6244 (h6169 : Safe .white (position 0x600010c60070006000006000000000005000000 .white)) (h6183 : Safe .white (position 0x600010c60700006000006000000000005000000 .white)) (h6172 : Safe .white (position 0x600010c67000006000006000000000005000000 .white)) (h6176 : Safe .white (position 0x607010c60000006000006000000000005000000 .white)) (h6237 : Safe .white (position 0x700000600010c60000006000006000000000005000000 .white)) (h6243 : Safe .white (position 0x70000000600010c60000006000006000000000005000000 .white)) : Safe .white (position 0x670010c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x600010c60070006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x600010c60700006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x600010c67000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x607010c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700000600010c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x70000000600010c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6169 (.cons h6183 (.cons h6172 (.cons h6176 (.cons h6237 (.cons h6243 .nil))))))

theorem step6245 (h6244 : Safe .white (position 0x670010c60000006000006000000000005000000 .black)) : Safe .white (position 0x6700c0c60000106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x670010c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6244 .nil)

theorem step6246 (h6228 : Safe .white (position 0x6000c0c60000106000706000000000005000000 .white)) (h6230 : Safe .white (position 0x6000c0c60000106070006000000000005000000 .white)) (h6232 : Safe .white (position 0x6000c0c60070106000006000000000005000000 .white)) (h6193 : Safe .white (position 0x6000c0c67000106000006000000000005000000 .white)) (h6239 : Safe .white (position 0x6070c0c60000106000006000000000005000000 .white)) (h6245 : Safe .white (position 0x6700c0c60000106000006000000000005000000 .white)) : Safe .white (position 0x6000c0c60700106000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x6000c0c60000106000706000000000005000000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x6000c0c60000106070006000000000005000000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x6000c0c60070106000006000000000005000000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0x6000c0c67000106000006000000000005000000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x6070c0c60000106000006000000000005000000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x6700c0c60000106000006000000000005000000 .white)⟩]) (by decide) (.cons h6228 (.cons h6230 (.cons h6232 (.cons h6193 (.cons h6239 (.cons h6245 .nil))))))

theorem step6247 (h6246 : Safe .white (position 0x6000c0c60700106000006000000000005000000 .black)) : Safe .white (position 0x6000c0c60700006000016000000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x6000c0c60700106000006000000000005000000 .black)⟩]) (by decide) (.cons h6246 .nil)

theorem step6248  : Safe .white (position 0x600001c00000006000006000000000005070000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6249  : Safe .white (position 0x600001c00000006000006000000000005700000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6250  : Safe .white (position 0x600001c00000006000006000000000007000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6251  : Safe .white (position 0x600001c00000006000706000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6252 (h6248 : Safe .white (position 0x600001c00000006000006000000000005070000 .white)) (h6249 : Safe .white (position 0x600001c00000006000006000000000005700000 .white)) (h6250 : Safe .white (position 0x600001c00000006000006000000000007000000 .white)) (h6195 : Safe .white (position 0x600001c00000006000006000700000005000000 .white)) (h6251 : Safe .white (position 0x600001c00000006000706000000000005000000 .white)) (h6184 : Safe .white (position 0x600001c00000006070006000000000005000000 .white)) : Safe .white (position 0x600001c00000006000006000070000005000000 .black) :=
  node_sound (es := [⟨⟨(5,1),(4,0),none⟩,some (position 0x600001c00000006000006000000000005070000 .white)⟩, ⟨⟨(5,1),(5,0),none⟩,some (position 0x600001c00000006000006000000000005700000 .white)⟩, ⟨⟨(5,1),(6,0),none⟩,some (position 0x600001c00000006000006000000000007000000 .white)⟩, ⟨⟨(5,1),(6,1),none⟩,some (position 0x600001c00000006000006000700000005000000 .white)⟩, ⟨⟨(5,1),(4,2),none⟩,some (position 0x600001c00000006000706000000000005000000 .white)⟩, ⟨⟨(5,1),(6,2),none⟩,some (position 0x600001c00000006070006000000000005000000 .white)⟩]) (by decide) (.cons h6248 (.cons h6249 (.cons h6250 (.cons h6195 (.cons h6251 (.cons h6184 .nil))))))

theorem step6253 (h6252 : Safe .white (position 0x600001c00000006000006000070000005000000 .black)) : Safe .white (position 0x600010c00000006000006000070000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x600001c00000006000006000070000005000000 .black)⟩]) (by decide) (.cons h6252 .nil)

theorem step6254  : Safe .white (position 0x600001c00000006000006000000000075000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6255 (h6249 : Safe .white (position 0x600001c00000006000006000000000005700000 .white)) (h6250 : Safe .white (position 0x600001c00000006000006000000000007000000 .white)) (h6254 : Safe .white (position 0x600001c00000006000006000000000075000000 .white)) (h6194 : Safe .white (position 0x600001c00000006000006000070000005000000 .white)) (h6196 : Safe .white (position 0x600001c00000006000006007000000005000000 .white)) (h6184 : Safe .white (position 0x600001c00000006070006000000000005000000 .white)) : Safe .white (position 0x600001c00000006000006000700000005000000 .black) :=
  node_sound (es := [⟨⟨(6,1),(5,0),none⟩,some (position 0x600001c00000006000006000000000005700000 .white)⟩, ⟨⟨(6,1),(6,0),none⟩,some (position 0x600001c00000006000006000000000007000000 .white)⟩, ⟨⟨(6,1),(7,0),none⟩,some (position 0x600001c00000006000006000000000075000000 .white)⟩, ⟨⟨(6,1),(5,1),none⟩,some (position 0x600001c00000006000006000070000005000000 .white)⟩, ⟨⟨(6,1),(7,1),none⟩,some (position 0x600001c00000006000006007000000005000000 .white)⟩, ⟨⟨(6,1),(6,2),none⟩,some (position 0x600001c00000006070006000000000005000000 .white)⟩]) (by decide) (.cons h6249 (.cons h6250 (.cons h6254 (.cons h6194 (.cons h6196 (.cons h6184 .nil))))))

theorem step6256 (h6255 : Safe .white (position 0x600001c00000006000006000700000005000000 .black)) : Safe .white (position 0x600010c00000006000006000700000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x600001c00000006000006000700000005000000 .black)⟩]) (by decide) (.cons h6255 .nil)

theorem step6257 (h6250 : Safe .white (position 0x600001c00000006000006000000000007000000 .white)) (h6254 : Safe .white (position 0x600001c00000006000006000000000075000000 .white)) (h6195 : Safe .white (position 0x600001c00000006000006000700000005000000 .white)) (h6184 : Safe .white (position 0x600001c00000006070006000000000005000000 .white)) : Safe .white (position 0x600001c00000006000006007000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,1),(6,0),none⟩,some (position 0x600001c00000006000006000000000007000000 .white)⟩, ⟨⟨(7,1),(7,0),none⟩,some (position 0x600001c00000006000006000000000075000000 .white)⟩, ⟨⟨(7,1),(6,1),none⟩,some (position 0x600001c00000006000006000700000005000000 .white)⟩, ⟨⟨(7,1),(6,2),none⟩,some (position 0x600001c00000006070006000000000005000000 .white)⟩]) (by decide) (.cons h6250 (.cons h6254 (.cons h6195 (.cons h6184 .nil))))

theorem step6258 (h6257 : Safe .white (position 0x600001c00000006000006007000000005000000 .black)) : Safe .white (position 0x600010c00000006000006007000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x600001c00000006000006007000000005000000 .black)⟩]) (by decide) (.cons h6257 .nil)

theorem step6259  : Safe .white (position 0x600001c00070006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6260  : Safe .white (position 0x607001c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6261 (h6251 : Safe .white (position 0x600001c00000006000706000000000005000000 .white)) (h6184 : Safe .white (position 0x600001c00000006070006000000000005000000 .white)) (h6259 : Safe .white (position 0x600001c00070006000006000000000005000000 .white)) (h6185 : Safe .white (position 0x600001c07000006000006000000000005000000 .white)) (h6260 : Safe .white (position 0x607001c00000006000006000000000005000000 .white)) (h6200 : Safe .white (position 0x670001c00000006000006000000000005000000 .white)) (h6186 : Safe .white (position 0x700001c00000006000006000000000005000000 .white)) : Safe .white (position 0x600001c00700006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x600001c00000006000706000000000005000000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x600001c00000006070006000000000005000000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x600001c00070006000006000000000005000000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0x600001c07000006000006000000000005000000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x607001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x670001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,3),(6,4),none⟩,some (position 0x700001c00000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6251 (.cons h6184 (.cons h6259 (.cons h6185 (.cons h6260 (.cons h6200 (.cons h6186 .nil)))))))

theorem step6262 (h6261 : Safe .white (position 0x600001c00700006000006000000000005000000 .black)) : Safe .white (position 0x600010c00700006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x600001c00700006000006000000000005000000 .black)⟩]) (by decide) (.cons h6261 .nil)

theorem step6263 (h6253 : Safe .white (position 0x600010c00000006000006000070000005000000 .white)) (h6256 : Safe .white (position 0x600010c00000006000006000700000005000000 .white)) (h6258 : Safe .white (position 0x600010c00000006000006007000000005000000 .white)) (h6262 : Safe .white (position 0x600010c00700006000006000000000005000000 .white)) (h6202 : Safe .white (position 0x600010c07000006000006000000000005000000 .white)) (h6189 : Safe .white (position 0x600010c70000006000006000000000005000000 .white)) : Safe .white (position 0x600010c00000006070006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,2),(5,1),none⟩,some (position 0x600010c00000006000006000070000005000000 .white)⟩, ⟨⟨(6,2),(6,1),none⟩,some (position 0x600010c00000006000006000700000005000000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x600010c00000006000006007000000005000000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x600010c00700006000006000000000005000000 .white)⟩, ⟨⟨(6,2),(6,3),none⟩,some (position 0x600010c07000006000006000000000005000000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x600010c70000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6253 (.cons h6256 (.cons h6258 (.cons h6262 (.cons h6202 (.cons h6189 .nil))))))

theorem step6264 (h6263 : Safe .white (position 0x600010c00000006070006000000000005000000 .black)) : Safe .white (position 0x6000c0c00000106070006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x600010c00000006070006000000000005000000 .black)⟩]) (by decide) (.cons h6263 .nil)

theorem step6265  : Safe .white (position 0x700000600001c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6266 (h6259 : Safe .white (position 0x600001c00070006000006000000000005000000 .white)) (h6197 : Safe .white (position 0x600001c00700006000006000000000005000000 .white)) (h6185 : Safe .white (position 0x600001c07000006000006000000000005000000 .white)) (h6260 : Safe .white (position 0x607001c00000006000006000000000005000000 .white)) (h6186 : Safe .white (position 0x700001c00000006000006000000000005000000 .white)) (h6265 : Safe .white (position 0x700000600001c00000006000006000000000005000000 .white)) (h6213 : Safe .white (position 0x70000000600001c00000006000006000000000005000000 .white)) : Safe .white (position 0x670001c00000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x600001c00070006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x600001c00700006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x600001c07000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x607001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,4),none⟩,some (position 0x700001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700000600001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x70000000600001c00000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6259 (.cons h6197 (.cons h6185 (.cons h6260 (.cons h6186 (.cons h6265 (.cons h6213 .nil)))))))

theorem step6267 (h6266 : Safe .white (position 0x670001c00000006000006000000000005000000 .black)) : Safe .white (position 0x670010c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x670001c00000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6266 .nil)

theorem step6268 (h6199 : Safe .white (position 0x600010c00000006070006000000000005000000 .white)) (h6262 : Safe .white (position 0x600010c00700006000006000000000005000000 .white)) (h6189 : Safe .white (position 0x600010c70000006000006000000000005000000 .white)) (h6267 : Safe .white (position 0x670010c00000006000006000000000005000000 .white)) (h6212 : Safe .white (position 0x700010c00000006000006000000000005000000 .white)) (h6215 : Safe .white (position 0x7600010c00000006000006000000000005000000 .white)) : Safe .white (position 0x600010c07000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x600010c00000006070006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x600010c00700006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x600010c70000006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x670010c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(6,4),none⟩,some (position 0x700010c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x7600010c00000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6199 (.cons h6262 (.cons h6189 (.cons h6267 (.cons h6212 (.cons h6215 .nil))))))

theorem step6269 (h6268 : Safe .white (position 0x600010c07000006000006000000000005000000 .black)) : Safe .white (position 0x6000c0c07000106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x600010c07000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6268 .nil)

theorem step6270  : Safe .white (position 0x1c00000006000706000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6271  : Safe .white (position 0x1c00000006070006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6272  : Safe .white (position 0x1c00070006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6273  : Safe .white (position 0x7001c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6274 (h6270 : Safe .white (position 0x1c00000006000706000000000005000000 .white)) (h6271 : Safe .white (position 0x1c00000006070006000000000005000000 .white)) (h6272 : Safe .white (position 0x1c00070006000006000000000005000000 .white)) (h6204 : Safe .white (position 0x1c07000006000006000000000005000000 .white)) (h6273 : Safe .white (position 0x7001c00000006000006000000000005000000 .white)) (h6206 : Safe .white (position 0x70001c00000006000006000000000005000000 .white)) (h6186 : Safe .white (position 0x700001c00000006000006000000000005000000 .white)) : Safe .white (position 0x1c00700006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x1c00000006000706000000000005000000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x1c00000006070006000000000005000000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x1c00070006000006000000000005000000 .white)⟩, ⟨⟨(5,3),(6,3),none⟩,some (position 0x1c07000006000006000000000005000000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x7001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x70001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,3),(6,4),none⟩,some (position 0x700001c00000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6270 (.cons h6271 (.cons h6272 (.cons h6204 (.cons h6273 (.cons h6206 (.cons h6186 .nil)))))))

theorem step6275 (h6274 : Safe .white (position 0x1c00700006000006000000000005000000 .black)) : Safe .white (position 0x10c00700006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c00700006000006000000000005000000 .black)⟩]) (by decide) (.cons h6274 .nil)

theorem step6276 (h6271 : Safe .white (position 0x1c00000006070006000000000005000000 .white)) (h6203 : Safe .white (position 0x1c00700006000006000000000005000000 .white)) (h6205 : Safe .white (position 0x1c70000006000006000000000005000000 .white)) (h6206 : Safe .white (position 0x70001c00000006000006000000000005000000 .white)) (h6186 : Safe .white (position 0x700001c00000006000006000000000005000000 .white)) (h6207 : Safe .white (position 0x7000001c00000006000006000000000005000000 .white)) : Safe .white (position 0x1c07000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x1c00000006070006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x1c00700006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x1c70000006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x70001c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(6,4),none⟩,some (position 0x700001c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x7000001c00000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6271 (.cons h6203 (.cons h6205 (.cons h6206 (.cons h6186 (.cons h6207 .nil))))))

theorem step6277 (h6276 : Safe .white (position 0x1c07000006000006000000000005000000 .black)) : Safe .white (position 0x10c07000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c07000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6276 .nil)

theorem step6278 (h6271 : Safe .white (position 0x1c00000006070006000000000005000000 .white)) (h6204 : Safe .white (position 0x1c07000006000006000000000005000000 .white)) (h6186 : Safe .white (position 0x700001c00000006000006000000000005000000 .white)) (h6207 : Safe .white (position 0x7000001c00000006000006000000000005000000 .white)) : Safe .white (position 0x1c70000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x1c00000006070006000000000005000000 .white)⟩, ⟨⟨(7,3),(6,3),none⟩,some (position 0x1c07000006000006000000000005000000 .white)⟩, ⟨⟨(7,3),(6,4),none⟩,some (position 0x700001c00000006000006000000000005000000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x7000001c00000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6271 (.cons h6204 (.cons h6186 (.cons h6207 .nil))))

theorem step6279 (h6278 : Safe .white (position 0x1c70000006000006000000000005000000 .black)) : Safe .white (position 0x10c70000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x1c70000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6278 .nil)

theorem step6280  : Safe .white (position 0x700000000001c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6281 (h6272 : Safe .white (position 0x1c00070006000006000000000005000000 .white)) (h6203 : Safe .white (position 0x1c00700006000006000000000005000000 .white)) (h6204 : Safe .white (position 0x1c07000006000006000000000005000000 .white)) (h6273 : Safe .white (position 0x7001c00000006000006000000000005000000 .white)) (h6186 : Safe .white (position 0x700001c00000006000006000000000005000000 .white)) (h6280 : Safe .white (position 0x700000000001c00000006000006000000000005000000 .white)) (h6208 : Safe .white (position 0x7000000000001c00000006000006000000000005000000 .white)) (h6209 : Safe .white (position 0x70000000000001c00000006000006000000000005000000 .white)) : Safe .white (position 0x70001c00000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x1c00070006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x1c00700006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x1c07000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x7001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,4),none⟩,some (position 0x700001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700000000001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000000000001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x70000000000001c00000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6272 (.cons h6203 (.cons h6204 (.cons h6273 (.cons h6186 (.cons h6280 (.cons h6208 (.cons h6209 .nil))))))))

theorem step6282 (h6281 : Safe .white (position 0x70001c00000006000006000000000005000000 .black)) : Safe .white (position 0x70010c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x70001c00000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6281 .nil)

theorem step6283 (h6204 : Safe .white (position 0x1c07000006000006000000000005000000 .white)) (h6205 : Safe .white (position 0x1c70000006000006000000000005000000 .white)) (h6186 : Safe .white (position 0x700001c00000006000006000000000005000000 .white)) (h6209 : Safe .white (position 0x70000000000001c00000006000006000000000005000000 .white)) (h6210 : Safe .white (position 0x700000000000001c00000006000006000000000005000000 .white)) : Safe .white (position 0x7000001c00000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0x1c07000006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0x1c70000006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(6,4),none⟩,some (position 0x700001c00000006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x70000000000001c00000006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(7,5),none⟩,some (position 0x700000000000001c00000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6204 (.cons h6205 (.cons h6186 (.cons h6209 (.cons h6210 .nil)))))

theorem step6284 (h6283 : Safe .white (position 0x7000001c00000006000006000000000005000000 .black)) : Safe .white (position 0x7000010c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x7000001c00000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6283 .nil)

theorem step6285  : Safe .white (position 0x70000000000000000001c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6286  : Safe .white (position 0x700000000000000000001c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6287  : Safe .white (position 0x7000000000000000000001c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6288 (h6273 : Safe .white (position 0x7001c00000006000006000000000005000000 .white)) (h6206 : Safe .white (position 0x70001c00000006000006000000000005000000 .white)) (h6186 : Safe .white (position 0x700001c00000006000006000000000005000000 .white)) (h6280 : Safe .white (position 0x700000000001c00000006000006000000000005000000 .white)) (h6209 : Safe .white (position 0x70000000000001c00000006000006000000000005000000 .white)) (h6285 : Safe .white (position 0x70000000000000000001c00000006000006000000000005000000 .white)) (h6286 : Safe .white (position 0x700000000000000000001c00000006000006000000000005000000 .white)) (h6287 : Safe .white (position 0x7000000000000000000001c00000006000006000000000005000000 .white)) : Safe .white (position 0x7000000000001c00000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,5),(4,4),none⟩,some (position 0x7001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(5,4),none⟩,some (position 0x70001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(6,4),none⟩,some (position 0x700001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(4,5),none⟩,some (position 0x700000000001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(6,5),none⟩,some (position 0x70000000000001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(4,6),none⟩,some (position 0x70000000000000000001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(5,6),none⟩,some (position 0x700000000000000000001c00000006000006000000000005000000 .white)⟩, ⟨⟨(5,5),(6,6),none⟩,some (position 0x7000000000000000000001c00000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6273 (.cons h6206 (.cons h6186 (.cons h6280 (.cons h6209 (.cons h6285 (.cons h6286 (.cons h6287 .nil))))))))

theorem step6289 (h6288 : Safe .white (position 0x7000000000001c00000006000006000000000005000000 .black)) : Safe .white (position 0x7000000000010c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x7000000000001c00000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6288 .nil)

theorem step6290  : Safe .white (position 0x70000000000000000000001c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6291 (h6206 : Safe .white (position 0x70001c00000006000006000000000005000000 .white)) (h6186 : Safe .white (position 0x700001c00000006000006000000000005000000 .white)) (h6207 : Safe .white (position 0x7000001c00000006000006000000000005000000 .white)) (h6208 : Safe .white (position 0x7000000000001c00000006000006000000000005000000 .white)) (h6210 : Safe .white (position 0x700000000000001c00000006000006000000000005000000 .white)) (h6286 : Safe .white (position 0x700000000000000000001c00000006000006000000000005000000 .white)) (h6287 : Safe .white (position 0x7000000000000000000001c00000006000006000000000005000000 .white)) (h6290 : Safe .white (position 0x70000000000000000000001c00000006000006000000000005000000 .white)) : Safe .white (position 0x70000000000001c00000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x70001c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(6,4),none⟩,some (position 0x700001c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x7000001c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(5,5),none⟩,some (position 0x7000000000001c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,5),none⟩,some (position 0x700000000000001c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x700000000000000000001c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x7000000000000000000001c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x70000000000000000000001c00000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6206 (.cons h6186 (.cons h6207 (.cons h6208 (.cons h6210 (.cons h6286 (.cons h6287 (.cons h6290 .nil))))))))

theorem step6292 (h6291 : Safe .white (position 0x70000000000001c00000006000006000000000005000000 .black)) : Safe .white (position 0x70000000000010c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x70000000000001c00000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6291 .nil)

theorem step6293 (h6186 : Safe .white (position 0x700001c00000006000006000000000005000000 .white)) (h6207 : Safe .white (position 0x7000001c00000006000006000000000005000000 .white)) (h6209 : Safe .white (position 0x70000000000001c00000006000006000000000005000000 .white)) (h6287 : Safe .white (position 0x7000000000000000000001c00000006000006000000000005000000 .white)) (h6290 : Safe .white (position 0x70000000000000000000001c00000006000006000000000005000000 .white)) : Safe .white (position 0x700000000000001c00000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,5),(6,4),none⟩,some (position 0x700001c00000006000006000000000005000000 .white)⟩, ⟨⟨(7,5),(7,4),none⟩,some (position 0x7000001c00000006000006000000000005000000 .white)⟩, ⟨⟨(7,5),(6,5),none⟩,some (position 0x70000000000001c00000006000006000000000005000000 .white)⟩, ⟨⟨(7,5),(6,6),none⟩,some (position 0x7000000000000000000001c00000006000006000000000005000000 .white)⟩, ⟨⟨(7,5),(7,6),none⟩,some (position 0x70000000000000000000001c00000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6186 (.cons h6207 (.cons h6209 (.cons h6287 (.cons h6290 .nil)))))

theorem step6294 (h6293 : Safe .white (position 0x700000000000001c00000006000006000000000005000000 .black)) : Safe .white (position 0x700000000000010c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x700000000000001c00000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6293 .nil)

theorem step6295 (h6275 : Safe .white (position 0x10c00700006000006000000000005000000 .white)) (h6277 : Safe .white (position 0x10c07000006000006000000000005000000 .white)) (h6279 : Safe .white (position 0x10c70000006000006000000000005000000 .white)) (h6282 : Safe .white (position 0x70010c00000006000006000000000005000000 .white)) (h6284 : Safe .white (position 0x7000010c00000006000006000000000005000000 .white)) (h6289 : Safe .white (position 0x7000000000010c00000006000006000000000005000000 .white)) (h6292 : Safe .white (position 0x70000000000010c00000006000006000000000005000000 .white)) (h6294 : Safe .white (position 0x700000000000010c00000006000006000000000005000000 .white)) : Safe .white (position 0x700010c00000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,4),(5,3),none⟩,some (position 0x10c00700006000006000000000005000000 .white)⟩, ⟨⟨(6,4),(6,3),none⟩,some (position 0x10c07000006000006000000000005000000 .white)⟩, ⟨⟨(6,4),(7,3),none⟩,some (position 0x10c70000006000006000000000005000000 .white)⟩, ⟨⟨(6,4),(5,4),none⟩,some (position 0x70010c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,4),(7,4),none⟩,some (position 0x7000010c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,4),(5,5),none⟩,some (position 0x7000000000010c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,4),(6,5),none⟩,some (position 0x70000000000010c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,4),(7,5),none⟩,some (position 0x700000000000010c00000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6275 (.cons h6277 (.cons h6279 (.cons h6282 (.cons h6284 (.cons h6289 (.cons h6292 (.cons h6294 .nil))))))))

theorem step6296 (h6295 : Safe .white (position 0x700010c00000006000006000000000005000000 .black)) : Safe .white (position 0x7000c0c00000106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x700010c00000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6295 .nil)

theorem step6297  : Safe .white (position 0x700000000000000600001c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6298  : Safe .white (position 0x7000000000000000600001c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6299  : Safe .white (position 0x70000000000000000600001c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6300 (h6200 : Safe .white (position 0x670001c00000006000006000000000005000000 .white)) (h6186 : Safe .white (position 0x700001c00000006000006000000000005000000 .white)) (h6187 : Safe .white (position 0x7600001c00000006000006000000000005000000 .white)) (h6297 : Safe .white (position 0x700000000000000600001c00000006000006000000000005000000 .white)) (h6298 : Safe .white (position 0x7000000000000000600001c00000006000006000000000005000000 .white)) (h6299 : Safe .white (position 0x70000000000000000600001c00000006000006000000000005000000 .white)) : Safe .white (position 0x70000000600001c00000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x670001c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(6,4),none⟩,some (position 0x700001c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x7600001c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x700000000000000600001c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x7000000000000000600001c00000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x70000000000000000600001c00000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6200 (.cons h6186 (.cons h6187 (.cons h6297 (.cons h6298 (.cons h6299 .nil))))))

theorem step6301 (h6300 : Safe .white (position 0x70000000600001c00000006000006000000000005000000 .black)) : Safe .white (position 0x70000000600010c00000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x70000000600001c00000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6300 .nil)

theorem step6302 (h6202 : Safe .white (position 0x600010c07000006000006000000000005000000 .white)) (h6189 : Safe .white (position 0x600010c70000006000006000000000005000000 .white)) (h6212 : Safe .white (position 0x700010c00000006000006000000000005000000 .white)) (h6301 : Safe .white (position 0x70000000600010c00000006000006000000000005000000 .white)) : Safe .white (position 0x7600010c00000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0x600010c07000006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0x600010c70000006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(6,4),none⟩,some (position 0x700010c00000006000006000000000005000000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x70000000600010c00000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6202 (.cons h6189 (.cons h6212 (.cons h6301 .nil))))

theorem step6303 (h6302 : Safe .white (position 0x7600010c00000006000006000000000005000000 .black)) : Safe .white (position 0x76000c0c00000106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x7600010c00000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6302 .nil)

theorem step6304 (h6264 : Safe .white (position 0x6000c0c00000106070006000000000005000000 .white)) (h6269 : Safe .white (position 0x6000c0c07000106000006000000000005000000 .white)) (h6296 : Safe .white (position 0x7000c0c00000106000006000000000005000000 .white)) (h6303 : Safe .white (position 0x76000c0c00000106000006000000000005000000 .white)) : Safe .white (position 0x6000c0c70000106000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x6000c0c00000106070006000000000005000000 .white)⟩, ⟨⟨(7,3),(6,3),none⟩,some (position 0x6000c0c07000106000006000000000005000000 .white)⟩, ⟨⟨(7,3),(6,4),none⟩,some (position 0x7000c0c00000106000006000000000005000000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x76000c0c00000106000006000000000005000000 .white)⟩]) (by decide) (.cons h6264 (.cons h6269 (.cons h6296 (.cons h6303 .nil))))

theorem step6305 (h6304 : Safe .white (position 0x6000c0c70000106000006000000000005000000 .black)) : Safe .white (position 0x6000c0c70000006000016000000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x6000c0c70000106000006000000000005000000 .black)⟩]) (by decide) (.cons h6304 .nil)

theorem step6306  : Safe .white (position 0x700000000000600001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6307  : Safe .white (position 0x70000000000000000000600001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6308  : Safe .white (position 0x700000000000000000000600001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6309  : Safe .white (position 0x7000000000000000000000600001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6310 (h6173 : Safe .white (position 0x70000600001c60000006000006000000000005000000 .white)) (h6174 : Safe .white (position 0x700000600001c60000006000006000000000005000000 .white)) (h6306 : Safe .white (position 0x700000000000600001c60000006000006000000000005000000 .white)) (h6234 : Safe .white (position 0x70000000000000600001c60000006000006000000000005000000 .white)) (h6307 : Safe .white (position 0x70000000000000000000600001c60000006000006000000000005000000 .white)) (h6308 : Safe .white (position 0x700000000000000000000600001c60000006000006000000000005000000 .white)) (h6309 : Safe .white (position 0x7000000000000000000000600001c60000006000006000000000005000000 .white)) : Safe .white (position 0x7000000000000600001c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(3,6),(3,5),none⟩,some (position 0x70000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x700000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x700000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(3,6),(4,6),none⟩,some (position 0x70000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(3,6),(2,7),none⟩,some (position 0x70000000000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x700000000000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(3,6),(4,7),none⟩,some (position 0x7000000000000000000000600001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6173 (.cons h6174 (.cons h6306 (.cons h6234 (.cons h6307 (.cons h6308 (.cons h6309 .nil)))))))

theorem step6311 (h6310 : Safe .white (position 0x7000000000000600001c60000006000006000000000005000000 .black)) : Safe .white (position 0x7000000000000600010c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x7000000000000600001c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6310 .nil)

theorem step6312  : Safe .white (position 0x70000000000000000000000600001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6313 (h6173 : Safe .white (position 0x70000600001c60000006000006000000000005000000 .white)) (h6174 : Safe .white (position 0x700000600001c60000006000006000000000005000000 .white)) (h6233 : Safe .white (position 0x7000000000000600001c60000006000006000000000005000000 .white)) (h6235 : Safe .white (position 0x700000000000000600001c60000006000006000000000005000000 .white)) (h6308 : Safe .white (position 0x700000000000000000000600001c60000006000006000000000005000000 .white)) (h6309 : Safe .white (position 0x7000000000000000000000600001c60000006000006000000000005000000 .white)) (h6312 : Safe .white (position 0x70000000000000000000000600001c60000006000006000000000005000000 .white)) : Safe .white (position 0x70000000000000600001c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,6),(3,5),none⟩,some (position 0x70000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,6),(4,5),none⟩,some (position 0x700000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,6),(3,6),none⟩,some (position 0x7000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,6),(5,6),none⟩,some (position 0x700000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,6),(3,7),none⟩,some (position 0x700000000000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,6),(4,7),none⟩,some (position 0x7000000000000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,6),(5,7),none⟩,some (position 0x70000000000000000000000600001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6173 (.cons h6174 (.cons h6233 (.cons h6235 (.cons h6308 (.cons h6309 (.cons h6312 .nil)))))))

theorem step6314 (h6313 : Safe .white (position 0x70000000000000600001c60000006000006000000000005000000 .black)) : Safe .white (position 0x70000000000000600010c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x70000000000000600001c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6313 .nil)

theorem step6315  : Safe .white (position 0x700000000000000000000000600001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6316 (h6174 : Safe .white (position 0x700000600001c60000006000006000000000005000000 .white)) (h6177 : Safe .white (position 0x70000000600001c60000006000006000000000005000000 .white)) (h6234 : Safe .white (position 0x70000000000000600001c60000006000006000000000005000000 .white)) (h6240 : Safe .white (position 0x7000000000000000600001c60000006000006000000000005000000 .white)) (h6309 : Safe .white (position 0x7000000000000000000000600001c60000006000006000000000005000000 .white)) (h6312 : Safe .white (position 0x70000000000000000000000600001c60000006000006000000000005000000 .white)) (h6315 : Safe .white (position 0x700000000000000000000000600001c60000006000006000000000005000000 .white)) : Safe .white (position 0x700000000000000600001c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,6),(4,5),none⟩,some (position 0x700000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,6),(6,5),none⟩,some (position 0x70000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,6),(4,6),none⟩,some (position 0x70000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,6),(6,6),none⟩,some (position 0x7000000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,6),(4,7),none⟩,some (position 0x7000000000000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,6),(5,7),none⟩,some (position 0x70000000000000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(5,6),(6,7),none⟩,some (position 0x700000000000000000000000600001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6174 (.cons h6177 (.cons h6234 (.cons h6240 (.cons h6309 (.cons h6312 (.cons h6315 .nil)))))))

theorem step6317 (h6316 : Safe .white (position 0x700000000000000600001c60000006000006000000000005000000 .black)) : Safe .white (position 0x700000000000000600010c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x700000000000000600001c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6316 .nil)

theorem step6318 (h6176 : Safe .white (position 0x607010c60000006000006000000000005000000 .white)) (h6179 : Safe .white (position 0x670010c60000006000006000000000005000000 .white)) (h6311 : Safe .white (position 0x7000000000000600010c60000006000006000000000005000000 .white)) (h6314 : Safe .white (position 0x70000000000000600010c60000006000006000000000005000000 .white)) (h6317 : Safe .white (position 0x700000000000000600010c60000006000006000000000005000000 .white)) : Safe .white (position 0x700000600010c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(4,5),(4,4),none⟩,some (position 0x607010c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0x670010c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x7000000000000600010c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(4,6),none⟩,some (position 0x70000000000000600010c60000006000006000000000005000000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x700000000000000600010c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6176 (.cons h6179 (.cons h6311 (.cons h6314 (.cons h6317 .nil)))))

theorem step6319 (h6318 : Safe .white (position 0x700000600010c60000006000006000000000005000000 .black)) : Safe .white (position 0x7000006000c0c60000106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x700000600010c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6318 .nil)

theorem step6320  : Safe .white (position 0x7000000000000000000000000600001c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6321 (h6177 : Safe .white (position 0x70000000600001c60000006000006000000000005000000 .white)) (h6235 : Safe .white (position 0x700000000000000600001c60000006000006000000000005000000 .white)) (h6241 : Safe .white (position 0x70000000000000000600001c60000006000006000000000005000000 .white)) (h6312 : Safe .white (position 0x70000000000000000000000600001c60000006000006000000000005000000 .white)) (h6315 : Safe .white (position 0x700000000000000000000000600001c60000006000006000000000005000000 .white)) (h6320 : Safe .white (position 0x7000000000000000000000000600001c60000006000006000000000005000000 .white)) : Safe .white (position 0x7000000000000000600001c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,6),(6,5),none⟩,some (position 0x70000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,6),(5,6),none⟩,some (position 0x700000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,6),(7,6),none⟩,some (position 0x70000000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,6),(5,7),none⟩,some (position 0x70000000000000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,6),(6,7),none⟩,some (position 0x700000000000000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,6),(7,7),none⟩,some (position 0x7000000000000000000000000600001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6177 (.cons h6235 (.cons h6241 (.cons h6312 (.cons h6315 (.cons h6320 .nil))))))

theorem step6322 (h6321 : Safe .white (position 0x7000000000000000600001c60000006000006000000000005000000 .black)) : Safe .white (position 0x7000000000000000600010c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x7000000000000000600001c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6321 .nil)

theorem step6323 (h6177 : Safe .white (position 0x70000000600001c60000006000006000000000005000000 .white)) (h6240 : Safe .white (position 0x7000000000000000600001c60000006000006000000000005000000 .white)) (h6315 : Safe .white (position 0x700000000000000000000000600001c60000006000006000000000005000000 .white)) (h6320 : Safe .white (position 0x7000000000000000000000000600001c60000006000006000000000005000000 .white)) : Safe .white (position 0x70000000000000000600001c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,6),(6,5),none⟩,some (position 0x70000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(7,6),(6,6),none⟩,some (position 0x7000000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(7,6),(6,7),none⟩,some (position 0x700000000000000000000000600001c60000006000006000000000005000000 .white)⟩, ⟨⟨(7,6),(7,7),none⟩,some (position 0x7000000000000000000000000600001c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6177 (.cons h6240 (.cons h6315 (.cons h6320 .nil))))

theorem step6324 (h6323 : Safe .white (position 0x70000000000000000600001c60000006000006000000000005000000 .black)) : Safe .white (position 0x70000000000000000600010c60000006000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x70000000000000000600001c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6323 .nil)

theorem step6325 (h6179 : Safe .white (position 0x670010c60000006000006000000000005000000 .white)) (h6191 : Safe .white (position 0x7600010c60000006000006000000000005000000 .white)) (h6317 : Safe .white (position 0x700000000000000600010c60000006000006000000000005000000 .white)) (h6322 : Safe .white (position 0x7000000000000000600010c60000006000006000000000005000000 .white)) (h6324 : Safe .white (position 0x70000000000000000600010c60000006000006000000000005000000 .white)) : Safe .white (position 0x70000000600010c60000006000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,5),(5,4),none⟩,some (position 0x670010c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,4),none⟩,some (position 0x7600010c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(5,6),none⟩,some (position 0x700000000000000600010c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(6,6),none⟩,some (position 0x7000000000000000600010c60000006000006000000000005000000 .white)⟩, ⟨⟨(6,5),(7,6),none⟩,some (position 0x70000000000000000600010c60000006000006000000000005000000 .white)⟩]) (by decide) (.cons h6179 (.cons h6191 (.cons h6317 (.cons h6322 (.cons h6324 .nil)))))

theorem step6326 (h6325 : Safe .white (position 0x70000000600010c60000006000006000000000005000000 .black)) : Safe .white (position 0x700000006000c0c60000106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x70000000600010c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6325 .nil)

theorem step6327 (h6232 : Safe .white (position 0x6000c0c60070106000006000000000005000000 .white)) (h6181 : Safe .white (position 0x6000c0c60700106000006000000000005000000 .white)) (h6193 : Safe .white (position 0x6000c0c67000106000006000000000005000000 .white)) (h6239 : Safe .white (position 0x6070c0c60000106000006000000000005000000 .white)) (h6319 : Safe .white (position 0x7000006000c0c60000106000006000000000005000000 .white)) (h6326 : Safe .white (position 0x700000006000c0c60000106000006000000000005000000 .white)) : Safe .white (position 0x6700c0c60000106000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x6000c0c60070106000006000000000005000000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x6000c0c60700106000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,3),none⟩,some (position 0x6000c0c67000106000006000000000005000000 .white)⟩, ⟨⟨(5,4),(4,4),none⟩,some (position 0x6070c0c60000106000006000000000005000000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000006000c0c60000106000006000000000005000000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x700000006000c0c60000106000006000000000005000000 .white)⟩]) (by decide) (.cons h6232 (.cons h6181 (.cons h6193 (.cons h6239 (.cons h6319 (.cons h6326 .nil))))))

theorem step6328 (h6327 : Safe .white (position 0x6700c0c60000106000006000000000005000000 .black)) : Safe .white (position 0x6700c0c60000006000016000000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x6700c0c60000106000006000000000005000000 .black)⟩]) (by decide) (.cons h6327 .nil)

theorem step6329 (h6193 : Safe .white (position 0x6000c0c67000106000006000000000005000000 .white)) (h6217 : Safe .white (position 0x6000c0c70000106000006000000000005000000 .white)) (h6326 : Safe .white (position 0x700000006000c0c60000106000006000000000005000000 .white)) : Safe .white (position 0x76000c0c60000106000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0x6000c0c67000106000006000000000005000000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0x6000c0c70000106000006000000000005000000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x700000006000c0c60000106000006000000000005000000 .white)⟩]) (by decide) (.cons h6193 (.cons h6217 (.cons h6326 .nil)))

theorem step6330 (h6329 : Safe .white (position 0x76000c0c60000106000006000000000005000000 .black)) : Safe .white (position 0x76000c0c60000006000016000000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x76000c0c60000106000006000000000005000000 .black)⟩]) (by decide) (.cons h6329 .nil)

theorem step6331 (h6150 : Safe .white (position 0x600001c60000006070006000000000005000000 .black)) : Safe .white (position 0x600000c60000106070006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,4),none⟩,some (position 0x600001c60000006070006000000000005000000 .black)⟩]) (by decide) (.cons h6150 .nil)

theorem step6332 (h6182 : Safe .white (position 0x600001c60700006000006000000000005000000 .black)) : Safe .white (position 0x600000c60700106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,4),none⟩,some (position 0x600001c60700006000006000000000005000000 .black)⟩]) (by decide) (.cons h6182 .nil)

theorem step6333 (h6188 : Safe .white (position 0x600001c70000006000006000000000005000000 .black)) : Safe .white (position 0x600000c70000106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,4),none⟩,some (position 0x600001c70000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6188 .nil)

theorem step6334 (h6178 : Safe .white (position 0x670001c60000006000006000000000005000000 .black)) : Safe .white (position 0x670000c60000106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,4),none⟩,some (position 0x670001c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6178 .nil)

theorem step6335 (h6190 : Safe .white (position 0x7600001c60000006000006000000000005000000 .black)) : Safe .white (position 0x7600000c60000106000006000000000005000000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,4),none⟩,some (position 0x7600001c60000006000006000000000005000000 .black)⟩]) (by decide) (.cons h6190 .nil)

theorem step6336 (h6331 : Safe .white (position 0x600000c60000106070006000000000005000000 .white)) (h6332 : Safe .white (position 0x600000c60700106000006000000000005000000 .white)) (h6333 : Safe .white (position 0x600000c70000106000006000000000005000000 .white)) (h6334 : Safe .white (position 0x670000c60000106000006000000000005000000 .white)) (h6335 : Safe .white (position 0x7600000c60000106000006000000000005000000 .white)) : Safe .white (position 0x600000c67000106000006000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x600000c60000106070006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x600000c60700106000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x600000c70000106000006000000000005000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x670000c60000106000006000000000005000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x7600000c60000106000006000000000005000000 .white)⟩]) (by decide) (.cons h6331 (.cons h6332 (.cons h6333 (.cons h6334 (.cons h6335 .nil)))))

theorem step6337 (h6336 : Safe .white (position 0x600000c67000106000006000000000005000000 .black)) : Safe .white (position 0x600000c67000c06000016000000000005000000 .white) :=
  node_sound (es := [⟨⟨(3,2),(2,3),none⟩,some (position 0x600000c67000106000006000000000005000000 .black)⟩]) (by decide) (.cons h6336 .nil)

theorem step6338 (h6219 : Safe .white (position 0x6000c0c60000006070016000000000005000000 .white)) (h6247 : Safe .white (position 0x6000c0c60700006000016000000000005000000 .white)) (h6305 : Safe .white (position 0x6000c0c70000006000016000000000005000000 .white)) (h6328 : Safe .white (position 0x6700c0c60000006000016000000000005000000 .white)) (h6330 : Safe .white (position 0x76000c0c60000006000016000000000005000000 .white)) (h6337 : Safe .white (position 0x600000c67000c06000016000000000005000000 .white)) : Safe .white (position 0x6000c0c67000006000016000000000005000000 .black) :=
  node_sound (es := [⟨⟨(6,3),(6,2),none⟩,some (position 0x6000c0c60000006070016000000000005000000 .white)⟩, ⟨⟨(6,3),(5,3),none⟩,some (position 0x6000c0c60700006000016000000000005000000 .white)⟩, ⟨⟨(6,3),(7,3),none⟩,some (position 0x6000c0c70000006000016000000000005000000 .white)⟩, ⟨⟨(6,3),(5,4),none⟩,some (position 0x6700c0c60000006000016000000000005000000 .white)⟩, ⟨⟨(6,3),(7,4),none⟩,some (position 0x76000c0c60000006000016000000000005000000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x600000c67000c06000016000000000005000000 .white)⟩]) (by decide) (.cons h6219 (.cons h6247 (.cons h6305 (.cons h6328 (.cons h6330 (.cons h6337 .nil))))))

theorem step6339 (h6338 : Safe .white (position 0x6000c0c67000006000016000000000005000000 .black)) : Safe .white (position 0x6000c0c67000006000006000000100005000000 .white) :=
  node_sound (es := [⟨⟨(3,1),(3,2),none⟩,some (position 0x6000c0c67000006000016000000000005000000 .black)⟩]) (by decide) (.cons h6338 .nil)

theorem step6340  : Safe .white (position 0x600001c00000006000006000000000005007000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6341  : Safe .white (position 0x600001c00000006000006000000700005000000 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step6342 (h6340 : Safe .white (position 0x600001c00000006000006000000000005007000 .white)) (h6249 : Safe .white (position 0x600001c00000006000006000000000005700000 .white)) (h6341 : Safe .white (position 0x600001c00000006000006000000700005000000 .white)) (h6194 : Safe .white (position 0x600001c00000006000006000070000005000000 .white)) : Safe .white (position 0x600001c00000006000006000000000005070000 .black) :=
  node_sound (es := [⟨⟨(4,0),(3,0),none⟩,some (position 0x600001c00000006000006000000000005007000 .white)⟩, ⟨⟨(4,0),(5,0),none⟩,some (position 0x600001c00000006000006000000000005700000 .white)⟩, ⟨⟨(4,0),(3,1),none⟩,some (position 0x600001c00000006000006000000700005000000 .white)⟩, ⟨⟨(4,0),(5,1),none⟩,some (position 0x600001c00000006000006000070000005000000 .white)⟩]) (by decide) (.cons h6340 (.cons h6249 (.cons h6341 (.cons h6194 .nil))))

theorem step6343 (h6342 : Safe .white (position 0x600001c00000006000006000000000005070000 .black)) : Safe .white (position 0x600010c00000006000006000000000005070000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,4),none⟩,some (position 0x600001c00000006000006000000000005070000 .black)⟩]) (by decide) (.cons h6342 .nil)

end ChessBareStrategy
