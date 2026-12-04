import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step262  : Safe .white (position 0x40000c0060600046000006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step263  : Safe .white (position 0x40000c0060600046000706000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step264  : Safe .white (position 0x40000c0060600746000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step265  : Safe .white (position 0x40000c0060670046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step266  : Safe .white (position 0x40000000606000c6000076000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step267  : Safe .white (position 0x400000000000000000000060600c46000006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step268  : Safe .white (position 0x400000000000000000000060600c46000706000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step269  : Safe .white (position 0x400000000000000000000060670c46000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(5,6),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step270 (h267 : Safe .white (position 0x400000000000000000000060600c46000006000000070005010000 .white)) (h268 : Safe .white (position 0x400000000000000000000060600c46000706000000000005010000 .white)) (h269 : Safe .white (position 0x400000000000000000000060670c46000006000000000005010000 .white)) : Safe .white (position 0x400000000000000000000060600c46000076000000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x400000000000000000000060600c46000006000000070005010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x400000000000000000000060600c46000706000000000005010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x400000000000000000000060670c46000006000000000005010000 .white)⟩]) (by decide) (.cons h267 (.cons h268 (.cons h269 .nil)))

theorem step271 (h270 : Safe .white (position 0x400000000000000000000060600c46000076000000000005010000 .black)) : Safe .white (position 0x4000000060600c46000076000000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(5,6),none⟩,some (position 0x400000000000000000000060600c46000076000000000005010000 .black)⟩]) (by decide) (.cons h270 .nil)

theorem step272 (h262 : Safe .white (position 0x40000c0060600046000006000000070005010000 .white)) (h263 : Safe .white (position 0x40000c0060600046000706000000000005010000 .white)) (h264 : Safe .white (position 0x40000c0060600746000006000000000005010000 .white)) (h265 : Safe .white (position 0x40000c0060670046000006000000000005010000 .white)) (h266 : Safe .white (position 0x40000000606000c6000076000000000005010000 .white)) (h271 : Safe .white (position 0x4000000060600c46000076000000000005010000 .white)) : Safe .white (position 0x40000c0060600046000076000000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x40000c0060600046000006000000070005010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x40000c0060600046000706000000000005010000 .white)⟩, ⟨⟨(3,2),(2,3),none⟩,some (position 0x40000c0060600746000006000000000005010000 .white)⟩, ⟨⟨(3,2),(4,3),none⟩,some (position 0x40000c0060670046000006000000000005010000 .white)⟩, ⟨⟨(2,4),(1,3),none⟩,some (position 0x40000000606000c6000076000000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060600c46000076000000000005010000 .white)⟩]) (by decide) (.cons h262 (.cons h263 (.cons h264 (.cons h265 (.cons h266 (.cons h271 .nil))))))

theorem step273 (h272 : Safe .white (position 0x40000c0060600046000076000000000005010000 .black)) : Safe .white (position 0x40000c0460600006000076000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,3),none⟩,some (position 0x40000c0060600046000076000000000005010000 .black)⟩]) (by decide) (.cons h272 .nil)

theorem step274  : Safe .white (position 0x4040000c0060600006000076000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step275  : Safe .white (position 0x4040000c0060670006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step276  : Safe .white (position 0x4040000c0060700006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,5),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step277 (h274 : Safe .white (position 0x4040000c0060600006000076000000000005010000 .white)) (h275 : Safe .white (position 0x4040000c0060670006000006000000000005010000 .white)) (h276 : Safe .white (position 0x4040000c0060700006000006000000000005010000 .white)) : Safe .white (position 0x4040000c0060600006000706000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x4040000c0060600006000076000000000005010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x4040000c0060670006000006000000000005010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x4040000c0060700006000006000000000005010000 .white)⟩]) (by decide) (.cons h274 (.cons h275 (.cons h276 .nil)))

theorem step278 (h277 : Safe .white (position 0x4040000c0060600006000706000000000005010000 .black)) : Safe .white (position 0x40000c0460600006000706000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,5),none⟩,some (position 0x4040000c0060600006000706000000000005010000 .black)⟩]) (by decide) (.cons h277 .nil)

theorem step279  : Safe .white (position 0x40000c0060000046000706000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step280  : Safe .white (position 0x40000c0060000046070006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step281  : Safe .white (position 0x40000c0060070046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step282  : Safe .white (position 0x40070c0060000046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step283  : Safe .white (position 0x40700c0060000046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step284  : Safe .white (position 0x40000000607000c6000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step285  : Safe .white (position 0x60000c46000706000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step286  : Safe .white (position 0x60000c46070006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step287  : Safe .white (position 0x60070c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step288  : Safe .white (position 0x7000060000c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step289  : Safe .white (position 0x70000060000c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step290 (h285 : Safe .white (position 0x60000c46000706000004000005010000 .white)) (h286 : Safe .white (position 0x60000c46070006000004000005010000 .white)) (h287 : Safe .white (position 0x60070c46000006000004000005010000 .white)) (h288 : Safe .white (position 0x7000060000c46000006000004000005010000 .white)) (h289 : Safe .white (position 0x70000060000c46000006000004000005010000 .white)) : Safe .white (position 0x60700c46000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x60000c46000706000004000005010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x60000c46070006000004000005010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x60070c46000006000004000005010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x7000060000c46000006000004000005010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x70000060000c46000006000004000005010000 .white)⟩]) (by decide) (.cons h285 (.cons h286 (.cons h287 (.cons h288 (.cons h289 .nil)))))

theorem step291 (h290 : Safe .white (position 0x60700c46000006000004000005010000 .black)) : Safe .white (position 0x4000000060700c46000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x60700c46000006000004000005010000 .black)⟩]) (by decide) (.cons h290 .nil)

theorem step292 (h279 : Safe .white (position 0x40000c0060000046000706000000000005010000 .white)) (h280 : Safe .white (position 0x40000c0060000046070006000000000005010000 .white)) (h281 : Safe .white (position 0x40000c0060070046000006000000000005010000 .white)) (h282 : Safe .white (position 0x40070c0060000046000006000000000005010000 .white)) (h283 : Safe .white (position 0x40700c0060000046000006000000000005010000 .white)) (h284 : Safe .white (position 0x40000000607000c6000006000000000005010000 .white)) (h291 : Safe .white (position 0x4000000060700c46000006000000000005010000 .white)) : Safe .white (position 0x40000c0060700046000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x40000c0060000046000706000000000005010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x40000c0060000046070006000000000005010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x40000c0060070046000006000000000005010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x40070c0060000046000006000000000005010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x40700c0060000046000006000000000005010000 .white)⟩, ⟨⟨(2,4),(1,3),none⟩,some (position 0x40000000607000c6000006000000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000060700c46000006000000000005010000 .white)⟩]) (by decide) (.cons h279 (.cons h280 (.cons h281 (.cons h282 (.cons h283 (.cons h284 (.cons h291 .nil)))))))

theorem step293 (h292 : Safe .white (position 0x40000c0060700046000006000000000005010000 .black)) : Safe .white (position 0x40000c0460700006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,3),none⟩,some (position 0x40000c0060700046000006000000000005010000 .black)⟩]) (by decide) (.cons h292 .nil)

theorem step294  : Safe .white (position 0x70040000c0060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step295  : Safe .white (position 0x700040000c0060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step296  : Safe .white (position 0x7000040000c0060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step297  : Safe .white (position 0x40007000606000c6000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step298  : Safe .white (position 0x60670c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step299  : Safe .white (position 0x7000000000060600c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step300  : Safe .white (position 0x700000000000060600c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step301 (h298 : Safe .white (position 0x60670c46000006000004000005010000 .white)) (h299 : Safe .white (position 0x7000000000060600c46000006000004000005010000 .white)) (h300 : Safe .white (position 0x700000000000060600c46000006000004000005010000 .white)) : Safe .white (position 0x700060600c46000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0x60670c46000006000004000005010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x7000000000060600c46000006000004000005010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x700000000000060600c46000006000004000005010000 .white)⟩]) (by decide) (.cons h298 (.cons h299 (.cons h300 .nil)))

theorem step302 (h301 : Safe .white (position 0x700060600c46000006000004000005010000 .black)) : Safe .white (position 0x4000700060600c46000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x700060600c46000006000004000005010000 .black)⟩]) (by decide) (.cons h301 .nil)

theorem step303 (h264 : Safe .white (position 0x40000c0060600746000006000000000005010000 .white)) (h265 : Safe .white (position 0x40000c0060670046000006000000000005010000 .white)) (h294 : Safe .white (position 0x70040000c0060600046000006000000000005010000 .white)) (h295 : Safe .white (position 0x700040000c0060600046000006000000000005010000 .white)) (h296 : Safe .white (position 0x7000040000c0060600046000006000000000005010000 .white)) (h297 : Safe .white (position 0x40007000606000c6000006000000000005010000 .white)) (h302 : Safe .white (position 0x4000700060600c46000006000000000005010000 .white)) : Safe .white (position 0x40007c0060600046000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x40000c0060600746000006000000000005010000 .white)⟩, ⟨⟨(3,4),(4,3),none⟩,some (position 0x40000c0060670046000006000000000005010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x70040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(3,4),(3,5),none⟩,some (position 0x700040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x7000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(2,4),(1,3),none⟩,some (position 0x40007000606000c6000006000000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000700060600c46000006000000000005010000 .white)⟩]) (by decide) (.cons h264 (.cons h265 (.cons h294 (.cons h295 (.cons h296 (.cons h297 (.cons h302 .nil)))))))

theorem step304 (h303 : Safe .white (position 0x40007c0060600046000006000000000005010000 .black)) : Safe .white (position 0x40007c0460600006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,3),none⟩,some (position 0x40007c0060600046000006000000000005010000 .black)⟩]) (by decide) (.cons h303 .nil)

theorem step305  : Safe .white (position 0x40000c0060700046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step306  : Safe .white (position 0x70000040000c0060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step307  : Safe .white (position 0x40700000606000c6000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step308  : Safe .white (position 0x60700c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step309  : Safe .white (position 0x7000000000000060600c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step310  : Safe .white (position 0x70000000000000060600c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step311 (h298 : Safe .white (position 0x60670c46000006000004000005010000 .white)) (h308 : Safe .white (position 0x60700c46000006000004000005010000 .white)) (h300 : Safe .white (position 0x700000000000060600c46000006000004000005010000 .white)) (h309 : Safe .white (position 0x7000000000000060600c46000006000004000005010000 .white)) (h310 : Safe .white (position 0x70000000000000060600c46000006000004000005010000 .white)) : Safe .white (position 0x70000060600c46000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x60670c46000006000004000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x60700c46000006000004000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x700000000000060600c46000006000004000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x7000000000000060600c46000006000004000005010000 .white)⟩, ⟨⟨(5,4),(6,5),none⟩,some (position 0x70000000000000060600c46000006000004000005010000 .white)⟩]) (by decide) (.cons h298 (.cons h308 (.cons h300 (.cons h309 (.cons h310 .nil)))))

theorem step312 (h311 : Safe .white (position 0x70000060600c46000006000004000005010000 .black)) : Safe .white (position 0x4070000060600c46000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x70000060600c46000006000004000005010000 .black)⟩]) (by decide) (.cons h311 .nil)

theorem step313 (h265 : Safe .white (position 0x40000c0060670046000006000000000005010000 .white)) (h305 : Safe .white (position 0x40000c0060700046000006000000000005010000 .white)) (h296 : Safe .white (position 0x7000040000c0060600046000006000000000005010000 .white)) (h306 : Safe .white (position 0x70000040000c0060600046000006000000000005010000 .white)) (h307 : Safe .white (position 0x40700000606000c6000006000000000005010000 .white)) (h312 : Safe .white (position 0x4070000060600c46000006000000000005010000 .white)) : Safe .white (position 0x40700c0060600046000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(5,4),(4,3),none⟩,some (position 0x40000c0060670046000006000000000005010000 .white)⟩, ⟨⟨(5,4),(5,3),none⟩,some (position 0x40000c0060700046000006000000000005010000 .white)⟩, ⟨⟨(5,4),(4,5),none⟩,some (position 0x7000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(5,4),(5,5),none⟩,some (position 0x70000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(2,4),(1,3),none⟩,some (position 0x40700000606000c6000006000000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4070000060600c46000006000000000005010000 .white)⟩]) (by decide) (.cons h265 (.cons h305 (.cons h296 (.cons h306 (.cons h307 (.cons h312 .nil))))))

theorem step314 (h313 : Safe .white (position 0x40700c0060600046000006000000000005010000 .black)) : Safe .white (position 0x40700c0460600006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,3),none⟩,some (position 0x40700c0060600046000006000000000005010000 .black)⟩]) (by decide) (.cons h313 .nil)

theorem step315  : Safe .white (position 0x460600c06000706000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step316  : Safe .white (position 0x460700c06000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step317  : Safe .white (position 0x700460600c06000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step318  : Safe .white (position 0x70000460600c06000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step319 (h315 : Safe .white (position 0x460600c06000706000004000005010000 .white)) (h316 : Safe .white (position 0x460700c06000006000004000005010000 .white)) (h317 : Safe .white (position 0x700460600c06000006000004000005010000 .white)) (h318 : Safe .white (position 0x70000460600c06000006000004000005010000 .white)) : Safe .white (position 0x460670c06000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x460600c06000706000004000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x460700c06000006000004000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x700460600c06000006000004000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x70000460600c06000006000004000005010000 .white)⟩]) (by decide) (.cons h315 (.cons h316 (.cons h317 (.cons h318 .nil))))

theorem step320 (h319 : Safe .white (position 0x460670c06000006000004000005010000 .black)) : Safe .white (position 0x4000000460670c06000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x460670c06000006000004000005010000 .black)⟩]) (by decide) (.cons h319 .nil)

theorem step321 (h273 : Safe .white (position 0x40000c0460600006000076000000000005010000 .white)) (h278 : Safe .white (position 0x40000c0460600006000706000000000005010000 .white)) (h293 : Safe .white (position 0x40000c0460700006000006000000000005010000 .white)) (h304 : Safe .white (position 0x40007c0460600006000006000000000005010000 .white)) (h314 : Safe .white (position 0x40700c0460600006000006000000000005010000 .white)) (h320 : Safe .white (position 0x4000000460670c06000006000000000005010000 .white)) : Safe .white (position 0x40000c0460670006000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000c0460600006000076000000000005010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0460600006000706000000000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x40000c0460700006000006000000000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x40007c0460600006000006000000000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0460600006000006000000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000460670c06000006000000000005010000 .white)⟩]) (by decide) (.cons h273 (.cons h278 (.cons h293 (.cons h304 (.cons h314 (.cons h320 .nil))))))

theorem step322 (h321 : Safe .white (position 0x40000c0460670006000006000000000005010000 .black)) : Safe .white (position 0xc0000c0460670006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x40000c0460670006000006000000000005010000 .black)⟩]) (by decide) (.cons h321 .nil)

theorem step323  : Safe .white (position 0x40007c0060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step324  : Safe .white (position 0x7000000000040000c0060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step325  : Safe .white (position 0x70000000000040000c0060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step326  : Safe .white (position 0x700000000000040000c0060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step327  : Safe .white (position 0x700040000000606000c6000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step328 (h323 : Safe .white (position 0x40007c0060600046000006000000000005010000 .white)) (h294 : Safe .white (position 0x70040000c0060600046000006000000000005010000 .white)) (h296 : Safe .white (position 0x7000040000c0060600046000006000000000005010000 .white)) (h324 : Safe .white (position 0x7000000000040000c0060600046000006000000000005010000 .white)) (h325 : Safe .white (position 0x70000000000040000c0060600046000006000000000005010000 .white)) (h326 : Safe .white (position 0x700000000000040000c0060600046000006000000000005010000 .white)) (h327 : Safe .white (position 0x700040000000606000c6000006000000000005010000 .white)) : Safe .white (position 0x700040000c0060600046000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(3,4),none⟩,some (position 0x40007c0060600046000006000000000005010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x70040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x7000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7000000000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70000000000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700000000000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(2,4),(1,3),none⟩,some (position 0x700040000000606000c6000006000000000005010000 .white)⟩]) (by decide) (.cons h323 (.cons h294 (.cons h296 (.cons h324 (.cons h325 (.cons h326 (.cons h327 .nil)))))))

theorem step329 (h328 : Safe .white (position 0x700040000c0060600046000006000000000005010000 .black)) : Safe .white (position 0x700040000c0460600006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,3),none⟩,some (position 0x700040000c0060600046000006000000000005010000 .black)⟩]) (by decide) (.cons h328 .nil)

theorem step330  : Safe .white (position 0x740000c0060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step331  : Safe .white (position 0x7040000c0060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step332  : Safe .white (position 0x70000000040000c0060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step333  : Safe .white (position 0x7000000000000000040000c0060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step334  : Safe .white (position 0x70000000000000000040000c0060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step335  : Safe .white (position 0x700000000000000000040000c0060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step336  : Safe .white (position 0x700000000040000000606000c6000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step337  : Safe .white (position 0x70000000060600c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step338  : Safe .white (position 0x700000000060600c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step339  : Safe .white (position 0x7000000000000000060600c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step340  : Safe .white (position 0x700000000000000000060600c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step341  : Safe .white (position 0x700000000000000000000000060600c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step342  : Safe .white (position 0x7000000000000000000000000060600c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step343  : Safe .white (position 0x70000000000000000000000000060600c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step344 (h337 : Safe .white (position 0x70000000060600c46000006000004000005010000 .white)) (h338 : Safe .white (position 0x700000000060600c46000006000004000005010000 .white)) (h299 : Safe .white (position 0x7000000000060600c46000006000004000005010000 .white)) (h339 : Safe .white (position 0x7000000000000000060600c46000006000004000005010000 .white)) (h340 : Safe .white (position 0x700000000000000000060600c46000006000004000005010000 .white)) (h341 : Safe .white (position 0x700000000000000000000000060600c46000006000004000005010000 .white)) (h342 : Safe .white (position 0x7000000000000000000000000060600c46000006000004000005010000 .white)) (h343 : Safe .white (position 0x70000000000000000000000000060600c46000006000004000005010000 .white)) : Safe .white (position 0x70000000000000000060600c46000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(1,6),(0,5),none⟩,some (position 0x70000000060600c46000006000004000005010000 .white)⟩, ⟨⟨(1,6),(1,5),none⟩,some (position 0x700000000060600c46000006000004000005010000 .white)⟩, ⟨⟨(1,6),(2,5),none⟩,some (position 0x7000000000060600c46000006000004000005010000 .white)⟩, ⟨⟨(1,6),(0,6),none⟩,some (position 0x7000000000000000060600c46000006000004000005010000 .white)⟩, ⟨⟨(1,6),(2,6),none⟩,some (position 0x700000000000000000060600c46000006000004000005010000 .white)⟩, ⟨⟨(1,6),(0,7),none⟩,some (position 0x700000000000000000000000060600c46000006000004000005010000 .white)⟩, ⟨⟨(1,6),(1,7),none⟩,some (position 0x7000000000000000000000000060600c46000006000004000005010000 .white)⟩, ⟨⟨(1,6),(2,7),none⟩,some (position 0x70000000000000000000000000060600c46000006000004000005010000 .white)⟩]) (by decide) (.cons h337 (.cons h338 (.cons h299 (.cons h339 (.cons h340 (.cons h341 (.cons h342 (.cons h343 .nil))))))))

theorem step345 (h344 : Safe .white (position 0x70000000000000000060600c46000006000004000005010000 .black)) : Safe .white (position 0x70000000004000000060600c46000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x70000000000000000060600c46000006000004000005010000 .black)⟩]) (by decide) (.cons h344 .nil)

theorem step346 (h330 : Safe .white (position 0x740000c0060600046000006000000000005010000 .white)) (h331 : Safe .white (position 0x7040000c0060600046000006000000000005010000 .white)) (h294 : Safe .white (position 0x70040000c0060600046000006000000000005010000 .white)) (h332 : Safe .white (position 0x70000000040000c0060600046000006000000000005010000 .white)) (h324 : Safe .white (position 0x7000000000040000c0060600046000006000000000005010000 .white)) (h333 : Safe .white (position 0x7000000000000000040000c0060600046000006000000000005010000 .white)) (h334 : Safe .white (position 0x70000000000000000040000c0060600046000006000000000005010000 .white)) (h335 : Safe .white (position 0x700000000000000000040000c0060600046000006000000000005010000 .white)) (h336 : Safe .white (position 0x700000000040000000606000c6000006000000000005010000 .white)) (h345 : Safe .white (position 0x70000000004000000060600c46000006000000000005010000 .white)) : Safe .white (position 0x700000000040000c0060600046000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(1,6),(0,5),none⟩,some (position 0x740000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(1,6),(1,5),none⟩,some (position 0x7040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(1,6),(2,5),none⟩,some (position 0x70040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(1,6),(0,6),none⟩,some (position 0x70000000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(1,6),(2,6),none⟩,some (position 0x7000000000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(1,6),(0,7),none⟩,some (position 0x7000000000000000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(1,6),(1,7),none⟩,some (position 0x70000000000000000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(1,6),(2,7),none⟩,some (position 0x700000000000000000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(2,4),(1,3),none⟩,some (position 0x700000000040000000606000c6000006000000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x70000000004000000060600c46000006000000000005010000 .white)⟩]) (by decide) (.cons h330 (.cons h331 (.cons h294 (.cons h332 (.cons h324 (.cons h333 (.cons h334 (.cons h335 (.cons h336 (.cons h345 .nil))))))))))

theorem step347 (h346 : Safe .white (position 0x700000000040000c0060600046000006000000000005010000 .black)) : Safe .white (position 0x700000000040000c0460600006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,3),none⟩,some (position 0x700000000040000c0060600046000006000000000005010000 .black)⟩]) (by decide) (.cons h346 .nil)

theorem step348  : Safe .white (position 0x7000000000000000000040000c0060600046000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step349  : Safe .white (position 0x70000000000040000000606000c6000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step350  : Safe .white (position 0x700000000000000000000000000060600c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step351  : Safe .white (position 0x7000000000000000000000000000060600c46000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step352 (h299 : Safe .white (position 0x7000000000060600c46000006000004000005010000 .white)) (h300 : Safe .white (position 0x700000000000060600c46000006000004000005010000 .white)) (h340 : Safe .white (position 0x700000000000000000060600c46000006000004000005010000 .white)) (h343 : Safe .white (position 0x70000000000000000000000000060600c46000006000004000005010000 .white)) (h350 : Safe .white (position 0x700000000000000000000000000060600c46000006000004000005010000 .white)) (h351 : Safe .white (position 0x7000000000000000000000000000060600c46000006000004000005010000 .white)) : Safe .white (position 0x7000000000000000000060600c46000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,5),none⟩,some (position 0x7000000000060600c46000006000004000005010000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x700000000000060600c46000006000004000005010000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x700000000000000000060600c46000006000004000005010000 .white)⟩, ⟨⟨(3,6),(2,7),none⟩,some (position 0x70000000000000000000000000060600c46000006000004000005010000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x700000000000000000000000000060600c46000006000004000005010000 .white)⟩, ⟨⟨(3,6),(4,7),none⟩,some (position 0x7000000000000000000000000000060600c46000006000004000005010000 .white)⟩]) (by decide) (.cons h299 (.cons h300 (.cons h340 (.cons h343 (.cons h350 (.cons h351 .nil))))))

theorem step353 (h352 : Safe .white (position 0x7000000000000000000060600c46000006000004000005010000 .black)) : Safe .white (position 0x7000000000004000000060600c46000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x7000000000000000000060600c46000006000004000005010000 .black)⟩]) (by decide) (.cons h352 .nil)

theorem step354 (h294 : Safe .white (position 0x70040000c0060600046000006000000000005010000 .white)) (h295 : Safe .white (position 0x700040000c0060600046000006000000000005010000 .white)) (h296 : Safe .white (position 0x7000040000c0060600046000006000000000005010000 .white)) (h324 : Safe .white (position 0x7000000000040000c0060600046000006000000000005010000 .white)) (h326 : Safe .white (position 0x700000000000040000c0060600046000006000000000005010000 .white)) (h335 : Safe .white (position 0x700000000000000000040000c0060600046000006000000000005010000 .white)) (h348 : Safe .white (position 0x7000000000000000000040000c0060600046000006000000000005010000 .white)) (h349 : Safe .white (position 0x70000000000040000000606000c6000006000000000005010000 .white)) (h353 : Safe .white (position 0x7000000000004000000060600c46000006000000000005010000 .white)) : Safe .white (position 0x70000000000040000c0060600046000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,5),none⟩,some (position 0x70040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(3,6),(3,5),none⟩,some (position 0x700040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x7000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x7000000000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(3,6),(4,6),none⟩,some (position 0x700000000000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(3,6),(2,7),none⟩,some (position 0x700000000000000000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x7000000000000000000040000c0060600046000006000000000005010000 .white)⟩, ⟨⟨(2,4),(1,3),none⟩,some (position 0x70000000000040000000606000c6000006000000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7000000000004000000060600c46000006000000000005010000 .white)⟩]) (by decide) (.cons h294 (.cons h295 (.cons h296 (.cons h324 (.cons h326 (.cons h335 (.cons h348 (.cons h349 (.cons h353 .nil)))))))))

theorem step355 (h354 : Safe .white (position 0x70000000000040000c0060600046000006000000000005010000 .black)) : Safe .white (position 0x70000000000040000c0460600006000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,3),none⟩,some (position 0x70000000000040000c0060600046000006000000000005010000 .black)⟩]) (by decide) (.cons h354 .nil)

theorem step356  : Safe .white (position 0x70460600c06000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step357  : Safe .white (position 0x70000000000460600c06000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step358  : Safe .white (position 0x70000000000000000460600c06000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step359  : Safe .white (position 0x7000000000000000000460600c06000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step360 (h356 : Safe .white (position 0x70460600c06000006000004000005010000 .white)) (h317 : Safe .white (position 0x700460600c06000006000004000005010000 .white)) (h357 : Safe .white (position 0x70000000000460600c06000006000004000005010000 .white)) (h358 : Safe .white (position 0x70000000000000000460600c06000006000004000005010000 .white)) (h359 : Safe .white (position 0x7000000000000000000460600c06000006000004000005010000 .white)) : Safe .white (position 0x7000000000460600c06000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(2,4),none⟩,some (position 0x70460600c06000006000004000005010000 .white)⟩, ⟨⟨(2,5),(3,4),none⟩,some (position 0x700460600c06000006000004000005010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x70000000000460600c06000006000004000005010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x70000000000000000460600c06000006000004000005010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x7000000000000000000460600c06000006000004000005010000 .white)⟩]) (by decide) (.cons h356 (.cons h317 (.cons h357 (.cons h358 (.cons h359 .nil)))))

theorem step361 (h360 : Safe .white (position 0x7000000000460600c06000006000004000005010000 .black)) : Safe .white (position 0x7004000000460600c06000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x7000000000460600c06000006000004000005010000 .black)⟩]) (by decide) (.cons h360 .nil)

theorem step362 (h304 : Safe .white (position 0x40007c0460600006000006000000000005010000 .white)) (h329 : Safe .white (position 0x700040000c0460600006000006000000000005010000 .white)) (h347 : Safe .white (position 0x700000000040000c0460600006000006000000000005010000 .white)) (h355 : Safe .white (position 0x70000000000040000c0460600006000006000000000005010000 .white)) (h361 : Safe .white (position 0x7004000000460600c06000006000000000005010000 .white)) : Safe .white (position 0x70040000c0460600006000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(3,4),none⟩,some (position 0x40007c0460600006000006000000000005010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x700040000c0460600006000006000000000005010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x700000000040000c0460600006000006000000000005010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x70000000000040000c0460600006000006000000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x7004000000460600c06000006000000000005010000 .white)⟩]) (by decide) (.cons h304 (.cons h329 (.cons h347 (.cons h355 (.cons h361 .nil)))))

theorem step363 (h362 : Safe .white (position 0x70040000c0460600006000006000000000005010000 .black)) : Safe .white (position 0x700c0000c0460600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,some (position 0x70040000c0460600006000006000000000005010000 .black)⟩]) (by decide) (.cons h362 .nil)

theorem step364  : Safe .white (position 0xc000040060670006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step365  : Safe .white (position 0xc000070060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step366  : Safe .white (position 0x700c000040060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step367  : Safe .white (position 0x70000c000040060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step368 (h364 : Safe .white (position 0xc000040060670006000006000004000005010000 .white)) (h365 : Safe .white (position 0xc000070060600006000006000004000005010000 .white)) (h366 : Safe .white (position 0x700c000040060600006000006000004000005010000 .white)) (h367 : Safe .white (position 0x70000c000040060600006000006000004000005010000 .white)) : Safe .white (position 0xc000740060600006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,4),(4,3),none⟩,some (position 0xc000040060670006000006000004000005010000 .white)⟩, ⟨⟨(3,4),(2,4),none⟩,some (position 0xc000070060600006000006000004000005010000 .white)⟩, ⟨⟨(3,4),(2,5),none⟩,some (position 0x700c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(3,4),(4,5),none⟩,some (position 0x70000c000040060600006000006000004000005010000 .white)⟩]) (by decide) (.cons h364 (.cons h365 (.cons h366 (.cons h367 .nil))))

theorem step369 (h368 : Safe .white (position 0xc000740060600006000006000004000005010000 .black)) : Safe .white (position 0xc0007c0060600046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,some (position 0xc000740060600006000006000004000005010000 .black)⟩]) (by decide) (.cons h368 .nil)

theorem step370  : Safe .white (position 0xc000740060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step371  : Safe .white (position 0x7000000000c000040060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step372  : Safe .white (position 0x70000000000c000040060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step373  : Safe .white (position 0x700000000000c000040060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step374 (h365 : Safe .white (position 0xc000070060600006000006000004000005010000 .white)) (h370 : Safe .white (position 0xc000740060600006000006000004000005010000 .white)) (h371 : Safe .white (position 0x7000000000c000040060600006000006000004000005010000 .white)) (h372 : Safe .white (position 0x70000000000c000040060600006000006000004000005010000 .white)) (h373 : Safe .white (position 0x700000000000c000040060600006000006000004000005010000 .white)) : Safe .white (position 0x700c000040060600006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(2,4),none⟩,some (position 0xc000070060600006000006000004000005010000 .white)⟩, ⟨⟨(2,5),(3,4),none⟩,some (position 0xc000740060600006000006000004000005010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x7000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x70000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x700000000000c000040060600006000006000004000005010000 .white)⟩]) (by decide) (.cons h365 (.cons h370 (.cons h371 (.cons h372 (.cons h373 .nil)))))

theorem step375 (h374 : Safe .white (position 0x700c000040060600006000006000004000005010000 .black)) : Safe .white (position 0x700c0000c0060600046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,some (position 0x700c000040060600006000006000004000005010000 .black)⟩]) (by decide) (.cons h374 .nil)

theorem step376  : Safe .white (position 0xc070040060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step377  : Safe .white (position 0x700000c000040060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step378  : Safe .white (position 0x70000000000000c000040060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step379 (h370 : Safe .white (position 0xc000740060600006000006000004000005010000 .white)) (h376 : Safe .white (position 0xc070040060600006000006000004000005010000 .white)) (h377 : Safe .white (position 0x700000c000040060600006000006000004000005010000 .white)) (h373 : Safe .white (position 0x700000000000c000040060600006000006000004000005010000 .white)) (h378 : Safe .white (position 0x70000000000000c000040060600006000006000004000005010000 .white)) : Safe .white (position 0x70000c000040060600006000006000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,5),(3,4),none⟩,some (position 0xc000740060600006000006000004000005010000 .white)⟩, ⟨⟨(4,5),(5,4),none⟩,some (position 0xc070040060600006000006000004000005010000 .white)⟩, ⟨⟨(4,5),(5,5),none⟩,some (position 0x700000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(4,5),(3,6),none⟩,some (position 0x700000000000c000040060600006000006000004000005010000 .white)⟩, ⟨⟨(4,5),(5,6),none⟩,some (position 0x70000000000000c000040060600006000006000004000005010000 .white)⟩]) (by decide) (.cons h370 (.cons h376 (.cons h377 (.cons h373 (.cons h378 .nil)))))

theorem step380 (h379 : Safe .white (position 0x70000c000040060600006000006000004000005010000 .black)) : Safe .white (position 0x70000c0000c0060600046000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,4),none⟩,some (position 0x70000c000040060600006000006000004000005010000 .black)⟩]) (by decide) (.cons h379 .nil)

theorem step381  : Safe .white (position 0x700000000000000000c000040060600006000006000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(7,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessBareStrategy
