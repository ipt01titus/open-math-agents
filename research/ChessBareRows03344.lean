import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step3344 (h3343 : Safe .white (position 0x4000000c60000206000006000000007005010000 .black)) : Safe .white (position 0x4000200c60000c06000006000000007005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x4000000c60000206000006000000007005010000 .black)⟩]) (by decide) (.cons h3343 .nil)

theorem step3345 (h3327 : Safe .white (position 0x4000000c60000206000006000000000005010070 .white)) (h3338 : Safe .white (position 0x4000000c60000206000006000000000005010700 .white)) (h3330 : Safe .white (position 0x4000000c60000206000006000000007005010000 .white)) : Safe .white (position 0x4000000c60000206000006000000070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x4000000c60000206000006000000000005010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x4000000c60000206000006000000000005010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x4000000c60000206000006000000007005010000 .white)⟩]) (by decide) (.cons h3327 (.cons h3338 (.cons h3330 .nil)))

theorem step3346 (h3345 : Safe .white (position 0x4000000c60000206000006000000070005010000 .black)) : Safe .white (position 0x4000200c60000c06000006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x4000000c60000206000006000000070005010000 .black)⟩]) (by decide) (.cons h3345 .nil)

theorem step3347 (h3330 : Safe .white (position 0x4000000c60000206000006000000007005010000 .white)) : Safe .white (position 0x4000000c60000206000006070000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(1,1),none⟩,some (position 0x4000000c60000206000006000000007005010000 .white)⟩]) (by decide) (.cons h3330 .nil)

theorem step3348 (h3347 : Safe .white (position 0x4000000c60000206000006070000000005010000 .black)) : Safe .white (position 0x4000200c60000c06000006070000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x4000000c60000206000006070000000005010000 .black)⟩]) (by decide) (.cons h3347 .nil)

theorem step3349  : Safe .white (position 0x4000000c60000020000006000000000705010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3350  : Safe .white (position 0x40000000600000c0000006070000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3351 (h3349 : Safe .white (position 0x4000000c60000020000006000000000705010000 .white)) (h3350 : Safe .white (position 0x40000000600000c0000006070000000005010000 .white)) : Safe .white (position 0x4000000c60000020000006070000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0x4000000c60000020000006000000000705010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000600000c0000006070000000005010000 .white)⟩]) (by decide) (.cons h3349 (.cons h3350 .nil))

theorem step3352 (h3351 : Safe .white (position 0x4000000c60000020000006070000000005010000 .black)) : Safe .white (position 0x4000000c60000200000006070000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,3),none⟩,some (position 0x4000000c60000020000006070000000005010000 .black)⟩]) (by decide) (.cons h3351 .nil)

theorem step3353 (h3352 : Safe .white (position 0x4000000c60000200000006070000000005010000 .white)) : Safe .white (position 0x4000000c60000207000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0x4000000c60000200000006070000000005010000 .white)⟩]) (by decide) (.cons h3352 .nil)

theorem step3354 (h3353 : Safe .white (position 0x4000000c60000207000006000000000005010000 .black)) : Safe .white (position 0x4000200c60000c07000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x4000000c60000207000006000000000005010000 .black)⟩]) (by decide) (.cons h3353 .nil)

theorem step3355 (h3335 : Safe .white (position 0x4000200c60000c06000006000000000705010000 .white)) (h3344 : Safe .white (position 0x4000200c60000c06000006000000007005010000 .white)) (h3346 : Safe .white (position 0x4000200c60000c06000006000000070005010000 .white)) (h3348 : Safe .white (position 0x4000200c60000c06000006070000000005010000 .white)) (h3308 : Safe .white (position 0x4000200c60000c06000007000000000005010000 .white)) (h3354 : Safe .white (position 0x4000200c60000c07000006000000000005010000 .white)) : Safe .white (position 0x4000200c60000c06000006700000000005010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0x4000200c60000c06000006000000000705010000 .white)⟩, ⟨⟨(1,2),(1,1),none⟩,some (position 0x4000200c60000c06000006000000007005010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0x4000200c60000c06000006000000070005010000 .white)⟩, ⟨⟨(1,2),(0,2),none⟩,some (position 0x4000200c60000c06000006070000000005010000 .white)⟩, ⟨⟨(1,2),(2,2),none⟩,some (position 0x4000200c60000c06000007000000000005010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0x4000200c60000c07000006000000000005010000 .white)⟩]) (by decide) (.cons h3335 (.cons h3344 (.cons h3346 (.cons h3348 (.cons h3308 (.cons h3354 .nil))))))

theorem step3356 (h3355 : Safe .white (position 0x4000200c60000c06000006700000000005010000 .black)) : Safe .white (position 0x200000000000000000000004000000c60000c06000006700000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,4),none⟩,some (position 0x4000200c60000c06000006700000000005010000 .black)⟩]) (by decide) (.cons h3355 .nil)

theorem step3357 (h3244 : Safe .white (position 0x2000000000000000000000040000c0c60000006000006000000007005010000 .white)) (h3248 : Safe .white (position 0x2000000000000000000000040000c0c60000006000006000000070005010000 .white)) (h3250 : Safe .white (position 0x2000000000000000000000040000c0c60000006000006070000000005010000 .white)) (h3310 : Safe .white (position 0x2000000000000000000000040000c0c60000006000007000000000005010000 .white)) (h3317 : Safe .white (position 0x2000000000000000000000040000c0c60000007000006000000000005010000 .white)) (h3356 : Safe .white (position 0x200000000000000000000004000000c60000c06000006700000000005010000 .white)) : Safe .white (position 0x2000000000000000000000040000c0c60000006000006700000000005010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(1,1),none⟩,some (position 0x2000000000000000000000040000c0c60000006000006000000007005010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0x2000000000000000000000040000c0c60000006000006000000070005010000 .white)⟩, ⟨⟨(1,2),(0,2),none⟩,some (position 0x2000000000000000000000040000c0c60000006000006070000000005010000 .white)⟩, ⟨⟨(1,2),(2,2),none⟩,some (position 0x2000000000000000000000040000c0c60000006000007000000000005010000 .white)⟩, ⟨⟨(1,2),(0,3),none⟩,some (position 0x2000000000000000000000040000c0c60000007000006000000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x200000000000000000000004000000c60000c06000006700000000005010000 .white)⟩]) (by decide) (.cons h3244 (.cons h3248 (.cons h3250 (.cons h3310 (.cons h3317 (.cons h3356 .nil))))))

theorem step3358 (h3357 : Safe .white (position 0x2000000000000000000000040000c0c60000006000006700000000005010000 .black)) : Safe .white (position 0x60000000000000040000c0c60000006000006700000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,6),(6,7),some .queen⟩,some (position 0x2000000000000000000000040000c0c60000006000006700000000005010000 .black)⟩]) (by decide) (.cons h3357 .nil)

theorem step3359 (h3252 : Safe .white (position 0x4000020c60000006000000000000000005010070 .white)) (h3253 : Safe .white (position 0x4000020c60000006000000000000000705010000 .white)) (h3257 : Safe .white (position 0x4000020c60000006000000000000007005010000 .white)) : Safe .white (position 0x4000020c60000006000000000000000005010007 .black) :=
  node_sound (es := [⟨⟨(0,0),(1,0),none⟩,some (position 0x4000020c60000006000000000000000005010070 .white)⟩, ⟨⟨(0,0),(0,1),none⟩,some (position 0x4000020c60000006000000000000000705010000 .white)⟩, ⟨⟨(0,0),(1,1),none⟩,some (position 0x4000020c60000006000000000000007005010000 .white)⟩]) (by decide) (.cons h3252 (.cons h3253 (.cons h3257 .nil)))

theorem step3360 (h3359 : Safe .white (position 0x4000020c60000006000000000000000005010007 .black)) : Safe .white (position 0x40000c0c60000206000000000000000005010007 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x4000020c60000006000000000000000005010007 .black)⟩]) (by decide) (.cons h3359 .nil)

theorem step3361 (h3251 : Safe .white (position 0x4000020c60000006000000000000000005010007 .white)) (h3253 : Safe .white (position 0x4000020c60000006000000000000000705010000 .white)) (h3257 : Safe .white (position 0x4000020c60000006000000000000007005010000 .white)) : Safe .white (position 0x4000020c60000006000000000000000005010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,0),none⟩,some (position 0x4000020c60000006000000000000000005010007 .white)⟩, ⟨⟨(1,0),(0,1),none⟩,some (position 0x4000020c60000006000000000000000705010000 .white)⟩, ⟨⟨(1,0),(1,1),none⟩,some (position 0x4000020c60000006000000000000007005010000 .white)⟩]) (by decide) (.cons h3251 (.cons h3253 (.cons h3257 .nil)))

theorem step3362 (h3361 : Safe .white (position 0x4000020c60000006000000000000000005010070 .black)) : Safe .white (position 0x40000c0c60000206000000000000000005010070 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x4000020c60000006000000000000000005010070 .black)⟩]) (by decide) (.cons h3361 .nil)

theorem step3363  : Safe .white (position 0x4000020c60000007000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3364 (h3253 : Safe .white (position 0x4000020c60000006000000000000000705010000 .white)) (h3257 : Safe .white (position 0x4000020c60000006000000000000007005010000 .white)) (h3254 : Safe .white (position 0x4000020c60000006000000700000000005010000 .white)) (h3363 : Safe .white (position 0x4000020c60000007000000000000000005010000 .white)) : Safe .white (position 0x4000020c60000006000000070000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0x4000020c60000006000000000000000705010000 .white)⟩, ⟨⟨(0,2),(1,1),none⟩,some (position 0x4000020c60000006000000000000007005010000 .white)⟩, ⟨⟨(0,2),(1,2),none⟩,some (position 0x4000020c60000006000000700000000005010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0x4000020c60000007000000000000000005010000 .white)⟩]) (by decide) (.cons h3253 (.cons h3257 (.cons h3254 (.cons h3363 .nil))))

theorem step3365 (h3364 : Safe .white (position 0x4000020c60000006000000070000000005010000 .black)) : Safe .white (position 0x40000c0c60000206000000070000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x4000020c60000006000000070000000005010000 .black)⟩]) (by decide) (.cons h3364 .nil)

theorem step3366 (h3360 : Safe .white (position 0x40000c0c60000206000000000000000005010007 .white)) (h3362 : Safe .white (position 0x40000c0c60000206000000000000000005010070 .white)) (h3365 : Safe .white (position 0x40000c0c60000206000000070000000005010000 .white)) : Safe .white (position 0x40000c0c60000206000000000000007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x40000c0c60000206000000000000000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x40000c0c60000206000000000000000005010070 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x40000c0c60000206000000070000000005010000 .white)⟩]) (by decide) (.cons h3360 (.cons h3362 (.cons h3365 .nil)))

theorem step3367 (h3366 : Safe .white (position 0x40000c0c60000206000000000000007005010000 .black)) : Safe .white (position 0x2000000000000000000000040000c0c60000006000000000000007005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0x40000c0c60000206000000000000007005010000 .black)⟩]) (by decide) (.cons h3366 .nil)

theorem step3368 (h3255 : Safe .white (position 0x4000020c60000006000000000000007005010000 .black)) : Safe .white (position 0x40000c0c60000206000000000000007005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x4000020c60000006000000000000007005010000 .black)⟩]) (by decide) (.cons h3255 .nil)

theorem step3369 (h3362 : Safe .white (position 0x40000c0c60000206000000000000000005010070 .white)) (h3368 : Safe .white (position 0x40000c0c60000206000000000000007005010000 .white)) : Safe .white (position 0x40000c0c60000206000000000000070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x40000c0c60000206000000000000000005010070 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x40000c0c60000206000000000000007005010000 .white)⟩]) (by decide) (.cons h3362 (.cons h3368 .nil))

theorem step3370 (h3369 : Safe .white (position 0x40000c0c60000206000000000000070005010000 .black)) : Safe .white (position 0x2000000000000000000000040000c0c60000006000000000000070005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0x40000c0c60000206000000000000070005010000 .black)⟩]) (by decide) (.cons h3369 .nil)

theorem step3371 (h3257 : Safe .white (position 0x4000020c60000006000000000000007005010000 .white)) (h3254 : Safe .white (position 0x4000020c60000006000000700000000005010000 .white)) (h3258 : Safe .white (position 0x4000020c60000006000070000000000005010000 .white)) : Safe .white (position 0x4000020c60000006000007000000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x4000020c60000006000000000000007005010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x4000020c60000006000000700000000005010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x4000020c60000006000070000000000005010000 .white)⟩]) (by decide) (.cons h3257 (.cons h3254 (.cons h3258 .nil)))

theorem step3372 (h3371 : Safe .white (position 0x4000020c60000006000007000000000005010000 .black)) : Safe .white (position 0x40002c0c60000006000007000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x4000020c60000006000007000000000005010000 .black)⟩]) (by decide) (.cons h3371 .nil)

theorem step3373  : Safe .white (position 0x4000020c60070006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3374  : Safe .white (position 0x4000020c60700006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3375 (h3258 : Safe .white (position 0x4000020c60000006000070000000000005010000 .white)) (h3373 : Safe .white (position 0x4000020c60070006000000000000000005010000 .white)) (h3374 : Safe .white (position 0x4000020c60700006000000000000000005010000 .white)) : Safe .white (position 0x4000020c60000006000700000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x4000020c60000006000070000000000005010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x4000020c60070006000000000000000005010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x4000020c60700006000000000000000005010000 .white)⟩]) (by decide) (.cons h3258 (.cons h3373 (.cons h3374 .nil)))

theorem step3376 (h3375 : Safe .white (position 0x4000020c60000006000700000000000005010000 .black)) : Safe .white (position 0x40002c0c60000006000700000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x4000020c60000006000700000000000005010000 .black)⟩]) (by decide) (.cons h3375 .nil)

theorem step3377 (h3260 : Safe .white (position 0x40002c0c60000006000000000000070005010000 .white)) (h3372 : Safe .white (position 0x40002c0c60000006000007000000000005010000 .white)) (h3376 : Safe .white (position 0x40002c0c60000006000700000000000005010000 .white)) : Safe .white (position 0x40002c0c60000006000070000000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x40002c0c60000006000000000000070005010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x40002c0c60000006000007000000000005010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x40002c0c60000006000700000000000005010000 .white)⟩]) (by decide) (.cons h3260 (.cons h3372 (.cons h3376 .nil)))

theorem step3378 (h3377 : Safe .white (position 0x40002c0c60000006000070000000000005010000 .black)) : Safe .white (position 0x2000000000000000000000040000c0c60000006000070000000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,4),none⟩,some (position 0x40002c0c60000006000070000000000005010000 .black)⟩]) (by decide) (.cons h3377 .nil)

theorem step3379  : Safe .white (position 0x20c60000006000000000004000005010007 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3380  : Safe .white (position 0x20c60000006000000000004000005010070 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3381 (h3379 : Safe .white (position 0x20c60000006000000000004000005010007 .white)) (h3380 : Safe .white (position 0x20c60000006000000000004000005010070 .white)) (h3261 : Safe .white (position 0x20c60000006000000000004000705010000 .white)) (h3263 : Safe .white (position 0x20c60000006000000700004000005010000 .white)) : Safe .white (position 0x20c60000006000000000004007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x20c60000006000000000004000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x20c60000006000000000004000005010070 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x20c60000006000000000004000705010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x20c60000006000000700004000005010000 .white)⟩]) (by decide) (.cons h3379 (.cons h3380 (.cons h3261 (.cons h3263 .nil))))

theorem step3382 (h3381 : Safe .white (position 0x20c60000006000000000004007005010000 .black)) : Safe .white (position 0xc0c60000206000000000004007005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x20c60000006000000000004007005010000 .black)⟩]) (by decide) (.cons h3381 .nil)

theorem step3383 (h3382 : Safe .white (position 0xc0c60000206000000000004007005010000 .white)) : Safe .white (position 0xc0c60000206000000070004000005010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(1,1),none⟩,some (position 0xc0c60000206000000000004007005010000 .white)⟩]) (by decide) (.cons h3382 .nil)

theorem step3384 (h3383 : Safe .white (position 0xc0c60000206000000070004000005010000 .black)) : Safe .white (position 0x2000000000000000000000000000c0c60000006000000070004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc0c60000206000000070004000005010000 .black)⟩]) (by decide) (.cons h3383 .nil)

theorem step3385 (h3382 : Safe .white (position 0xc0c60000206000000000004007005010000 .white)) : Safe .white (position 0xc0c60000206000007000004000005010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0xc0c60000206000000000004007005010000 .white)⟩]) (by decide) (.cons h3382 .nil)

theorem step3386 (h3385 : Safe .white (position 0xc0c60000206000007000004000005010000 .black)) : Safe .white (position 0x2000000000000000000000000000c0c60000006000007000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc0c60000206000007000004000005010000 .black)⟩]) (by decide) (.cons h3385 .nil)

theorem step3387  : Safe .white (position 0x20c60000000000000000004000705010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3388  : Safe .white (position 0x20c60000000000000000004007005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3389 (h3387 : Safe .white (position 0x20c60000000000000000004000705010000 .white)) (h3388 : Safe .white (position 0x20c60000000000000000004007005010000 .white)) (h3269 : Safe .white (position 0x20c60000000000000700004000005010000 .white)) (h3264 : Safe .white (position 0x20c60000007000000000004000005010000 .white)) : Safe .white (position 0x20c60000000000000070004000005010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0x20c60000000000000000004000705010000 .white)⟩, ⟨⟨(0,2),(1,1),none⟩,some (position 0x20c60000000000000000004007005010000 .white)⟩, ⟨⟨(0,2),(1,2),none⟩,some (position 0x20c60000000000000700004000005010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0x20c60000007000000000004000005010000 .white)⟩]) (by decide) (.cons h3387 (.cons h3388 (.cons h3269 (.cons h3264 .nil))))

theorem step3390 (h3389 : Safe .white (position 0x20c60000000000000070004000005010000 .black)) : Safe .white (position 0xc0c60000200000000070004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x20c60000000000000070004000005010000 .black)⟩]) (by decide) (.cons h3389 .nil)

theorem step3391 (h3390 : Safe .white (position 0xc0c60000200000000070004000005010000 .white)) : Safe .white (position 0xc0c60000207000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0xc0c60000200000000070004000005010000 .white)⟩]) (by decide) (.cons h3390 .nil)

theorem step3392 (h3391 : Safe .white (position 0xc0c60000207000000000004000005010000 .black)) : Safe .white (position 0x2000000000000000000000000000c0c60000007000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc0c60000207000000000004000005010000 .black)⟩]) (by decide) (.cons h3391 .nil)

theorem step3393  : Safe .white (position 0xc60000006000002000004000705010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3394  : Safe .white (position 0xc60000007000002000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3395 (h3393 : Safe .white (position 0xc60000006000002000004000705010000 .white)) (h3394 : Safe .white (position 0xc60000007000002000004000005010000 .white)) : Safe .white (position 0xc60000006000002070004000005010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0xc60000006000002000004000705010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0xc60000007000002000004000005010000 .white)⟩]) (by decide) (.cons h3393 (.cons h3394 .nil))

theorem step3396 (h3395 : Safe .white (position 0xc60000006000002070004000005010000 .black)) : Safe .white (position 0xc60000206000000070004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,2),none⟩,some (position 0xc60000006000002070004000005010000 .black)⟩]) (by decide) (.cons h3395 .nil)

theorem step3397 (h3396 : Safe .white (position 0xc60000206000000070004000005010000 .white)) : Safe .white (position 0xc60000276000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(1,3),(0,2),none⟩,some (position 0xc60000206000000070004000005010000 .white)⟩]) (by decide) (.cons h3396 .nil)

theorem step3398 (h3397 : Safe .white (position 0xc60000276000000000004000005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60000c76000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0xc60000276000000000004000005010000 .black)⟩]) (by decide) (.cons h3397 .nil)

theorem step3399 (h3384 : Safe .white (position 0x2000000000000000000000000000c0c60000006000000070004000005010000 .white)) (h3386 : Safe .white (position 0x2000000000000000000000000000c0c60000006000007000004000005010000 .white)) (h3392 : Safe .white (position 0x2000000000000000000000000000c0c60000007000000000004000005010000 .white)) (h3398 : Safe .white (position 0x200000000000000000000000000000c60000c76000000000004000005010000 .white)) : Safe .white (position 0x2000000000000000000000000000c0c60000076000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(1,3),(0,2),none⟩,some (position 0x2000000000000000000000000000c0c60000006000000070004000005010000 .white)⟩, ⟨⟨(1,3),(2,2),none⟩,some (position 0x2000000000000000000000000000c0c60000006000007000004000005010000 .white)⟩, ⟨⟨(1,3),(0,3),none⟩,some (position 0x2000000000000000000000000000c0c60000007000000000004000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x200000000000000000000000000000c60000c76000000000004000005010000 .white)⟩]) (by decide) (.cons h3384 (.cons h3386 (.cons h3392 (.cons h3398 .nil))))

theorem step3400 (h3399 : Safe .white (position 0x2000000000000000000000000000c0c60000076000000000004000005010000 .black)) : Safe .white (position 0x2000000000000000000000040000c0c60000076000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x2000000000000000000000000000c0c60000076000000000004000005010000 .black)⟩]) (by decide) (.cons h3399 .nil)

theorem step3401  : Safe .white (position 0x40000c0260000006000000000000007005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3402  : Safe .white (position 0x40000c0260000006000000000000070005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3403  : Safe .white (position 0x40000c0260000006000000700000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3404  : Safe .white (position 0x40000c0260000006000070000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3405  : Safe .white (position 0x40000c0260000706000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3406  : Safe .white (position 0x40000c0260007006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3407 (h3401 : Safe .white (position 0x40000c0260000006000000000000007005010000 .white)) (h3402 : Safe .white (position 0x40000c0260000006000000000000070005010000 .white)) (h3403 : Safe .white (position 0x40000c0260000006000000700000000005010000 .white)) (h3404 : Safe .white (position 0x40000c0260000006000070000000000005010000 .white)) (h3405 : Safe .white (position 0x40000c0260000706000000000000000005010000 .white)) (h3406 : Safe .white (position 0x40000c0260007006000000000000000005010000 .white)) : Safe .white (position 0x40000c0260000006000007000000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x40000c0260000006000000000000007005010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x40000c0260000006000000000000070005010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x40000c0260000006000000700000000005010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x40000c0260000006000070000000000005010000 .white)⟩, ⟨⟨(2,2),(2,3),none⟩,some (position 0x40000c0260000706000000000000000005010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0x40000c0260007006000000000000000005010000 .white)⟩]) (by decide) (.cons h3401 (.cons h3402 (.cons h3403 (.cons h3404 (.cons h3405 (.cons h3406 .nil))))))

theorem step3408 (h3407 : Safe .white (position 0x40000c0260000006000007000000000005010000 .black)) : Safe .white (position 0x2000000000000000000040000c0c60000006000007000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,7),(0,4),none⟩,some (position 0x40000c0260000006000007000000000005010000 .black)⟩]) (by decide) (.cons h3407 .nil)

theorem step3409  : Safe .white (position 0x40000c0260070006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3410  : Safe .white (position 0x40000c0260700006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3411  : Safe .white (position 0x4000000060070c06000002000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3412  : Safe .white (position 0x4000000060700c06000002000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3413 (h3411 : Safe .white (position 0x4000000060070c06000002000000000005010000 .white)) (h3412 : Safe .white (position 0x4000000060700c06000002000000000005010000 .white)) : Safe .white (position 0x4000000060000c06000702000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(4,3),none⟩,some (position 0x4000000060070c06000002000000000005010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x4000000060700c06000002000000000005010000 .white)⟩]) (by decide) (.cons h3411 (.cons h3412 .nil))

theorem step3414 (h3413 : Safe .white (position 0x4000000060000c06000702000000000005010000 .black)) : Safe .white (position 0x4000000260000c06000700000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,2),none⟩,some (position 0x4000000060000c06000702000000000005010000 .black)⟩]) (by decide) (.cons h3413 .nil)

theorem step3415 (h3404 : Safe .white (position 0x40000c0260000006000070000000000005010000 .white)) (h3406 : Safe .white (position 0x40000c0260007006000000000000000005010000 .white)) (h3409 : Safe .white (position 0x40000c0260070006000000000000000005010000 .white)) (h3410 : Safe .white (position 0x40000c0260700006000000000000000005010000 .white)) (h3414 : Safe .white (position 0x4000000260000c06000700000000000005010000 .white)) : Safe .white (position 0x40000c0260000006000700000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,2),(3,2),none⟩,some (position 0x40000c0260000006000070000000000005010000 .white)⟩, ⟨⟨(4,2),(3,3),none⟩,some (position 0x40000c0260007006000000000000000005010000 .white)⟩, ⟨⟨(4,2),(4,3),none⟩,some (position 0x40000c0260070006000000000000000005010000 .white)⟩, ⟨⟨(4,2),(5,3),none⟩,some (position 0x40000c0260700006000000000000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000260000c06000700000000000005010000 .white)⟩]) (by decide) (.cons h3404 (.cons h3406 (.cons h3409 (.cons h3410 (.cons h3414 .nil)))))

theorem step3416 (h3415 : Safe .white (position 0x40000c0260000006000700000000000005010000 .black)) : Safe .white (position 0x2000000000000000000040000c0c60000006000700000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,7),(0,4),none⟩,some (position 0x40000c0260000006000700000000000005010000 .black)⟩]) (by decide) (.cons h3415 .nil)

theorem step3417  : Safe .white (position 0x40007c0260000006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3418 (h3403 : Safe .white (position 0x40000c0260000006000000700000000005010000 .white)) (h3404 : Safe .white (position 0x40000c0260000006000070000000000005010000 .white)) (h3406 : Safe .white (position 0x40000c0260007006000000000000000005010000 .white)) (h3417 : Safe .white (position 0x40007c0260000006000000000000000005010000 .white)) : Safe .white (position 0x40000c0260000706000000000000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,3),(1,2),none⟩,some (position 0x40000c0260000006000000700000000005010000 .white)⟩, ⟨⟨(2,3),(3,2),none⟩,some (position 0x40000c0260000006000070000000000005010000 .white)⟩, ⟨⟨(2,3),(3,3),none⟩,some (position 0x40000c0260007006000000000000000005010000 .white)⟩, ⟨⟨(2,3),(3,4),none⟩,some (position 0x40007c0260000006000000000000000005010000 .white)⟩]) (by decide) (.cons h3403 (.cons h3404 (.cons h3406 (.cons h3417 .nil))))

theorem step3419 (h3418 : Safe .white (position 0x40000c0260000706000000000000000005010000 .black)) : Safe .white (position 0x2000000000000000000040000c0c60000706000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,7),(0,4),none⟩,some (position 0x40000c0260000706000000000000000005010000 .black)⟩]) (by decide) (.cons h3418 .nil)

theorem step3420  : Safe .white (position 0x40000c0260000006000700000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3421  : Safe .white (position 0x40070c0260000006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3422  : Safe .white (position 0x40700c0260000006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3423  : Safe .white (position 0x260007c06000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3424  : Safe .white (position 0x260700c06000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3425  : Safe .white (position 0x26007000600000c000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,2),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3426 (h3302 : Safe .white (position 0x260000c06000700000004000005010000 .white)) (h3423 : Safe .white (position 0x260007c06000000000004000005010000 .white)) (h3424 : Safe .white (position 0x260700c06000000000004000005010000 .white)) (h3425 : Safe .white (position 0x26007000600000c000004000005010000 .white)) : Safe .white (position 0x260070c06000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(4,2),none⟩,some (position 0x260000c06000700000004000005010000 .white)⟩, ⟨⟨(4,3),(3,3),none⟩,some (position 0x260007c06000000000004000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x260700c06000000000004000005010000 .white)⟩, ⟨⟨(2,3),(2,2),none⟩,some (position 0x26007000600000c000004000005010000 .white)⟩]) (by decide) (.cons h3302 (.cons h3423 (.cons h3424 (.cons h3425 .nil))))

theorem step3427 (h3426 : Safe .white (position 0x260070c06000000000004000005010000 .black)) : Safe .white (position 0x4000000260070c06000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x260070c06000000000004000005010000 .black)⟩]) (by decide) (.cons h3426 .nil)

theorem step3428 (h3404 : Safe .white (position 0x40000c0260000006000070000000000005010000 .white)) (h3420 : Safe .white (position 0x40000c0260000006000700000000000005010000 .white)) (h3406 : Safe .white (position 0x40000c0260007006000000000000000005010000 .white)) (h3410 : Safe .white (position 0x40000c0260700006000000000000000005010000 .white)) (h3417 : Safe .white (position 0x40007c0260000006000000000000000005010000 .white)) (h3421 : Safe .white (position 0x40070c0260000006000000000000000005010000 .white)) (h3422 : Safe .white (position 0x40700c0260000006000000000000000005010000 .white)) (h3427 : Safe .white (position 0x4000000260070c06000000000000000005010000 .white)) : Safe .white (position 0x40000c0260070006000000000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,3),(3,2),none⟩,some (position 0x40000c0260000006000070000000000005010000 .white)⟩, ⟨⟨(4,3),(4,2),none⟩,some (position 0x40000c0260000006000700000000000005010000 .white)⟩, ⟨⟨(4,3),(3,3),none⟩,some (position 0x40000c0260007006000000000000000005010000 .white)⟩, ⟨⟨(4,3),(5,3),none⟩,some (position 0x40000c0260700006000000000000000005010000 .white)⟩, ⟨⟨(4,3),(3,4),none⟩,some (position 0x40007c0260000006000000000000000005010000 .white)⟩, ⟨⟨(4,3),(4,4),none⟩,some (position 0x40070c0260000006000000000000000005010000 .white)⟩, ⟨⟨(4,3),(5,4),none⟩,some (position 0x40700c0260000006000000000000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000000260070c06000000000000000005010000 .white)⟩]) (by decide) (.cons h3404 (.cons h3420 (.cons h3406 (.cons h3410 (.cons h3417 (.cons h3421 (.cons h3422 (.cons h3427 .nil))))))))

theorem step3429 (h3428 : Safe .white (position 0x40000c0260070006000000000000000005010000 .black)) : Safe .white (position 0x2000000000000000000040000c0c60070006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,7),(0,4),none⟩,some (position 0x40000c0260070006000000000000000005010000 .black)⟩]) (by decide) (.cons h3428 .nil)

theorem step3430  : Safe .white (position 0x700040000c0260000006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3431  : Safe .white (position 0x7000040000c0260000006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3432  : Safe .white (position 0x70000040000c0260000006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3433 (h3406 : Safe .white (position 0x40000c0260007006000000000000000005010000 .white)) (h3409 : Safe .white (position 0x40000c0260070006000000000000000005010000 .white)) (h3410 : Safe .white (position 0x40000c0260700006000000000000000005010000 .white)) (h3417 : Safe .white (position 0x40007c0260000006000000000000000005010000 .white)) (h3422 : Safe .white (position 0x40700c0260000006000000000000000005010000 .white)) (h3430 : Safe .white (position 0x700040000c0260000006000000000000000005010000 .white)) (h3431 : Safe .white (position 0x7000040000c0260000006000000000000000005010000 .white)) (h3432 : Safe .white (position 0x70000040000c0260000006000000000000000005010000 .white)) : Safe .white (position 0x40070c0260000006000000000000000005010000 .black) :=
  node_sound (es := [⟨⟨(4,4),(3,3),none⟩,some (position 0x40000c0260007006000000000000000005010000 .white)⟩, ⟨⟨(4,4),(4,3),none⟩,some (position 0x40000c0260070006000000000000000005010000 .white)⟩, ⟨⟨(4,4),(5,3),none⟩,some (position 0x40000c0260700006000000000000000005010000 .white)⟩, ⟨⟨(4,4),(3,4),none⟩,some (position 0x40007c0260000006000000000000000005010000 .white)⟩, ⟨⟨(4,4),(5,4),none⟩,some (position 0x40700c0260000006000000000000000005010000 .white)⟩, ⟨⟨(4,4),(3,5),none⟩,some (position 0x700040000c0260000006000000000000000005010000 .white)⟩, ⟨⟨(4,4),(4,5),none⟩,some (position 0x7000040000c0260000006000000000000000005010000 .white)⟩, ⟨⟨(4,4),(5,5),none⟩,some (position 0x70000040000c0260000006000000000000000005010000 .white)⟩]) (by decide) (.cons h3406 (.cons h3409 (.cons h3410 (.cons h3417 (.cons h3422 (.cons h3430 (.cons h3431 (.cons h3432 .nil))))))))

theorem step3434 (h3433 : Safe .white (position 0x40070c0260000006000000000000000005010000 .black)) : Safe .white (position 0x2000000000000000000040070c0c60000006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,7),(0,4),none⟩,some (position 0x40070c0260000006000000000000000005010000 .black)⟩]) (by decide) (.cons h3433 .nil)

theorem step3435 (h3408 : Safe .white (position 0x2000000000000000000040000c0c60000006000007000000000005010000 .white)) (h3416 : Safe .white (position 0x2000000000000000000040000c0c60000006000700000000000005010000 .white)) (h3419 : Safe .white (position 0x2000000000000000000040000c0c60000706000000000000000005010000 .white)) (h3429 : Safe .white (position 0x2000000000000000000040000c0c60070006000000000000000005010000 .white)) (h3434 : Safe .white (position 0x2000000000000000000040070c0c60000006000000000000000005010000 .white)) : Safe .white (position 0x2000000000000000000040000c0c60007006000000000000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(2,2),none⟩,some (position 0x2000000000000000000040000c0c60000006000007000000000005010000 .white)⟩, ⟨⟨(3,3),(4,2),none⟩,some (position 0x2000000000000000000040000c0c60000006000700000000000005010000 .white)⟩, ⟨⟨(3,3),(2,3),none⟩,some (position 0x2000000000000000000040000c0c60000706000000000000000005010000 .white)⟩, ⟨⟨(3,3),(4,3),none⟩,some (position 0x2000000000000000000040000c0c60070006000000000000000005010000 .white)⟩, ⟨⟨(3,3),(4,4),none⟩,some (position 0x2000000000000000000040070c0c60000006000000000000000005010000 .white)⟩]) (by decide) (.cons h3408 (.cons h3416 (.cons h3419 (.cons h3429 (.cons h3434 .nil)))))

theorem step3436 (h3435 : Safe .white (position 0x2000000000000000000040000c0c60007006000000000000000005010000 .black)) : Safe .white (position 0x2000000000000000000000040000c0c60007006000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,7),none⟩,some (position 0x2000000000000000000040000c0c60007006000000000000000005010000 .black)⟩]) (by decide) (.cons h3435 .nil)

theorem step3437  : Safe .white (position 0x200c60000406000000000000000005010070 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3438  : Safe .white (position 0x200c60000406000000000000007005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3439 (h3437 : Safe .white (position 0x200c60000406000000000000000005010070 .white)) (h3438 : Safe .white (position 0x200c60000406000000000000007005010000 .white)) : Safe .white (position 0x200c60000406000000000000000005010007 .black) :=
  node_sound (es := [⟨⟨(0,0),(1,0),none⟩,some (position 0x200c60000406000000000000000005010070 .white)⟩, ⟨⟨(0,0),(1,1),none⟩,some (position 0x200c60000406000000000000007005010000 .white)⟩]) (by decide) (.cons h3437 (.cons h3438 .nil))

theorem step3440 (h3439 : Safe .white (position 0x200c60000406000000000000000005010007 .black)) : Safe .white (position 0x200000000000000000000000000000c60000406000000000000000005010007 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,4),none⟩,some (position 0x200c60000406000000000000000005010007 .black)⟩]) (by decide) (.cons h3439 .nil)

theorem step3441  : Safe .white (position 0x200c60000406000000000000000005010007 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3442  : Safe .white (position 0x200c60000406000000000000000005010700 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3443  : Safe .white (position 0x200c60000406000000000000070005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3444 (h3441 : Safe .white (position 0x200c60000406000000000000000005010007 .white)) (h3442 : Safe .white (position 0x200c60000406000000000000000005010700 .white)) (h3438 : Safe .white (position 0x200c60000406000000000000007005010000 .white)) (h3443 : Safe .white (position 0x200c60000406000000000000070005010000 .white)) : Safe .white (position 0x200c60000406000000000000000005010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,0),none⟩,some (position 0x200c60000406000000000000000005010007 .white)⟩, ⟨⟨(1,0),(2,0),none⟩,some (position 0x200c60000406000000000000000005010700 .white)⟩, ⟨⟨(1,0),(1,1),none⟩,some (position 0x200c60000406000000000000007005010000 .white)⟩, ⟨⟨(1,0),(2,1),none⟩,some (position 0x200c60000406000000000000070005010000 .white)⟩]) (by decide) (.cons h3441 (.cons h3442 (.cons h3438 (.cons h3443 .nil))))

theorem step3445 (h3444 : Safe .white (position 0x200c60000406000000000000000005010070 .black)) : Safe .white (position 0x200000000000000000000000000000c60000406000000000000000005010070 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,4),none⟩,some (position 0x200c60000406000000000000000005010070 .black)⟩]) (by decide) (.cons h3444 .nil)

theorem step3446  : Safe .white (position 0x200000c60000406000000000000000005010070 .white) :=
  node_sound (es := [⟨⟨(6,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3447  : Safe .white (position 0x200000c60000406000000000000007005010000 .white) :=
  node_sound (es := [⟨⟨(6,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3448  : Safe .white (position 0x200000c60000406000000000000070005010000 .white) :=
  node_sound (es := [⟨⟨(6,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3449 (h3446 : Safe .white (position 0x200000c60000406000000000000000005010070 .white)) (h3447 : Safe .white (position 0x200000c60000406000000000000007005010000 .white)) (h3448 : Safe .white (position 0x200000c60000406000000000000070005010000 .white)) : Safe .white (position 0x200000c60000406000000000000000005010700 .black) :=
  node_sound (es := [⟨⟨(2,0),(1,0),none⟩,some (position 0x200000c60000406000000000000000005010070 .white)⟩, ⟨⟨(2,0),(1,1),none⟩,some (position 0x200000c60000406000000000000007005010000 .white)⟩, ⟨⟨(2,0),(2,1),none⟩,some (position 0x200000c60000406000000000000070005010000 .white)⟩]) (by decide) (.cons h3446 (.cons h3447 (.cons h3448 .nil)))

theorem step3450 (h3449 : Safe .white (position 0x200000c60000406000000000000000005010700 .black)) : Safe .white (position 0x200000000000000000000000000000c60000406000000000000000005010700 .white) :=
  node_sound (es := [⟨⟨(6,7),(6,4),none⟩,some (position 0x200000c60000406000000000000000005010700 .black)⟩]) (by decide) (.cons h3449 .nil)

theorem step3451  : Safe .white (position 0x200c60000406000007000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3452 (h3437 : Safe .white (position 0x200c60000406000000000000000005010070 .white)) (h3442 : Safe .white (position 0x200c60000406000000000000000005010700 .white)) (h3438 : Safe .white (position 0x200c60000406000000000000007005010000 .white)) (h3451 : Safe .white (position 0x200c60000406000007000000000005010000 .white)) : Safe .white (position 0x200c60000406000000000000070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x200c60000406000000000000000005010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x200c60000406000000000000000005010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x200c60000406000000000000007005010000 .white)⟩, ⟨⟨(2,1),(2,2),none⟩,some (position 0x200c60000406000007000000000005010000 .white)⟩]) (by decide) (.cons h3437 (.cons h3442 (.cons h3438 (.cons h3451 .nil))))

theorem step3453 (h3452 : Safe .white (position 0x200c60000406000000000000070005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60000406000000000000070005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,4),none⟩,some (position 0x200c60000406000000000000070005010000 .black)⟩]) (by decide) (.cons h3452 .nil)

theorem step3454  : Safe .white (position 0x200c60000407000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3455  : Safe .white (position 0x200c60000476000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3456 (h3438 : Safe .white (position 0x200c60000406000000000000007005010000 .white)) (h3454 : Safe .white (position 0x200c60000407000000000000000005010000 .white)) (h3455 : Safe .white (position 0x200c60000476000000000000000005010000 .white)) : Safe .white (position 0x200c60000406000000070000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(1,1),none⟩,some (position 0x200c60000406000000000000007005010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0x200c60000407000000000000000005010000 .white)⟩, ⟨⟨(0,2),(1,3),none⟩,some (position 0x200c60000476000000000000000005010000 .white)⟩]) (by decide) (.cons h3438 (.cons h3454 (.cons h3455 .nil)))

theorem step3457 (h3456 : Safe .white (position 0x200c60000406000000070000000005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60000406000000070000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,4),none⟩,some (position 0x200c60000406000000070000000005010000 .black)⟩]) (by decide) (.cons h3456 .nil)

theorem step3458 (h3438 : Safe .white (position 0x200c60000406000000000000007005010000 .white)) (h3443 : Safe .white (position 0x200c60000406000000000000070005010000 .white)) (h3455 : Safe .white (position 0x200c60000476000000000000000005010000 .white)) : Safe .white (position 0x200c60000406000007000000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x200c60000406000000000000007005010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x200c60000406000000000000070005010000 .white)⟩, ⟨⟨(2,2),(1,3),none⟩,some (position 0x200c60000476000000000000000005010000 .white)⟩]) (by decide) (.cons h3438 (.cons h3443 (.cons h3455 .nil)))

theorem step3459 (h3458 : Safe .white (position 0x200c60000406000007000000000005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60000406000007000000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,4),none⟩,some (position 0x200c60000406000007000000000005010000 .black)⟩]) (by decide) (.cons h3458 .nil)

theorem step3460 (h3440 : Safe .white (position 0x200000000000000000000000000000c60000406000000000000000005010007 .white)) (h3445 : Safe .white (position 0x200000000000000000000000000000c60000406000000000000000005010070 .white)) (h3450 : Safe .white (position 0x200000000000000000000000000000c60000406000000000000000005010700 .white)) (h3453 : Safe .white (position 0x200000000000000000000000000000c60000406000000000000070005010000 .white)) (h3457 : Safe .white (position 0x200000000000000000000000000000c60000406000000070000000005010000 .white)) (h3459 : Safe .white (position 0x200000000000000000000000000000c60000406000007000000000005010000 .white)) : Safe .white (position 0x200000000000000000000000000000c60000406000000000000007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x200000000000000000000000000000c60000406000000000000000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x200000000000000000000000000000c60000406000000000000000005010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x200000000000000000000000000000c60000406000000000000000005010700 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x200000000000000000000000000000c60000406000000000000070005010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x200000000000000000000000000000c60000406000000070000000005010000 .white)⟩, ⟨⟨(1,1),(2,2),none⟩,some (position 0x200000000000000000000000000000c60000406000007000000000005010000 .white)⟩]) (by decide) (.cons h3440 (.cons h3445 (.cons h3450 (.cons h3453 (.cons h3457 (.cons h3459 .nil))))))

theorem step3461 (h3460 : Safe .white (position 0x200000000000000000000000000000c60000406000000000000007005010000 .black)) : Safe .white (position 0x200000000000000000000000000000c60000c06000000000004007005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,some (position 0x200000000000000000000000000000c60000406000000000000007005010000 .black)⟩]) (by decide) (.cons h3460 .nil)

theorem step3462  : Safe .white (position 0x2c60000006000000000004000005010007 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3463  : Safe .white (position 0x2c60000006000000000004000005010700 .white) :=
  node_sound (es := [⟨⟨(1,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

end ChessBareStrategy
