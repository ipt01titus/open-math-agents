import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step3224  : Safe .white (position 0x4000020c60000006000006000000000005010070 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3225  : Safe .white (position 0x4000020c60000006000006000000000705010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3226  : Safe .white (position 0x4000020c60000006000006000000007005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3227 (h3224 : Safe .white (position 0x4000020c60000006000006000000000005010070 .white)) (h3225 : Safe .white (position 0x4000020c60000006000006000000000705010000 .white)) (h3226 : Safe .white (position 0x4000020c60000006000006000000007005010000 .white)) : Safe .white (position 0x4000020c60000006000006000000000005010007 .black) :=
  node_sound (es := [⟨⟨(0,0),(1,0),none⟩,some (position 0x4000020c60000006000006000000000005010070 .white)⟩, ⟨⟨(0,0),(0,1),none⟩,some (position 0x4000020c60000006000006000000000705010000 .white)⟩, ⟨⟨(0,0),(1,1),none⟩,some (position 0x4000020c60000006000006000000007005010000 .white)⟩]) (by decide) (.cons h3224 (.cons h3225 (.cons h3226 .nil)))

theorem step3228 (h3227 : Safe .white (position 0x4000020c60000006000006000000000005010007 .black)) : Safe .white (position 0x40000c0c60000206000006000000000005010007 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x4000020c60000006000006000000000005010007 .black)⟩]) (by decide) (.cons h3227 .nil)

theorem step3229  : Safe .white (position 0x4000020c60000006000006000000000005010007 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3230  : Safe .white (position 0x4000020c60000006000006000000000005010700 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3231  : Safe .white (position 0x4000020c60000006000006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3232 (h3229 : Safe .white (position 0x4000020c60000006000006000000000005010007 .white)) (h3230 : Safe .white (position 0x4000020c60000006000006000000000005010700 .white)) (h3225 : Safe .white (position 0x4000020c60000006000006000000000705010000 .white)) (h3226 : Safe .white (position 0x4000020c60000006000006000000007005010000 .white)) (h3231 : Safe .white (position 0x4000020c60000006000006000000070005010000 .white)) : Safe .white (position 0x4000020c60000006000006000000000005010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,0),none⟩,some (position 0x4000020c60000006000006000000000005010007 .white)⟩, ⟨⟨(1,0),(2,0),none⟩,some (position 0x4000020c60000006000006000000000005010700 .white)⟩, ⟨⟨(1,0),(0,1),none⟩,some (position 0x4000020c60000006000006000000000705010000 .white)⟩, ⟨⟨(1,0),(1,1),none⟩,some (position 0x4000020c60000006000006000000007005010000 .white)⟩, ⟨⟨(1,0),(2,1),none⟩,some (position 0x4000020c60000006000006000000070005010000 .white)⟩]) (by decide) (.cons h3229 (.cons h3230 (.cons h3225 (.cons h3226 (.cons h3231 .nil)))))

theorem step3233 (h3232 : Safe .white (position 0x4000020c60000006000006000000000005010070 .black)) : Safe .white (position 0x40000c0c60000206000006000000000005010070 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x4000020c60000006000006000000000005010070 .black)⟩]) (by decide) (.cons h3232 .nil)

theorem step3234 (h3224 : Safe .white (position 0x4000020c60000006000006000000000005010070 .white)) (h3226 : Safe .white (position 0x4000020c60000006000006000000007005010000 .white)) (h3231 : Safe .white (position 0x4000020c60000006000006000000070005010000 .white)) : Safe .white (position 0x4000020c60000006000006000000000005010700 .black) :=
  node_sound (es := [⟨⟨(2,0),(1,0),none⟩,some (position 0x4000020c60000006000006000000000005010070 .white)⟩, ⟨⟨(2,0),(1,1),none⟩,some (position 0x4000020c60000006000006000000007005010000 .white)⟩, ⟨⟨(2,0),(2,1),none⟩,some (position 0x4000020c60000006000006000000070005010000 .white)⟩]) (by decide) (.cons h3224 (.cons h3226 (.cons h3231 .nil)))

theorem step3235 (h3234 : Safe .white (position 0x4000020c60000006000006000000000005010700 .black)) : Safe .white (position 0x40000c0c60000206000006000000000005010700 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x4000020c60000006000006000000000005010700 .black)⟩]) (by decide) (.cons h3234 .nil)

theorem step3236  : Safe .white (position 0x4000020c60000006000006700000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3237  : Safe .white (position 0x4000020c60000006000076000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3238 (h3224 : Safe .white (position 0x4000020c60000006000006000000000005010070 .white)) (h3230 : Safe .white (position 0x4000020c60000006000006000000000005010700 .white)) (h3226 : Safe .white (position 0x4000020c60000006000006000000007005010000 .white)) (h3236 : Safe .white (position 0x4000020c60000006000006700000000005010000 .white)) (h3237 : Safe .white (position 0x4000020c60000006000076000000000005010000 .white)) : Safe .white (position 0x4000020c60000006000006000000070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x4000020c60000006000006000000000005010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x4000020c60000006000006000000000005010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x4000020c60000006000006000000007005010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x4000020c60000006000006700000000005010000 .white)⟩, ⟨⟨(2,1),(3,2),none⟩,some (position 0x4000020c60000006000076000000000005010000 .white)⟩]) (by decide) (.cons h3224 (.cons h3230 (.cons h3226 (.cons h3236 (.cons h3237 .nil)))))

theorem step3239 (h3238 : Safe .white (position 0x4000020c60000006000006000000070005010000 .black)) : Safe .white (position 0x40000c0c60000206000006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x4000020c60000006000006000000070005010000 .black)⟩]) (by decide) (.cons h3238 .nil)

theorem step3240  : Safe .white (position 0x4000020c60000007000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3241 (h3225 : Safe .white (position 0x4000020c60000006000006000000000705010000 .white)) (h3226 : Safe .white (position 0x4000020c60000006000006000000007005010000 .white)) (h3236 : Safe .white (position 0x4000020c60000006000006700000000005010000 .white)) (h3240 : Safe .white (position 0x4000020c60000007000006000000000005010000 .white)) : Safe .white (position 0x4000020c60000006000006070000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0x4000020c60000006000006000000000705010000 .white)⟩, ⟨⟨(0,2),(1,1),none⟩,some (position 0x4000020c60000006000006000000007005010000 .white)⟩, ⟨⟨(0,2),(1,2),none⟩,some (position 0x4000020c60000006000006700000000005010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0x4000020c60000007000006000000000005010000 .white)⟩]) (by decide) (.cons h3225 (.cons h3226 (.cons h3236 (.cons h3240 .nil))))

theorem step3242 (h3241 : Safe .white (position 0x4000020c60000006000006070000000005010000 .black)) : Safe .white (position 0x40000c0c60000206000006070000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x4000020c60000006000006070000000005010000 .black)⟩]) (by decide) (.cons h3241 .nil)

theorem step3243 (h3228 : Safe .white (position 0x40000c0c60000206000006000000000005010007 .white)) (h3233 : Safe .white (position 0x40000c0c60000206000006000000000005010070 .white)) (h3235 : Safe .white (position 0x40000c0c60000206000006000000000005010700 .white)) (h3239 : Safe .white (position 0x40000c0c60000206000006000000070005010000 .white)) (h3242 : Safe .white (position 0x40000c0c60000206000006070000000005010000 .white)) : Safe .white (position 0x40000c0c60000206000006000000007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x40000c0c60000206000006000000000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x40000c0c60000206000006000000000005010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x40000c0c60000206000006000000000005010700 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x40000c0c60000206000006000000070005010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x40000c0c60000206000006070000000005010000 .white)⟩]) (by decide) (.cons h3228 (.cons h3233 (.cons h3235 (.cons h3239 (.cons h3242 .nil)))))

theorem step3244 (h3243 : Safe .white (position 0x40000c0c60000206000006000000007005010000 .black)) : Safe .white (position 0x2000000000000000000000040000c0c60000006000006000000007005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0x40000c0c60000206000006000000007005010000 .black)⟩]) (by decide) (.cons h3243 .nil)

theorem step3245 (h3229 : Safe .white (position 0x4000020c60000006000006000000000005010007 .white)) (h3224 : Safe .white (position 0x4000020c60000006000006000000000005010070 .white)) (h3230 : Safe .white (position 0x4000020c60000006000006000000000005010700 .white)) (h3225 : Safe .white (position 0x4000020c60000006000006000000000705010000 .white)) (h3231 : Safe .white (position 0x4000020c60000006000006000000070005010000 .white)) (h3236 : Safe .white (position 0x4000020c60000006000006700000000005010000 .white)) : Safe .white (position 0x4000020c60000006000006000000007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x4000020c60000006000006000000000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x4000020c60000006000006000000000005010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x4000020c60000006000006000000000005010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x4000020c60000006000006000000000705010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x4000020c60000006000006000000070005010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x4000020c60000006000006700000000005010000 .white)⟩]) (by decide) (.cons h3229 (.cons h3224 (.cons h3230 (.cons h3225 (.cons h3231 (.cons h3236 .nil))))))

theorem step3246 (h3245 : Safe .white (position 0x4000020c60000006000006000000007005010000 .black)) : Safe .white (position 0x40000c0c60000206000006000000007005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x4000020c60000006000006000000007005010000 .black)⟩]) (by decide) (.cons h3245 .nil)

theorem step3247 (h3233 : Safe .white (position 0x40000c0c60000206000006000000000005010070 .white)) (h3235 : Safe .white (position 0x40000c0c60000206000006000000000005010700 .white)) (h3246 : Safe .white (position 0x40000c0c60000206000006000000007005010000 .white)) : Safe .white (position 0x40000c0c60000206000006000000070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x40000c0c60000206000006000000000005010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x40000c0c60000206000006000000000005010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x40000c0c60000206000006000000007005010000 .white)⟩]) (by decide) (.cons h3233 (.cons h3235 (.cons h3246 .nil)))

theorem step3248 (h3247 : Safe .white (position 0x40000c0c60000206000006000000070005010000 .black)) : Safe .white (position 0x2000000000000000000000040000c0c60000006000006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0x40000c0c60000206000006000000070005010000 .black)⟩]) (by decide) (.cons h3247 .nil)

theorem step3249 (h3246 : Safe .white (position 0x40000c0c60000206000006000000007005010000 .white)) : Safe .white (position 0x40000c0c60000206000006070000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(1,1),none⟩,some (position 0x40000c0c60000206000006000000007005010000 .white)⟩]) (by decide) (.cons h3246 .nil)

theorem step3250 (h3249 : Safe .white (position 0x40000c0c60000206000006070000000005010000 .black)) : Safe .white (position 0x2000000000000000000000040000c0c60000006000006070000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0x40000c0c60000206000006070000000005010000 .black)⟩]) (by decide) (.cons h3249 .nil)

theorem step3251  : Safe .white (position 0x4000020c60000006000000000000000005010007 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3252  : Safe .white (position 0x4000020c60000006000000000000000005010070 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3253  : Safe .white (position 0x4000020c60000006000000000000000705010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3254  : Safe .white (position 0x4000020c60000006000000700000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3255 (h3251 : Safe .white (position 0x4000020c60000006000000000000000005010007 .white)) (h3252 : Safe .white (position 0x4000020c60000006000000000000000005010070 .white)) (h3253 : Safe .white (position 0x4000020c60000006000000000000000705010000 .white)) (h3254 : Safe .white (position 0x4000020c60000006000000700000000005010000 .white)) : Safe .white (position 0x4000020c60000006000000000000007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x4000020c60000006000000000000000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x4000020c60000006000000000000000005010070 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x4000020c60000006000000000000000705010000 .white)⟩, ⟨⟨(1,1),(1,2),none⟩,some (position 0x4000020c60000006000000700000000005010000 .white)⟩]) (by decide) (.cons h3251 (.cons h3252 (.cons h3253 (.cons h3254 .nil))))

theorem step3256 (h3255 : Safe .white (position 0x4000020c60000006000000000000007005010000 .black)) : Safe .white (position 0x40002c0c60000006000000000000007005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x4000020c60000006000000000000007005010000 .black)⟩]) (by decide) (.cons h3255 .nil)

theorem step3257  : Safe .white (position 0x4000020c60000006000000000000007005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3258  : Safe .white (position 0x4000020c60000006000070000000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3259 (h3252 : Safe .white (position 0x4000020c60000006000000000000000005010070 .white)) (h3257 : Safe .white (position 0x4000020c60000006000000000000007005010000 .white)) (h3254 : Safe .white (position 0x4000020c60000006000000700000000005010000 .white)) (h3258 : Safe .white (position 0x4000020c60000006000070000000000005010000 .white)) : Safe .white (position 0x4000020c60000006000000000000070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x4000020c60000006000000000000000005010070 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x4000020c60000006000000000000007005010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x4000020c60000006000000700000000005010000 .white)⟩, ⟨⟨(2,1),(3,2),none⟩,some (position 0x4000020c60000006000070000000000005010000 .white)⟩]) (by decide) (.cons h3252 (.cons h3257 (.cons h3254 (.cons h3258 .nil))))

theorem step3260 (h3259 : Safe .white (position 0x4000020c60000006000000000000070005010000 .black)) : Safe .white (position 0x40002c0c60000006000000000000070005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x4000020c60000006000000000000070005010000 .black)⟩]) (by decide) (.cons h3259 .nil)

theorem step3261  : Safe .white (position 0x20c60000006000000000004000705010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3262  : Safe .white (position 0x20c60000006000000000004007005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3263  : Safe .white (position 0x20c60000006000000700004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3264  : Safe .white (position 0x20c60000007000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3265 (h3261 : Safe .white (position 0x20c60000006000000000004000705010000 .white)) (h3262 : Safe .white (position 0x20c60000006000000000004007005010000 .white)) (h3263 : Safe .white (position 0x20c60000006000000700004000005010000 .white)) (h3264 : Safe .white (position 0x20c60000007000000000004000005010000 .white)) : Safe .white (position 0x20c60000006000000070004000005010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0x20c60000006000000000004000705010000 .white)⟩, ⟨⟨(0,2),(1,1),none⟩,some (position 0x20c60000006000000000004007005010000 .white)⟩, ⟨⟨(0,2),(1,2),none⟩,some (position 0x20c60000006000000700004000005010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0x20c60000007000000000004000005010000 .white)⟩]) (by decide) (.cons h3261 (.cons h3262 (.cons h3263 (.cons h3264 .nil))))

theorem step3266 (h3265 : Safe .white (position 0x20c60000006000000070004000005010000 .black)) : Safe .white (position 0x2c0c60000006000000070004000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x20c60000006000000070004000005010000 .black)⟩]) (by decide) (.cons h3265 .nil)

theorem step3267 (h3262 : Safe .white (position 0x20c60000006000000000004007005010000 .white)) (h3263 : Safe .white (position 0x20c60000006000000700004000005010000 .white)) : Safe .white (position 0x20c60000006000007000004000005010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x20c60000006000000000004007005010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x20c60000006000000700004000005010000 .white)⟩]) (by decide) (.cons h3262 (.cons h3263 .nil))

theorem step3268 (h3267 : Safe .white (position 0x20c60000006000007000004000005010000 .black)) : Safe .white (position 0x2c0c60000006000007000004000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x20c60000006000007000004000005010000 .black)⟩]) (by decide) (.cons h3267 .nil)

theorem step3269  : Safe .white (position 0x20c60000000000000700004000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3270 (h3269 : Safe .white (position 0x20c60000000000000700004000005010000 .white)) : Safe .white (position 0x20c60000007000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(1,2),none⟩,some (position 0x20c60000000000000700004000005010000 .white)⟩]) (by decide) (.cons h3269 .nil)

theorem step3271 (h3270 : Safe .white (position 0x20c60000007000000000004000005010000 .black)) : Safe .white (position 0x2c0c60000007000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,4),none⟩,some (position 0x20c60000007000000000004000005010000 .black)⟩]) (by decide) (.cons h3270 .nil)

theorem step3272  : Safe .white (position 0x260000c06000000070004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3273  : Safe .white (position 0x260000c06000000700004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3274  : Safe .white (position 0x760000c06000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3275 (h3272 : Safe .white (position 0x260000c06000000070004000005010000 .white)) (h3273 : Safe .white (position 0x260000c06000000700004000005010000 .white)) (h3274 : Safe .white (position 0x760000c06000000000004000005010000 .white)) : Safe .white (position 0x260000c76000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(1,3),(0,2),none⟩,some (position 0x260000c06000000070004000005010000 .white)⟩, ⟨⟨(1,3),(1,2),none⟩,some (position 0x260000c06000000700004000005010000 .white)⟩, ⟨⟨(1,3),(0,4),none⟩,some (position 0x760000c06000000000004000005010000 .white)⟩]) (by decide) (.cons h3272 (.cons h3273 (.cons h3274 .nil)))

theorem step3276 (h3275 : Safe .white (position 0x260000c76000000000004000005010000 .black)) : Safe .white (position 0x200c60000c76000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,some (position 0x260000c76000000000004000005010000 .black)⟩]) (by decide) (.cons h3275 .nil)

theorem step3277 (h3266 : Safe .white (position 0x2c0c60000006000000070004000005010000 .white)) (h3268 : Safe .white (position 0x2c0c60000006000007000004000005010000 .white)) (h3271 : Safe .white (position 0x2c0c60000007000000000004000005010000 .white)) (h3276 : Safe .white (position 0x200c60000c76000000000004000005010000 .white)) : Safe .white (position 0x2c0c60000076000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(1,3),(0,2),none⟩,some (position 0x2c0c60000006000000070004000005010000 .white)⟩, ⟨⟨(1,3),(2,2),none⟩,some (position 0x2c0c60000006000007000004000005010000 .white)⟩, ⟨⟨(1,3),(0,3),none⟩,some (position 0x2c0c60000007000000000004000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x200c60000c76000000000004000005010000 .white)⟩]) (by decide) (.cons h3266 (.cons h3268 (.cons h3271 (.cons h3276 .nil))))

theorem step3278 (h3277 : Safe .white (position 0x2c0c60000076000000000004000005010000 .black)) : Safe .white (position 0x40002c0c60000076000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x2c0c60000076000000000004000005010000 .black)⟩]) (by decide) (.cons h3277 .nil)

theorem step3279  : Safe .white (position 0x4000000060000c26000000000000000005010007 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3280  : Safe .white (position 0x4000000060000c26000000000000000005010700 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3281  : Safe .white (position 0x4000000060000c26000000000000000705010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3282  : Safe .white (position 0x4000000060000c26000000000000070005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3283 (h3279 : Safe .white (position 0x4000000060000c26000000000000000005010007 .white)) (h3280 : Safe .white (position 0x4000000060000c26000000000000000005010700 .white)) (h3281 : Safe .white (position 0x4000000060000c26000000000000000705010000 .white)) (h3282 : Safe .white (position 0x4000000060000c26000000000000070005010000 .white)) : Safe .white (position 0x4000000060000c26000000000000007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x4000000060000c26000000000000000005010007 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x4000000060000c26000000000000000005010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x4000000060000c26000000000000000705010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x4000000060000c26000000000000070005010000 .white)⟩]) (by decide) (.cons h3279 (.cons h3280 (.cons h3281 (.cons h3282 .nil))))

theorem step3284 (h3283 : Safe .white (position 0x4000000060000c26000000000000007005010000 .black)) : Safe .white (position 0x4000000260000c06000000000000007005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,3),none⟩,some (position 0x4000000060000c26000000000000007005010000 .black)⟩]) (by decide) (.cons h3283 .nil)

theorem step3285  : Safe .white (position 0x260000c06000000000004000005010070 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3286  : Safe .white (position 0x260000c06000000000004000005010700 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3287  : Safe .white (position 0x260000c06000000000004007005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3288  : Safe .white (position 0x26000000600000c000004070005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,2),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3289 (h3285 : Safe .white (position 0x260000c06000000000004000005010070 .white)) (h3286 : Safe .white (position 0x260000c06000000000004000005010700 .white)) (h3287 : Safe .white (position 0x260000c06000000000004007005010000 .white)) (h3273 : Safe .white (position 0x260000c06000000700004000005010000 .white)) (h3288 : Safe .white (position 0x26000000600000c000004070005010000 .white)) : Safe .white (position 0x260000c06000000000004070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(1,0),none⟩,some (position 0x260000c06000000000004000005010070 .white)⟩, ⟨⟨(2,1),(2,0),none⟩,some (position 0x260000c06000000000004000005010700 .white)⟩, ⟨⟨(2,1),(1,1),none⟩,some (position 0x260000c06000000000004007005010000 .white)⟩, ⟨⟨(2,1),(1,2),none⟩,some (position 0x260000c06000000700004000005010000 .white)⟩, ⟨⟨(2,3),(2,2),none⟩,some (position 0x26000000600000c000004070005010000 .white)⟩]) (by decide) (.cons h3285 (.cons h3286 (.cons h3287 (.cons h3273 (.cons h3288 .nil)))))

theorem step3290 (h3289 : Safe .white (position 0x260000c06000000000004070005010000 .black)) : Safe .white (position 0x4000000260000c06000000000000070005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x260000c06000000000004070005010000 .black)⟩]) (by decide) (.cons h3289 .nil)

theorem step3291  : Safe .white (position 0x4000002060000c06000000000000000705010000 .white) :=
  node_sound (es := [⟨⟨(1,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3292  : Safe .white (position 0x4000002060000c06000000000000070005010000 .white) :=
  node_sound (es := [⟨⟨(1,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3293  : Safe .white (position 0x4000002060000c06000000070000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3294  : Safe .white (position 0x4000002060000c06000007000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3295 (h3291 : Safe .white (position 0x4000002060000c06000000000000000705010000 .white)) (h3292 : Safe .white (position 0x4000002060000c06000000000000070005010000 .white)) (h3293 : Safe .white (position 0x4000002060000c06000000070000000005010000 .white)) (h3294 : Safe .white (position 0x4000002060000c06000007000000000005010000 .white)) : Safe .white (position 0x4000002060000c06000000700000000005010000 .black) :=
  node_sound (es := [⟨⟨(1,2),(0,1),none⟩,some (position 0x4000002060000c06000000000000000705010000 .white)⟩, ⟨⟨(1,2),(2,1),none⟩,some (position 0x4000002060000c06000000000000070005010000 .white)⟩, ⟨⟨(1,2),(0,2),none⟩,some (position 0x4000002060000c06000000070000000005010000 .white)⟩, ⟨⟨(1,2),(2,2),none⟩,some (position 0x4000002060000c06000007000000000005010000 .white)⟩]) (by decide) (.cons h3291 (.cons h3292 (.cons h3293 (.cons h3294 .nil))))

theorem step3296 (h3295 : Safe .white (position 0x4000002060000c06000000700000000005010000 .black)) : Safe .white (position 0x4000000260000c06000000700000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,4),none⟩,some (position 0x4000002060000c06000000700000000005010000 .black)⟩]) (by decide) (.cons h3295 .nil)

theorem step3297  : Safe .white (position 0x4000200060000c06000000000000070005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3298  : Safe .white (position 0x4000200060000c06000007000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3299  : Safe .white (position 0x4000200060000c06000700000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3300 (h3297 : Safe .white (position 0x4000200060000c06000000000000070005010000 .white)) (h3298 : Safe .white (position 0x4000200060000c06000007000000000005010000 .white)) (h3299 : Safe .white (position 0x4000200060000c06000700000000000005010000 .white)) : Safe .white (position 0x4000200060000c06000070000000000005010000 .black) :=
  node_sound (es := [⟨⟨(3,2),(2,1),none⟩,some (position 0x4000200060000c06000000000000070005010000 .white)⟩, ⟨⟨(3,2),(2,2),none⟩,some (position 0x4000200060000c06000007000000000005010000 .white)⟩, ⟨⟨(3,2),(4,2),none⟩,some (position 0x4000200060000c06000700000000000005010000 .white)⟩]) (by decide) (.cons h3297 (.cons h3298 (.cons h3299 .nil)))

theorem step3301 (h3300 : Safe .white (position 0x4000200060000c06000070000000000005010000 .black)) : Safe .white (position 0x4000000260000c06000070000000000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(3,4),none⟩,some (position 0x4000200060000c06000070000000000005010000 .black)⟩]) (by decide) (.cons h3300 .nil)

theorem step3302  : Safe .white (position 0x260000c06000700000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3303  : Safe .white (position 0x260070c06000000000004000005010000 .white) :=
  node_sound (es := [⟨⟨(4,1),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3304  : Safe .white (position 0x26000700600000c000004000005010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,2),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3305 (h3302 : Safe .white (position 0x260000c06000700000004000005010000 .white)) (h3303 : Safe .white (position 0x260070c06000000000004000005010000 .white)) (h3304 : Safe .white (position 0x26000700600000c000004000005010000 .white)) : Safe .white (position 0x260007c06000000000004000005010000 .black) :=
  node_sound (es := [⟨⟨(3,3),(4,2),none⟩,some (position 0x260000c06000700000004000005010000 .white)⟩, ⟨⟨(3,3),(4,3),none⟩,some (position 0x260070c06000000000004000005010000 .white)⟩, ⟨⟨(2,3),(2,2),none⟩,some (position 0x26000700600000c000004000005010000 .white)⟩]) (by decide) (.cons h3302 (.cons h3303 (.cons h3304 .nil)))

theorem step3306 (h3305 : Safe .white (position 0x260007c06000000000004000005010000 .black)) : Safe .white (position 0x4000000260007c06000000000000000005010000 .white) :=
  node_sound (es := [⟨⟨(7,4),(4,1),none⟩,some (position 0x260007c06000000000004000005010000 .black)⟩]) (by decide) (.cons h3305 .nil)

theorem step3307 (h3284 : Safe .white (position 0x4000000260000c06000000000000007005010000 .white)) (h3290 : Safe .white (position 0x4000000260000c06000000000000070005010000 .white)) (h3296 : Safe .white (position 0x4000000260000c06000000700000000005010000 .white)) (h3301 : Safe .white (position 0x4000000260000c06000070000000000005010000 .white)) (h3306 : Safe .white (position 0x4000000260007c06000000000000000005010000 .white)) : Safe .white (position 0x4000000260000c06000007000000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x4000000260000c06000000000000007005010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x4000000260000c06000000000000070005010000 .white)⟩, ⟨⟨(2,2),(1,2),none⟩,some (position 0x4000000260000c06000000700000000005010000 .white)⟩, ⟨⟨(2,2),(3,2),none⟩,some (position 0x4000000260000c06000070000000000005010000 .white)⟩, ⟨⟨(2,2),(3,3),none⟩,some (position 0x4000000260007c06000000000000000005010000 .white)⟩]) (by decide) (.cons h3284 (.cons h3290 (.cons h3296 (.cons h3301 (.cons h3306 .nil)))))

theorem step3308 (h3307 : Safe .white (position 0x4000000260000c06000007000000000005010000 .black)) : Safe .white (position 0x4000200c60000c06000007000000000005010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(0,4),none⟩,some (position 0x4000000260000c06000007000000000005010000 .black)⟩]) (by decide) (.cons h3307 .nil)

theorem step3309 (h3256 : Safe .white (position 0x40002c0c60000006000000000000007005010000 .white)) (h3260 : Safe .white (position 0x40002c0c60000006000000000000070005010000 .white)) (h3278 : Safe .white (position 0x40002c0c60000076000000000000000005010000 .white)) (h3308 : Safe .white (position 0x4000200c60000c06000007000000000005010000 .white)) : Safe .white (position 0x40002c0c60000006000007000000000005010000 .black) :=
  node_sound (es := [⟨⟨(2,2),(1,1),none⟩,some (position 0x40002c0c60000006000000000000007005010000 .white)⟩, ⟨⟨(2,2),(2,1),none⟩,some (position 0x40002c0c60000006000000000000070005010000 .white)⟩, ⟨⟨(2,2),(1,3),none⟩,some (position 0x40002c0c60000076000000000000000005010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4000200c60000c06000007000000000005010000 .white)⟩]) (by decide) (.cons h3256 (.cons h3260 (.cons h3278 (.cons h3308 .nil))))

theorem step3310 (h3309 : Safe .white (position 0x40002c0c60000006000007000000000005010000 .black)) : Safe .white (position 0x2000000000000000000000040000c0c60000006000007000000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(3,4),none⟩,some (position 0x40002c0c60000006000007000000000005010000 .black)⟩]) (by decide) (.cons h3309 .nil)

theorem step3311  : Safe .white (position 0x4000020c60000000000006000000000705010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3312  : Safe .white (position 0x4000020c60000000000006000000007005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3313  : Safe .white (position 0x4000020c60000000000006700000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3314 (h3311 : Safe .white (position 0x4000020c60000000000006000000000705010000 .white)) (h3312 : Safe .white (position 0x4000020c60000000000006000000007005010000 .white)) (h3313 : Safe .white (position 0x4000020c60000000000006700000000005010000 .white)) (h3240 : Safe .white (position 0x4000020c60000007000006000000000005010000 .white)) : Safe .white (position 0x4000020c60000000000006070000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0x4000020c60000000000006000000000705010000 .white)⟩, ⟨⟨(0,2),(1,1),none⟩,some (position 0x4000020c60000000000006000000007005010000 .white)⟩, ⟨⟨(0,2),(1,2),none⟩,some (position 0x4000020c60000000000006700000000005010000 .white)⟩, ⟨⟨(0,2),(0,3),none⟩,some (position 0x4000020c60000007000006000000000005010000 .white)⟩]) (by decide) (.cons h3311 (.cons h3312 (.cons h3313 (.cons h3240 .nil))))

theorem step3315 (h3314 : Safe .white (position 0x4000020c60000000000006070000000005010000 .black)) : Safe .white (position 0x40000c0c60000200000006070000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(2,4),none⟩,some (position 0x4000020c60000000000006070000000005010000 .black)⟩]) (by decide) (.cons h3314 .nil)

theorem step3316 (h3315 : Safe .white (position 0x40000c0c60000200000006070000000005010000 .white)) : Safe .white (position 0x40000c0c60000207000006000000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,3),(0,2),none⟩,some (position 0x40000c0c60000200000006070000000005010000 .white)⟩]) (by decide) (.cons h3315 .nil)

theorem step3317 (h3316 : Safe .white (position 0x40000c0c60000207000006000000000005010000 .black)) : Safe .white (position 0x2000000000000000000000040000c0c60000007000006000000000005010000 .white) :=
  node_sound (es := [⟨⟨(6,7),(2,3),none⟩,some (position 0x40000c0c60000207000006000000000005010000 .black)⟩]) (by decide) (.cons h3316 .nil)

theorem step3318  : Safe .white (position 0x4000000c60000026000006000000000705010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3319  : Safe .white (position 0x40000000600000c6000006000000000005010007 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3320 (h3318 : Safe .white (position 0x4000000c60000026000006000000000705010000 .white)) (h3319 : Safe .white (position 0x40000000600000c6000006000000000005010007 .white)) : Safe .white (position 0x4000000c60000026000006000000000005010007 .black) :=
  node_sound (es := [⟨⟨(0,0),(0,1),none⟩,some (position 0x4000000c60000026000006000000000705010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000600000c6000006000000000005010007 .white)⟩]) (by decide) (.cons h3318 (.cons h3319 .nil))

theorem step3321 (h3320 : Safe .white (position 0x4000000c60000026000006000000000005010007 .black)) : Safe .white (position 0x4000000c60000206000006000000000005010007 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,3),none⟩,some (position 0x4000000c60000026000006000000000005010007 .black)⟩]) (by decide) (.cons h3320 .nil)

theorem step3322  : Safe .white (position 0x4000000c60000026000006000000000005010007 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3323  : Safe .white (position 0x4000000c60000026000006000000000005010700 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3324  : Safe .white (position 0x4000000c60000026000006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3325  : Safe .white (position 0x40000000600000c6000006000000000005010070 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3326 (h3322 : Safe .white (position 0x4000000c60000026000006000000000005010007 .white)) (h3323 : Safe .white (position 0x4000000c60000026000006000000000005010700 .white)) (h3318 : Safe .white (position 0x4000000c60000026000006000000000705010000 .white)) (h3324 : Safe .white (position 0x4000000c60000026000006000000070005010000 .white)) (h3325 : Safe .white (position 0x40000000600000c6000006000000000005010070 .white)) : Safe .white (position 0x4000000c60000026000006000000000005010070 .black) :=
  node_sound (es := [⟨⟨(1,0),(0,0),none⟩,some (position 0x4000000c60000026000006000000000005010007 .white)⟩, ⟨⟨(1,0),(2,0),none⟩,some (position 0x4000000c60000026000006000000000005010700 .white)⟩, ⟨⟨(1,0),(0,1),none⟩,some (position 0x4000000c60000026000006000000000705010000 .white)⟩, ⟨⟨(1,0),(2,1),none⟩,some (position 0x4000000c60000026000006000000070005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000600000c6000006000000000005010070 .white)⟩]) (by decide) (.cons h3322 (.cons h3323 (.cons h3318 (.cons h3324 (.cons h3325 .nil)))))

theorem step3327 (h3326 : Safe .white (position 0x4000000c60000026000006000000000005010070 .black)) : Safe .white (position 0x4000000c60000206000006000000000005010070 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,3),none⟩,some (position 0x4000000c60000026000006000000000005010070 .black)⟩]) (by decide) (.cons h3326 .nil)

theorem step3328  : Safe .white (position 0x40000000600000c6000006000000007005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3329 (h3322 : Safe .white (position 0x4000000c60000026000006000000000005010007 .white)) (h3323 : Safe .white (position 0x4000000c60000026000006000000000005010700 .white)) (h3318 : Safe .white (position 0x4000000c60000026000006000000000705010000 .white)) (h3324 : Safe .white (position 0x4000000c60000026000006000000070005010000 .white)) (h3328 : Safe .white (position 0x40000000600000c6000006000000007005010000 .white)) : Safe .white (position 0x4000000c60000026000006000000007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x4000000c60000026000006000000000005010007 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x4000000c60000026000006000000000005010700 .white)⟩, ⟨⟨(1,1),(0,1),none⟩,some (position 0x4000000c60000026000006000000000705010000 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x4000000c60000026000006000000070005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000600000c6000006000000007005010000 .white)⟩]) (by decide) (.cons h3322 (.cons h3323 (.cons h3318 (.cons h3324 (.cons h3328 .nil)))))

theorem step3330 (h3329 : Safe .white (position 0x4000000c60000026000006000000007005010000 .black)) : Safe .white (position 0x4000000c60000206000006000000007005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,3),none⟩,some (position 0x4000000c60000026000006000000007005010000 .black)⟩]) (by decide) (.cons h3329 .nil)

theorem step3331  : Safe .white (position 0x40000000600000c6000006070000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3332 (h3318 : Safe .white (position 0x4000000c60000026000006000000000705010000 .white)) (h3331 : Safe .white (position 0x40000000600000c6000006070000000005010000 .white)) : Safe .white (position 0x4000000c60000026000006070000000005010000 .black) :=
  node_sound (es := [⟨⟨(0,2),(0,1),none⟩,some (position 0x4000000c60000026000006000000000705010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000600000c6000006070000000005010000 .white)⟩]) (by decide) (.cons h3318 (.cons h3331 .nil))

theorem step3333 (h3332 : Safe .white (position 0x4000000c60000026000006070000000005010000 .black)) : Safe .white (position 0x4000000c60000206000006070000000005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,3),none⟩,some (position 0x4000000c60000026000006070000000005010000 .black)⟩]) (by decide) (.cons h3332 .nil)

theorem step3334 (h3321 : Safe .white (position 0x4000000c60000206000006000000000005010007 .white)) (h3327 : Safe .white (position 0x4000000c60000206000006000000000005010070 .white)) (h3330 : Safe .white (position 0x4000000c60000206000006000000007005010000 .white)) (h3333 : Safe .white (position 0x4000000c60000206000006070000000005010000 .white)) : Safe .white (position 0x4000000c60000206000006000000000705010000 .black) :=
  node_sound (es := [⟨⟨(0,1),(0,0),none⟩,some (position 0x4000000c60000206000006000000000005010007 .white)⟩, ⟨⟨(0,1),(1,0),none⟩,some (position 0x4000000c60000206000006000000000005010070 .white)⟩, ⟨⟨(0,1),(1,1),none⟩,some (position 0x4000000c60000206000006000000007005010000 .white)⟩, ⟨⟨(0,1),(0,2),none⟩,some (position 0x4000000c60000206000006070000000005010000 .white)⟩]) (by decide) (.cons h3321 (.cons h3327 (.cons h3330 (.cons h3333 .nil))))

theorem step3335 (h3334 : Safe .white (position 0x4000000c60000206000006000000000705010000 .black)) : Safe .white (position 0x4000200c60000c06000006000000000705010000 .white) :=
  node_sound (es := [⟨⟨(3,4),(2,3),none⟩,some (position 0x4000000c60000206000006000000000705010000 .black)⟩]) (by decide) (.cons h3334 .nil)

theorem step3336  : Safe .white (position 0x40000000600000c6000006000000000005010700 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3337 (h3324 : Safe .white (position 0x4000000c60000026000006000000070005010000 .white)) (h3336 : Safe .white (position 0x40000000600000c6000006000000000005010700 .white)) : Safe .white (position 0x4000000c60000026000006000000000005010700 .black) :=
  node_sound (es := [⟨⟨(2,0),(2,1),none⟩,some (position 0x4000000c60000026000006000000070005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000600000c6000006000000000005010700 .white)⟩]) (by decide) (.cons h3324 (.cons h3336 .nil))

theorem step3338 (h3337 : Safe .white (position 0x4000000c60000026000006000000000005010700 .black)) : Safe .white (position 0x4000000c60000206000006000000000005010700 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,3),none⟩,some (position 0x4000000c60000026000006000000000005010700 .black)⟩]) (by decide) (.cons h3337 .nil)

theorem step3339  : Safe .white (position 0x4000000c60000026000076000000000005010000 .white) :=
  node_sound (es := [⟨⟨(1,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3340  : Safe .white (position 0x40000000600000c6000006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(1,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step3341 (h3323 : Safe .white (position 0x4000000c60000026000006000000000005010700 .white)) (h3339 : Safe .white (position 0x4000000c60000026000076000000000005010000 .white)) (h3340 : Safe .white (position 0x40000000600000c6000006000000070005010000 .white)) : Safe .white (position 0x4000000c60000026000006000000070005010000 .black) :=
  node_sound (es := [⟨⟨(2,1),(2,0),none⟩,some (position 0x4000000c60000026000006000000000005010700 .white)⟩, ⟨⟨(2,1),(3,2),none⟩,some (position 0x4000000c60000026000076000000000005010000 .white)⟩, ⟨⟨(0,4),(1,3),none⟩,some (position 0x40000000600000c6000006000000070005010000 .white)⟩]) (by decide) (.cons h3323 (.cons h3339 (.cons h3340 .nil)))

theorem step3342 (h3341 : Safe .white (position 0x4000000c60000026000006000000070005010000 .black)) : Safe .white (position 0x4000000c60000206000006000000070005010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(1,3),none⟩,some (position 0x4000000c60000026000006000000070005010000 .black)⟩]) (by decide) (.cons h3341 .nil)

theorem step3343 (h3321 : Safe .white (position 0x4000000c60000206000006000000000005010007 .white)) (h3327 : Safe .white (position 0x4000000c60000206000006000000000005010070 .white)) (h3338 : Safe .white (position 0x4000000c60000206000006000000000005010700 .white)) (h3342 : Safe .white (position 0x4000000c60000206000006000000070005010000 .white)) (h3333 : Safe .white (position 0x4000000c60000206000006070000000005010000 .white)) : Safe .white (position 0x4000000c60000206000006000000007005010000 .black) :=
  node_sound (es := [⟨⟨(1,1),(0,0),none⟩,some (position 0x4000000c60000206000006000000000005010007 .white)⟩, ⟨⟨(1,1),(1,0),none⟩,some (position 0x4000000c60000206000006000000000005010070 .white)⟩, ⟨⟨(1,1),(2,0),none⟩,some (position 0x4000000c60000206000006000000000005010700 .white)⟩, ⟨⟨(1,1),(2,1),none⟩,some (position 0x4000000c60000206000006000000070005010000 .white)⟩, ⟨⟨(1,1),(0,2),none⟩,some (position 0x4000000c60000206000006070000000005010000 .white)⟩]) (by decide) (.cons h3321 (.cons h3327 (.cons h3338 (.cons h3342 (.cons h3333 .nil)))))

end ChessBareStrategy
