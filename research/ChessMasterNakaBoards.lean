import ChessMasterReplay

namespace ChessMasterNaka
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

abbrev p0 := initial.pos
abbrev g0 := initial
def p1 := ChessDefenseAdvance.packed 0x9ba78ab9cccccccc000000000000000000060000000000006660666635412453 .black true true true true (some (4,2))
def p2 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0ccc000000000000c00000060000000000006660666635412453 .white true true true true (some (3,5))
def p3 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0ccc000000000000600000000000000000006660666635412453 .black true true true true none
def p4 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000800000000000000000006660666635412453 .white true true true true none
def p5 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000800000000000000005006660666635412403 .black true true true true none
def p6 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000800000000000005006660666635412403 .white true true true true none
def p7 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000800000060000005006660660635412403 .black true true true true (some (1,2))
def p8 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000080000005006660660635412403 .white true true true true none
def p9 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000080000005006660660635412430 .black true true false true none
def p10 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000080000000000000000000000005006660660635412430 .white true true false true none
def p11 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000080000000000000006000000005006660060635412430 .black true true false true (some (3,2))
def p12 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0ccc000000000000000000006000000005006660060635412430 .white true true false true none
def p13 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0ccc000000000000000000006400000005006660060635012430 .black true true false true none
def p14 := ChessDefenseAdvance.packed 0x90a78ab9cccc0ccc00b000000000000000006400000005006660060635012430 .white true true false true none
def p15 := ChessDefenseAdvance.packed 0x90a78ab9cccc0ccc00b000000000000000006400005005006660060630012430 .black true true false true none
def p16 := ChessDefenseAdvance.packed 0x90a78ab9ccc00ccc00bc00000000000000006400005005006660060630012430 .white true true false true none
def p17 := ChessDefenseAdvance.packed 0x90a78ab9ccc00ccc00bc00000000000000006400005005006660060601302430 .black false true false true none
def p18 := ChessDefenseAdvance.packed 0x90078ab9ccca0ccc00bc00000000000000006400005005006660060601302430 .white false true false true none
def p19 := ChessDefenseAdvance.packed 0x90078ab9ccca0ccc00bc00000005000000006400000005006660060601302430 .black false true false true none
def p20 := ChessDefenseAdvance.packed 0x7908ab9ccca0ccc00bc00000005000000006400000005006660060601302430 .white false false false false none
def p21 := ChessDefenseAdvance.packed 0x7908ab9ccca0ccc00bc00000005000000006400000005006660060601032430 .black false false false false none
def p22 := ChessDefenseAdvance.packed 0x7908ab9ccca00cc00bc000000050c0000006400000005006660060601032430 .white false false false false (some (2,5))
def p23 := ChessDefenseAdvance.packed 0x7908ab9ccca00cc00bc000000056c0000000400000005006660060601032430 .black false false false false none
def p24 := ChessDefenseAdvance.packed 0x7908ab9ccca00cc00b000000005cc0000000400000005006660060601032430 .white false false false false none
def p25 := ChessDefenseAdvance.packed 0x7908ab9ccca00cc00b0000000055c0000000400000000006660060601032430 .black false false false false none
def p26 := ChessDefenseAdvance.packed 0x79080b9ccca00cc00ba000000055c0000000400000000006660060601032430 .white false false false false none
def p27 := ChessDefenseAdvance.packed 0x79080b9cc5a00cc00ba000000005c0000000400000000006660060601032430 .black false false false false none
def p28 := ChessDefenseAdvance.packed 0x9080b9cc7a00cc00ba000000005c0000000400000000006660060601032430 .white false false false false none
def p29 := ChessDefenseAdvance.packed 0x9080b9cc7a00cc00b3000000005c0000000400000000006660060601002430 .black false false false false none
def p30 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc00b7000000005c0000000400000000006660060601002430 .white false false false false none
def p31 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0057000000000c0000000400000000006660060601002430 .black false false false false none
def p32 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0070000000000c0000000400000000006660060601002430 .white false false false false none
def p33 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0070000000000c0000000400002000006660060601000430 .black false false false false none
def p34 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000070c0000000400002000006660060601000430 .white false false false false none
def p35 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000070c0000000400020000006660060601000430 .black false false false false none
def p36 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0000007400020000006660060601000430 .white false false false false none
def p37 := ChessDefenseAdvance.packed 0x9080b9cc0a00cc0000000000000c0000007400020000006660064601000030 .black false false false false none
def g12 : Game := ⟨p12,1,[p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g24 : Game := ⟨p24,0,[p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g29 : Game := ⟨p29,0,[p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g30 : Game := ⟨p30,0,[p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g31 : Game := ⟨p31,0,[p30,p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g32 : Game := ⟨p32,0,[p31,p30,p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g34 : Game := ⟨p34,2,[p33,p32,p31,p30,p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g36 : Game := ⟨p36,4,[p35,p34,p33,p32,p31,p30,p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g37 : Game := ⟨p37,5,[p36,p35,p34,p33,p32,p31,p30,p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
end ChessMasterNaka
