import ChessMasterReplay

namespace ChessTalKristiansen
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private abbrev p0 := initial.pos
private abbrev g0 := initial
def p1 := ChessDefenseAdvance.packed 0x9ba78ab9cccccccc000000000000000000060000000000006660666635412453 .black true true true true (some (4,2))
def p2 := ChessDefenseAdvance.packed 0x9ba78ab9c0cccccc0c0000000000000000060000000000006660666635412453 .white true true true true none
def p3 := ChessDefenseAdvance.packed 0x9ba78ab9c0cccccc0c0000000000000000066000000000006660066635412453 .black true true true true (some (3,2))
def p4 := ChessDefenseAdvance.packed 0x9b078ab9cacccccc0c0000000000000000066000000000006660066635412453 .white true true true true none
def p5 := ChessDefenseAdvance.packed 0x9b078ab9cacccccc0c0000000000000000066000000005006660066635412403 .black true true true true none
def p6 := ChessDefenseAdvance.packed 0x9b078ab9cacc0ccc0c00c0000000000000066000000005006660066635412403 .white true true true true none
def p7 := ChessDefenseAdvance.packed 0x9b078ab9cacc0ccc0c00c0000400000000066000000005006660066635412003 .black true true true true none
def p8 := ChessDefenseAdvance.packed 0x9b078ab9cacc00cc0c00cc000400000000066000000005006660066635412003 .white true true true true none
def p9 := ChessDefenseAdvance.packed 0x9b078ab9cacc00cc0c00cc000400000000066000000005006660266635410003 .black true true true true none
def p10 := ChessDefenseAdvance.packed 0x9b078a09caccb0cc0c00cc000400000000066000000005006660266635410003 .white true true true true none
def p11 := ChessDefenseAdvance.packed 0x9b078a09caccb0cc0c00cc000400000000666000000005006600266635410003 .black true true true true (some (5,2))
def p12 := ChessDefenseAdvance.packed 0x9b078a09caccb00c0c00cc00040000c000666000000005006600266635410003 .white true true true true (some (1,5))
def p13 := ChessDefenseAdvance.packed 0x9b078a09caccb00c0c00cc00040000c000666000005005006600266630410003 .black true true true true none
def p14 := ChessDefenseAdvance.packed 0x90078a09caccb00c0cb0cc00040000c000666000005005006600266630410003 .white true true true true none
def p15 := ChessDefenseAdvance.packed 0x90078a09caccb00c0cb0cc00040000c000666000005045006600266630010003 .black true true true true none
def p16 := ChessDefenseAdvance.packed 0x90078a09cacc000c0cb0ccb0040000c000666000005045006600266630010003 .white true true true true none
def p17 := ChessDefenseAdvance.packed 0x90078a09cacc000c0cb0ccb0040000c000666000005045006600266601300003 .black false true false true none
def p18 := ChessDefenseAdvance.packed 0x7908a09cacc000c0cb0ccb0040000c000666000005045006600266601300003 .white false false false false none
def p19 := ChessDefenseAdvance.packed 0x7908a09cacc000c0cb0ccb0040000c000666000005045006600266601330000 .black false false false false none
def p20 := ChessDefenseAdvance.packed 0x7908a09cacc000c0cb0ccb004000000006660c0005045006600266601330000 .white false false false false none
def p21 := ChessDefenseAdvance.packed 0x7908a09cacc000c0cb0ccb004000000006660c0005040006605266601330000 .black false false false false none
def p22 := ChessDefenseAdvance.packed 0x7908a09cacc000c0cb0c0b004000c00006660c0005040006605266601330000 .white false false false false none
def p23 := ChessDefenseAdvance.packed 0x7908a09cacc000c0cb0c0b004000c00006660c0055040006600266601330000 .black false false false false none
def p24 := ChessDefenseAdvance.packed 0x7908009cacc00ac0cb0c0b004000c00006660c0055040006600266601330000 .white false false false false none
def p25 := ChessDefenseAdvance.packed 0x7908009cacc00ac0cb0c0b004060c00006060c0055040006600266601330000 .black false false false false none
def p26 := ChessDefenseAdvance.packed 0x7908009cacc00ac0cb0c0b00406000000606cc0055040006600266601330000 .white false false false false none
def p27 := ChessDefenseAdvance.packed 0x7908009cacc00ac0cb0c0b00406000000606cc0055000006604266601330000 .black false false false false none
def p28 := ChessDefenseAdvance.packed 0x7908009cacc00ac0c00c0b00406b00000606cc0055000006604266601330000 .white false false false false none
def p29 := ChessDefenseAdvance.packed 0x7908009cacc00ac0c00c0b00466b00000006cc0055000006604266601330000 .black false false false false none
def p30 := ChessDefenseAdvance.packed 0x7908009cacc00ac0c0000b0046cb00000006cc0055000006604266601330000 .white false false false false none
def p31 := ChessDefenseAdvance.packed 0x7908009cacc00ac060000b0040cb00000006cc0055000006604266601330000 .black false false false false none
def p32 := ChessDefenseAdvance.packed 0x79080090acc00ac0c0000b0040cb00000006cc0055000006604266601330000 .white false false false false none
def p33 := ChessDefenseAdvance.packed 0x79080090acc00ac0c0000b00405b00000006cc0050000006604266601330000 .black false false false false none
def p34 := ChessDefenseAdvance.packed 0x79080090acc00ac0c0000b00405b000000060c005000c006604266601330000 .white false false false false none
def p35 := ChessDefenseAdvance.packed 0x79080090acc00ac0c0000b00405b000000060c0050006006604260601330000 .black false false false false none
def p36 := ChessDefenseAdvance.packed 0x79080090acc00ac0c0000b004050000000060c005000b006604260601330000 .white false false false false none
def p37 := ChessDefenseAdvance.packed 0x79080090acc00ac0c0000b004050000002060c005000b006604060601330000 .black false false false false none
def p38 := ChessDefenseAdvance.packed 0x79080090acc00ac0c0000b004050000002060c005000000660b060601330000 .white false false false false none
def p39 := ChessDefenseAdvance.packed 0x79080090acc00ac0c0000b004050000002060c0050000006603060601300000 .black false false false false none
def p40 := ChessDefenseAdvance.packed 0x79080090acc00ac0c0000000405b000002060c0050000006603060601300000 .white false false false false none
def p41 := ChessDefenseAdvance.packed 0x79080090acc00ac0c0000000405b000200060c0050000006603060601300000 .black false false false false none
def p42 := ChessDefenseAdvance.packed 0x79080090a0c00ac0cc000000405b000200060c0050000006603060601300000 .white false false false false none
def p43 := ChessDefenseAdvance.packed 0x79080090a0c00ac05c000000400b000200060c0050000006603060601300000 .black false false false false none
def p44 := ChessDefenseAdvance.packed 0x79080090a0c00ac050000000c00b000200060c0050000006603060601300000 .white false false false false none
def p45 := ChessDefenseAdvance.packed 0x73080090a0c00ac050000000c00b000200060c0050000006603060601000000 .black false false false false none
def p46 := ChessDefenseAdvance.packed 0x78000090a0c00ac050000000c00b000200060c0050000006603060601000000 .white false false false false none
def p47 := ChessDefenseAdvance.packed 0x78000090a0c00ac050000000c00b000000260c0050000006603060601000000 .black false false false false none
def p48 := ChessDefenseAdvance.packed 0x70000090a0c00ac058000000c00b000000260c0050000006603060601000000 .white false false false false none
def p49 := ChessDefenseAdvance.packed 0x70000090a0c00ac058000000c00b000000260c0050000006630060601000000 .black false false false false none
def p50 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000280c0050000006630060601000000 .white false false false false none
def p51 := ChessDefenseAdvance.packed 0x70000090a0c00ac050200000c00b000000080c0050000006630060601000000 .black false false false false none
def p52 := ChessDefenseAdvance.packed 0x97a0c00ac050200000c00b000000080c0050000006630060601000000 .white false false false false none
def p53 := ChessDefenseAdvance.packed 0x97a0c00ac050000000c00b000000080c0250000006630060601000000 .black false false false false none
def p54 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000080c0250000006630060601000000 .white false false false false none
def p55 := ChessDefenseAdvance.packed 0x70000090a0c00ac050200000c00b000000080c0050000006630060601000000 .black false false false false none
def p56 := ChessDefenseAdvance.packed 0x97a0c00ac050200000c00b000000080c0050000006630060601000000 .white false false false false none
def p57 := ChessDefenseAdvance.packed 0x97a0c00ac050000000c20b000000080c0050000006630060601000000 .black false false false false none
def p58 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000080c0050000006630060601000000 .white false false false false none
def p59 := ChessDefenseAdvance.packed 0x70000090a0c00ac050200000c00b000000080c0050000006630060601000000 .black false false false false none
def p60 := ChessDefenseAdvance.packed 0x97a0c00ac050200000c00b000000080c0050000006630060601000000 .white false false false false none
def g8 : Game := ⟨p8,0,[p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g16 : Game := ⟨p16,4,[p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g24 : Game := ⟨p24,2,[p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g32 : Game := ⟨p32,0,[p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g40 : Game := ⟨p40,1,[p39, p38, p37, p36, p35, p34, p33, p32, p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g48 : Game := ⟨p48,2,[p47, p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36, p35, p34, p33, p32, p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g50 : Game := ⟨p50,0,[p49, p48, p47, p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36, p35, p34, p33, p32, p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g51 : Game := ⟨p51,1,[p50, p49, p48, p47, p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36, p35, p34, p33, p32, p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g52 : Game := ⟨p52,2,[p51, p50, p49, p48, p47, p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36, p35, p34, p33, p32, p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g53 : Game := ⟨p53,3,[p52, p51, p50, p49, p48, p47, p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36, p35, p34, p33, p32, p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g54 : Game := ⟨p54,4,[p53, p52, p51, p50, p49, p48, p47, p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36, p35, p34, p33, p32, p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g55 : Game := ⟨p55,5,[p54, p53, p52, p51, p50, p49, p48, p47, p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36, p35, p34, p33, p32, p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g56 : Game := ⟨p56,6,[p55, p54, p53, p52, p51, p50, p49, p48, p47, p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36, p35, p34, p33, p32, p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g57 : Game := ⟨p57,7,[p56, p55, p54, p53, p52, p51, p50, p49, p48, p47, p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36, p35, p34, p33, p32, p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g58 : Game := ⟨p58,8,[p57, p56, p55, p54, p53, p52, p51, p50, p49, p48, p47, p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36, p35, p34, p33, p32, p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g59 : Game := ⟨p59,9,[p58, p57, p56, p55, p54, p53, p52, p51, p50, p49, p48, p47, p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36, p35, p34, p33, p32, p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g60 : Game := ⟨p60,10,[p59, p58, p57, p56, p55, p54, p53, p52, p51, p50, p49, p48, p47, p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36, p35, p34, p33, p32, p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
end ChessTalKristiansen
