import ChessMasterReplay

namespace ChessMasterFries
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

abbrev p0 := initial.pos
abbrev g0 := initial
def p1 := ChessDefenseAdvance.packed 0x9ba78ab9cccccccc000000000000000000060000000000006660666635412453 .black true true true true (some (4,2))
def p2 := ChessDefenseAdvance.packed 0x9ba78ab9ccccc0cc00000c000000000000060000000000006660666635412453 .white true true true true none
def p3 := ChessDefenseAdvance.packed 0x9ba78ab9ccccc0cc00000c000000000000060000000005006660666635412403 .black true true true true none
def p4 := ChessDefenseAdvance.packed 0x9ba78ab9cccc00cc00000c000000c00000060000000005006660666635412403 .white true true true true (some (3,5))
def p5 := ChessDefenseAdvance.packed 0x9ba78ab9cccc00cc00000c000000600000000000000005006660666635412403 .black true true true true none
def p6 := ChessDefenseAdvance.packed 0x9ba78ab9cccc00cc000000000000c00000000000000005006660666635412403 .white true true true true none
def p7 := ChessDefenseAdvance.packed 0x9ba78ab9cccc00cc000000000000c00000006000000005006660066635412403 .black true true true true (some (3,2))
def p8 := ChessDefenseAdvance.packed 0x9ba78a09cccc00cc00000b000000c00000006000000005006660066635412403 .white true true true true none
def p9 := ChessDefenseAdvance.packed 0x9ba78a09cccc00cc00000b000000c00000406000000005006660066635412003 .black true true true true none
def p10 := ChessDefenseAdvance.packed 0x9ba78a09cccc00c000000b0c0000c00000406000000005006660066635412003 .white true true true true none
def p11 := ChessDefenseAdvance.packed 0x9ba78a09cccc00c000000b0c0000c00000406000000005006665066630412003 .black true true true true none
def p12 := ChessDefenseAdvance.packed 0x90a78a09cccc00c000b00b0c0000c00000406000000005006665066630412003 .white true true true true none
def p13 := ChessDefenseAdvance.packed 0x90a78a09cccc00c000b00b0c0000c00000406000000005006665266630410003 .black true true true true none
def p14 := ChessDefenseAdvance.packed 0x90a78009cccc00c000b00b0c00a0c00000406000000005006665266630410003 .white true true true true none
def p15 := ChessDefenseAdvance.packed 0x90a78009cccc00c000b00b0c00a0c00000406000050005006660266630410003 .black true true true true none
def p16 := ChessDefenseAdvance.packed 0x90a78009cccc00c00ab00b0c0000c00000406000050005006660266630410003 .white true true true true none
def p17 := ChessDefenseAdvance.packed 0x90a78009cccc00c00ab00b0c0000c00060406000050005000660266630410003 .black true true true true (some (7,2))
def p18 := ChessDefenseAdvance.packed 0x90a780090ccc00c0cab00b0c0000c00060406000050005000660266630410003 .white true true true true none
def p19 := ChessDefenseAdvance.packed 0x90a780090ccc00c0cab00b0c6000c00000406000050005000660266630410003 .black true true true true none
def p20 := ChessDefenseAdvance.packed 0x90a78009accc00c0c0b00b0c6000c00000406000050005000660266630410003 .white true true true true none
def p21 := ChessDefenseAdvance.packed 0x90a78009accc00c0c0b00b0c6000c00000406000050045000660266630010003 .black true true true true none
def p22 := ChessDefenseAdvance.packed 0x90a780090ccc00c0c0b00b0c6000c000004060000500a5000660266630010003 .white true true true true none
def p23 := ChessDefenseAdvance.packed 0x90a780090ccc00c0c0b00b0c6000c00000406000050025000660066630010003 .black true true true true none
def p24 := ChessDefenseAdvance.packed 0x90a780090cc000c0c0bc0b0c6000c00000406000050025000660066630010003 .white true true true true none
def p25 := ChessDefenseAdvance.packed 0x90a780090cc000c0c0bc0b0c6000c00000406000050025060660066030010003 .black true true true true none
def p26 := ChessDefenseAdvance.packed 0x900780090cc000c0c0bcab0c6000c00000406000050025060660066030010003 .white true true true true none
def p27 := ChessDefenseAdvance.packed 0x900780090cc000c0c0bcab0c6000c00000406000000025060665066030010003 .black true true true true none
def p28 := ChessDefenseAdvance.packed 0x900780090cc000c0c0bc0b0c6000c00000a06000000025060665066030010003 .white true true true true none
def p29 := ChessDefenseAdvance.packed 0x900780090cc000c0c0bc0b0c6000c00000506000000025060660066030010003 .black true true true true none
def p30 := ChessDefenseAdvance.packed 0x900700090cc000c0c0bc0b8c6000c00000506000000025060660066030010003 .white true true true true none
def p31 := ChessDefenseAdvance.packed 0x900700090cc000c0c0bc0b8c6000c00000506000000025060660066030003100 .black false true false true none
def p32 := ChessDefenseAdvance.packed 0x79000090cc000c0c0bc0b8c6000c00000506000000025060660066030003100 .white false false false false none
def p33 := ChessDefenseAdvance.packed 0x79000090cc000c0c0bc0b8c6000c00006506000000025060060066030003100 .black false false false false (some (6,2))
def p34 := ChessDefenseAdvance.packed 0x70090090cc000c0c0bc0b8c6000c00006506000000025060060066030003100 .white false false false false none
def p35 := ChessDefenseAdvance.packed 0x70090090cc000c0c0bc0b8c6000c00006506000000025060060066003003100 .black false false false false none
def p36 := ChessDefenseAdvance.packed 0x70090090cc000c0c00c0b8c6000c000065b6000000025060060066003003100 .white false false false false none
def p37 := ChessDefenseAdvance.packed 0x70090090cc000c0c00c0b8c6600c000005b6000000025060060066003003100 .black false false false false none
def p38 := ChessDefenseAdvance.packed 0x70090090cc000c0000c0b8c6c00c000005b6000000025060060066003003100 .white false false false false none
def p39 := ChessDefenseAdvance.packed 0x70090090cc000c0000c0b8c6c00c000000b6000500025060060066003003100 .black false false false false none
def p40 := ChessDefenseAdvance.packed 0x70090090c0000c000cc0b8c6c00c000000b6000500025060060066003003100 .white false false false false none
def p41 := ChessDefenseAdvance.packed 0x70090090c0000c000cc0b8c6c00c000000b6000506025060000066003003100 .black false false false false none
def p42 := ChessDefenseAdvance.packed 0x70090090c0000c000cc0b8c6c00c0000000600050602b060000066003003100 .white false false false false none
def p43 := ChessDefenseAdvance.packed 0x70090090c0000c000cc0b8c6c00c00000006000506026060000060003003100 .black false false false false none
def p44 := ChessDefenseAdvance.packed 0x70090090c0b00c000cc008c6c00c00000006000506026060000060003003100 .white false false false false none
def p45 := ChessDefenseAdvance.packed 0x70090090c0b00c000cc008c6c00c00000606000500026060000060003003100 .black false false false false none
def p46 := ChessDefenseAdvance.packed 0x70090090c0b00c000cc008c6000c0000c606000500026060000060003003100 .white false false false false none
def p47 := ChessDefenseAdvance.packed 0x70090090c0b00c000cc008c6000c00003606000500026060000060000003100 .black false false false false none
def p48 := ChessDefenseAdvance.packed 0x70090090c0000c000cc008c60b0c00003606000500026060000060000003100 .white false false false false none
def p49 := ChessDefenseAdvance.packed 0x70090090c0000c000cc008c60b0c00003606000500026060000060003000100 .black false false false false none
def p50 := ChessDefenseAdvance.packed 0x70000090c0090c000cc008c60b0c00003606000500026060000060003000100 .white false false false false none
def p51 := ChessDefenseAdvance.packed 0x70000090c0090c003cc008c60b0c00000606000500026060000060003000100 .black false false false false none
def p52 := ChessDefenseAdvance.packed 0x70000090c9000c003cc008c60b0c00000606000500026060000060003000100 .white false false false false none
def p53 := ChessDefenseAdvance.packed 0x70000090c9000c063cc008c00b0c00000606000500026060000060003000100 .black false false false false none
def p54 := ChessDefenseAdvance.packed 0x70009000c9000c063cc008c00b0c00000606000500026060000060003000100 .white false false false false none
def p55 := ChessDefenseAdvance.packed 0x70009000c9000c063cc008c00b0c00000606000000026060050060003000100 .black false false false false none
def p56 := ChessDefenseAdvance.packed 0x70009000c0009c063cc008c00b0c00000606000000026060050060003000100 .white false false false false none
def p57 := ChessDefenseAdvance.packed 0x70009000c0009c063cc008c00b0c00005606000000026060000060003000100 .black false false false false none
def p58 := ChessDefenseAdvance.packed 0x70009000c0000c063cc008c00b0c00005606000000029060000060003000100 .white false false false false none
def p59 := ChessDefenseAdvance.packed 0x70009000c0000c0635c008c00b0c00000606000000029060000060003000100 .black false false false false none
def p60 := ChessDefenseAdvance.packed 0x9000c7000c0635c008c00b0c00000606000000029060000060003000100 .white false false false false none
def p61 := ChessDefenseAdvance.packed 0x900037000c0605c008c00b0c00000606000000029060000060003000100 .black false false false false none
def p62 := ChessDefenseAdvance.packed 0x9000b7000c0605c008c0000c00000606000000029060000060003000100 .white false false false false none
def g5 : Game := ⟨p5,0,[p4,p3,p2,p1,p0]⟩
def g6 : Game := ⟨p6,0,[p5,p4,p3,p2,p1,p0]⟩
def g12 : Game := ⟨p12,2,[p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g24 : Game := ⟨p24,0,[p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g36 : Game := ⟨p36,3,[p35,p34,p33,p32,p31,p30,p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g48 : Game := ⟨p48,1,[p47,p46,p45,p44,p43,p42,p41,p40,p39,p38,p37,p36,p35,p34,p33,p32,p31,p30,p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g60 : Game := ⟨p60,1,[p59,p58,p57,p56,p55,p54,p53,p52,p51,p50,p49,p48,p47,p46,p45,p44,p43,p42,p41,p40,p39,p38,p37,p36,p35,p34,p33,p32,p31,p30,p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g61 : Game := ⟨p61,0,[p60,p59,p58,p57,p56,p55,p54,p53,p52,p51,p50,p49,p48,p47,p46,p45,p44,p43,p42,p41,p40,p39,p38,p37,p36,p35,p34,p33,p32,p31,p30,p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g62 : Game := ⟨p62,0,[p61,p60,p59,p58,p57,p56,p55,p54,p53,p52,p51,p50,p49,p48,p47,p46,p45,p44,p43,p42,p41,p40,p39,p38,p37,p36,p35,p34,p33,p32,p31,p30,p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
end ChessMasterFries
