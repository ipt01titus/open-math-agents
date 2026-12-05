import ChessMasterReplay

namespace ChessMasterGrischuk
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
def p7 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000800000400000005006660666635012403 .black true true true true none
def p8 := ChessDefenseAdvance.packed 0x90a70ab9cccc0ccc00b000000000000800000400000005006660666635012403 .white true true true true none
def p9 := ChessDefenseAdvance.packed 0x90a70ab9cccc0ccc00b000000000000800000400000065006660066635012403 .black true true true true none
def p10 := ChessDefenseAdvance.packed 0x90a70ab9cccc00cc00b00c000000000800000400000065006660066635012403 .white true true true true none
def p11 := ChessDefenseAdvance.packed 0x90a70ab9cccc00cc00b00c000000000800000400000065006665066630012403 .black true true true true none
def p12 := ChessDefenseAdvance.packed 0x90a700b9cccc00cc00b00c0000a0000800000400000065006665066630012403 .white true true true true none
def p13 := ChessDefenseAdvance.packed 0x90a700b9cccc00cc00b00c0000a0000800000000000065406665066630012403 .black true true true true none
def p14 := ChessDefenseAdvance.packed 0x90a70009ccccb0cc00b00c0000a0000800000000000065406665066630012403 .white true true true true none
def p15 := ChessDefenseAdvance.packed 0x90a70009ccccb0cc00b00c0000a0000800000000000465406665066630012003 .black true true true true none
def p16 := ChessDefenseAdvance.packed 0x90a70009ccc0b0cc00bc0c0000a0000800000000000465406665066630012003 .white true true true true none
def p17 := ChessDefenseAdvance.packed 0x90a70009ccc0b0cc00bc0c0000a0000800000000000465406665266630010003 .black true true true true none
def p18 := ChessDefenseAdvance.packed 0x90070009cccab0cc00bc0c0000a0000800000000000465406665266630010003 .white true true true true none
def p19 := ChessDefenseAdvance.packed 0x90070009cccab0cc00bc0c0000a0000800000000600465400665266630010003 .black true true true true none
def p20 := ChessDefenseAdvance.packed 0x900700090ccab0ccc0bc0c0000a0000800000000600465400665266630010003 .white true true true true none
def p21 := ChessDefenseAdvance.packed 0x900700090ccab0ccc0bc0c0000a0000800000000600465400665266630003100 .black false true false true none
def p22 := ChessDefenseAdvance.packed 0x900700090cca00ccc0bc0c0000a00b0800000000600465400665266630003100 .white false true false true none
def p23 := ChessDefenseAdvance.packed 0x900700090cca00ccc0bc0c0000a00b0800000000600465400665266630003010 .black false true false true none
def p24 := ChessDefenseAdvance.packed 0x900700090cca00ccc0bc0c0000a0000800000000600465b00665266630003010 .white false true false true none
def p25 := ChessDefenseAdvance.packed 0x900700090cca00ccc0bc0c0000a0000800000000600465600665266030003010 .black false true false true none
def p26 := ChessDefenseAdvance.packed 0x900700090cca00ccc00c0c0000a0b00800000000600465600665266030003010 .white false true false true none
def p27 := ChessDefenseAdvance.packed 0x900700090cca00ccc00c0c0000a0b00800004000600065600665266030003010 .black false true false true none
def p28 := ChessDefenseAdvance.packed 0x900700090c0a00ccc0cc0c0000a0b00800004000600065600665266030003010 .white false true false true none
def p29 := ChessDefenseAdvance.packed 0x900700090c0a00ccc0cc0c0000a0b00806004000600065600065266030003010 .black false true false true (some (6,2))
def p30 := ChessDefenseAdvance.packed 0x90070009ac0a00ccc0cc0c000000b00806004000600065600065266030003010 .white false true false true none
def p31 := ChessDefenseAdvance.packed 0x90070009ac0a00ccc0cc0c000000500806004000600060600065266030003010 .black false true false true none
def p32 := ChessDefenseAdvance.packed 0x90070009ac0a00ccc0cc0c000000800006004000600060600065266030003010 .white false true false true none
def p33 := ChessDefenseAdvance.packed 0x90070009ac0a00ccc0cc0c000000800006000000600064600065266030003010 .black false true false true none
def p34 := ChessDefenseAdvance.packed 0x90070009ac0a00c0c0cc0c000000800c06000000600064600065266030003010 .white false true false true (some (0,5))
def p35 := ChessDefenseAdvance.packed 0x90070009ac0a00c0c0cc0c000000800c06000000600064600065266000033010 .black false true false true none
def p36 := ChessDefenseAdvance.packed 0x90070009ac0a80c0c0cc0c000000000c06000000600064600065266000033010 .white false true false true none
def p37 := ChessDefenseAdvance.packed 0x90070009ac0a80c0c0cc0c000000000c06500000600064600060266000033010 .black false true false true none
def p38 := ChessDefenseAdvance.packed 0x90070009ac0a80c0c0c00c00000c000c06500000600064600060266000033010 .white false true false true none
def p39 := ChessDefenseAdvance.packed 0x90070009ac0a80c0c0c00c00500c000c06000000600064600060266000033010 .black false true false true none
def p40 := ChessDefenseAdvance.packed 0x7900009ac0a80c0c0c00c00500c000c06000000600064600060266000033010 .white false false false false none
def p41 := ChessDefenseAdvance.packed 0x7900009ac0a80c0c0c00c00500c000c06600000600064600000266000033010 .black false false false false (some (5,2))
def p42 := ChessDefenseAdvance.packed 0x7900009ac0a80c0c0c00c005000000c06c00000600064600000266000033010 .white false false false false none
def p43 := ChessDefenseAdvance.packed 0x7900009ac0a80c0c0c00c005000000c06200000600064600000066000033010 .black false false false false none
def p44 := ChessDefenseAdvance.packed 0x7900009ac0a8000c0c00c00500000cc06200000600064600000066000033010 .white false false false false (some (1,5))
def p45 := ChessDefenseAdvance.packed 0x7900009a50a8000c0c00c00000000cc06200000600064600000066000033010 .black false false false false none
def p46 := ChessDefenseAdvance.packed 0x900009a70a8000c0c00c00000000cc06200000600064600000066000033010 .white false false false false none
def p47 := ChessDefenseAdvance.packed 0x900009a70a8000c0c00c00000000cc06200000600060600000466000033010 .black false false false false none
def p48 := ChessDefenseAdvance.packed 0x900009a70a8000c0c00c00000000c00620000c600060600000466000033010 .white false false false false none
def p49 := ChessDefenseAdvance.packed 0x900009a70a800020c00c00000000c00600000c600060600000466000033010 .black false false false false none
def p50 := ChessDefenseAdvance.packed 0x7900009a00a800020c00c00000000c00600000c600060600000466000033010 .white false false false false none
def p51 := ChessDefenseAdvance.packed 0x7900009a00a800020c00c00060000c00000000c600060600000466000033010 .black false false false false none
def p52 := ChessDefenseAdvance.packed 0x7900009a00a800020000c000c0000c00000000c600060600000466000033010 .white false false false false none
def p53 := ChessDefenseAdvance.packed 0x7900009a00a800020030c000c0000c00000000c600060600000466000003010 .black false false false false none
def p54 := ChessDefenseAdvance.packed 0x7000009a09a800020030c000c0000c00000000c600060600000466000003010 .white false false false false none
def p55 := ChessDefenseAdvance.packed 0x7000009a09a800020030c000c0000c00000000c600064600000066000003010 .black false false false false none
def p56 := ChessDefenseAdvance.packed 0x7a00009a090800020030c000c0000c00000000c600064600000066000003010 .white false false false false none
def p57 := ChessDefenseAdvance.packed 0x7a00009a090800023000c000c0000c00000000c600064600000066000003010 .black false false false false none
def p58 := ChessDefenseAdvance.packed 0x7000009aa90800023000c000c0000c00000000c600064600000066000003010 .white false false false false none
def p59 := ChessDefenseAdvance.packed 0x7000009aa90800020000c00030000c00000000c600064600000066000003010 .black false false false false none
def p60 := ChessDefenseAdvance.packed 0x7000009aa90800020000c00030000c000000000600064c00000066000003010 .white false false false false none
def p61 := ChessDefenseAdvance.packed 0x7000009aa90800020000c00030000c000000000600064c00000066003000010 .black false false false false none
def p62 := ChessDefenseAdvance.packed 0x7000009aa90800020000c00030000c0000000006000640000000c6003000010 .white false false false false none
def g12 : Game := ⟨p12,2,[p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g24 : Game := ⟨p24,0,[p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g36 : Game := ⟨p36,2,[p35,p34,p33,p32,p31,p30,p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g48 : Game := ⟨p48,0,[p47,p46,p45,p44,p43,p42,p41,p40,p39,p38,p37,p36,p35,p34,p33,p32,p31,p30,p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g60 : Game := ⟨p60,0,[p59,p58,p57,p56,p55,p54,p53,p52,p51,p50,p49,p48,p47,p46,p45,p44,p43,p42,p41,p40,p39,p38,p37,p36,p35,p34,p33,p32,p31,p30,p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g61 : Game := ⟨p61,1,[p60,p59,p58,p57,p56,p55,p54,p53,p52,p51,p50,p49,p48,p47,p46,p45,p44,p43,p42,p41,p40,p39,p38,p37,p36,p35,p34,p33,p32,p31,p30,p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
def g62 : Game := ⟨p62,0,[p61,p60,p59,p58,p57,p56,p55,p54,p53,p52,p51,p50,p49,p48,p47,p46,p45,p44,p43,p42,p41,p40,p39,p38,p37,p36,p35,p34,p33,p32,p31,p30,p29,p28,p27,p26,p25,p24,p23,p22,p21,p20,p19,p18,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0]⟩
end ChessMasterGrischuk
