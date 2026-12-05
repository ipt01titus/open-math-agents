import ChessOrderProof
namespace ChessMasterMoveOrders
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessMasterOpening ChessMasterOpeningPolicy ChessMasterOpeningHistory ChessOrderProof
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
private def p0 := ChessDefenseAdvance.packed 0x9ba78ab9cccccccc000000000000000000060000000000006660666635412453 .black true true true true (some (4,2))
private def p1 := initial.pos
private def g1 : Game := ⟨p0,0,[]⟩
def path1 := ⟨(4,1),(4,3),none⟩ :: ([] : List Move)
private theorem h1 : Link path1 g1 := step start (by decide) (nextPos (by decide) (by decide))
private def p2 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0ccc000000000000c00000060000000000006660666635412453 .white true true true true (some (3,5))
private def g2 : Game := ⟨p2,0,[]⟩
def path2 := ⟨(3,6),(3,4),none⟩ :: path1
private theorem h2 : Link path2 g2 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p3 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0ccc000000000000600000000000000000006660666635412453 .black true true true true none
private def g3 : Game := ⟨p3,0,[]⟩
def path3 := ⟨(4,3),(3,4),none⟩ :: path2
private theorem h3 : Link path3 g3 := step h2 (by decide) (nextPos (by decide) (by decide))
private def p4 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000800000000000000000006660666635412453 .white true true true true none
private def g4 : Game := ⟨p4,0,[]⟩
def path4 := ⟨(3,7),(3,4),none⟩ :: path3
private theorem h4 : Link path4 g4 := step h3 (by decide) (nextPos (by decide) (by decide))
private def p5 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000800000000000000005006660666635412403 .black true true true true none
private def g5 : Game := ⟨p5,1,[p4]⟩
def path5 := ⟨(1,0),(2,2),none⟩ :: path4
private theorem h5 : Link path5 g5 := step h4 (by decide) (nextPos (by decide) (by decide))
private def p6 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0cc0000000000000800c00000000000005006660666635412403 .white true true true true (some (0,5))
private def g6 : Game := ⟨p6,0,[]⟩
def path6 := ⟨(0,6),(0,4),none⟩ :: path5
private theorem h6 : Link path6 g6 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p7 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0cc0000000000000500c00000000000000006660666635412403 .black true true true true none
private def g7 : Game := ⟨p7,0,[]⟩
def path7 := ⟨(2,2),(3,4),none⟩ :: path6
private theorem h7 : Link path7 g7 := step h6 (by decide) (nextPos (by decide) (by decide))
private def p8 := ChessDefenseAdvance.packed 0x9ba78ab9cccccccc000000000000000000000000000005006666666635412403 .black true true true true none
private def g8 : Game := ⟨p8,1,[p1]⟩
def path8 := ⟨(1,0),(2,2),none⟩ :: ([] : List Move)
private theorem h8 : Link path8 g8 := step start (by decide) (nextPos (by decide) (by decide))
private def p9 := ChessDefenseAdvance.packed 0x9ba78ab9ccccccc0000000000000000c00000000000005006666666635412403 .white true true true true (some (0,5))
private def g9 : Game := ⟨p9,0,[]⟩
def path9 := ⟨(0,6),(0,4),none⟩ :: path8
private theorem h9 : Link path9 g9 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p10 := ChessDefenseAdvance.packed 0x9ba78ab9ccccccc0000000000000000c00060000000005006660666635412403 .black true true true true (some (4,2))
private def g10 : Game := ⟨p10,0,[]⟩
def path10 := ⟨(4,1),(4,3),none⟩ :: path9
private theorem h10 : Link path10 g10 := step h9 (by decide) (nextPos (by decide) (by decide))
private def p11 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0cc0000000000000c00c00060000000005006660666635412403 .white true true true true (some (3,5))
private def g11 : Game := ⟨p11,0,[]⟩
def path11 := ⟨(3,6),(3,4),none⟩ :: path10
private theorem h11 : Link path11 g11 := step h10 (by decide) (nextPos (by decide) (by decide))
private def p12 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0cc0000000000000600c00000000000005006660666635412403 .black true true true true none
private def g12 : Game := ⟨p12,0,[]⟩
def path12 := ⟨(4,3),(3,4),none⟩ :: path11
private theorem h12 : Link path12 g12 := step h11 (by decide) (nextPos (by decide) (by decide))
private def p13 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0cc0000000000000800c00000000000005006660666635412403 .white true true true true none
private def g13 : Game := ⟨p13,0,[]⟩
def path13 := ⟨(3,7),(3,4),none⟩ :: path12
private theorem h13 : Link path13 g13 := step h12 (by decide) (nextPos (by decide) (by decide))
def path14 := ⟨(2,2),(3,4),none⟩ :: path13
private theorem h14 : Link path14 g7 := step h13 (by decide) (nextPos (by decide) (by decide))
private def p14 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0ccc000000000000c00000000000000005006666666635412403 .white true true true true (some (3,5))
private def g14 : Game := ⟨p14,0,[]⟩
def path15 := ⟨(3,6),(3,4),none⟩ :: path8
private theorem h15 : Link path15 g14 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p15 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0ccc000000000000c00000060000000005006660666635412403 .black true true true true (some (4,2))
private def g15 : Game := ⟨p15,0,[]⟩
def path16 := ⟨(4,1),(4,3),none⟩ :: path15
private theorem h16 : Link path16 g15 := step h15 (by decide) (nextPos (by decide) (by decide))
private def p16 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0cc0000000000000c00c00060000000005006660666635412403 .white true true true true (some (0,5))
private def g16 : Game := ⟨p16,0,[]⟩
def path17 := ⟨(0,6),(0,4),none⟩ :: path16
private theorem h17 : Link path17 g16 := step h16 (by decide) (nextPos (by decide) (by decide))
def path18 := ⟨(4,3),(3,4),none⟩ :: path17
private theorem h18 : Link path18 g12 := step h17 (by decide) (nextPos (by decide) (by decide))
def path19 := ⟨(3,7),(3,4),none⟩ :: path18
private theorem h19 : Link path19 g13 := step h18 (by decide) (nextPos (by decide) (by decide))
def path20 := ⟨(2,2),(3,4),none⟩ :: path19
private theorem h20 : Link path20 g7 := step h19 (by decide) (nextPos (by decide) (by decide))
private def p17 := ChessDefenseAdvance.packed 0x9ba78ab9ccccccc0000000000000000c00060000000000006660666635412453 .white true true true true (some (0,5))
private def g17 : Game := ⟨p17,0,[]⟩
def path21 := ⟨(0,6),(0,4),none⟩ :: path1
private theorem h21 : Link path21 g17 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p18 := ChessDefenseAdvance.packed 0x9ba78ab9ccccccc0000000000000000c00060000000005006660666635412403 .black true true true true none
private def g18 : Game := ⟨p18,1,[p17]⟩
def path22 := ⟨(1,0),(2,2),none⟩ :: path21
private theorem h22 : Link path22 g18 := step h21 (by decide) (nextPos (by decide) (by decide))
def path23 := ⟨(3,6),(3,4),none⟩ :: path22
private theorem h23 : Link path23 g11 := step h22 (by decide) (nextPos (by decide) (by decide))
def path24 := ⟨(4,3),(3,4),none⟩ :: path23
private theorem h24 : Link path24 g12 := step h23 (by decide) (nextPos (by decide) (by decide))
def path25 := ⟨(3,7),(3,4),none⟩ :: path24
private theorem h25 : Link path25 g13 := step h24 (by decide) (nextPos (by decide) (by decide))
def path26 := ⟨(2,2),(3,4),none⟩ :: path25
private theorem h26 : Link path26 g7 := step h25 (by decide) (nextPos (by decide) (by decide))
private def p19 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0ccc000000000000c00000060000000005006660666635412403 .black true true true true none
private def g19 : Game := ⟨p19,1,[p2]⟩
def path27 := ⟨(1,0),(2,2),none⟩ :: path2
private theorem h27 : Link path27 g19 := step h2 (by decide) (nextPos (by decide) (by decide))
def path28 := ⟨(0,6),(0,4),none⟩ :: path27
private theorem h28 : Link path28 g16 := step h27 (by decide) (nextPos (by decide) (by decide))
def path29 := ⟨(4,3),(3,4),none⟩ :: path28
private theorem h29 : Link path29 g12 := step h28 (by decide) (nextPos (by decide) (by decide))
def path30 := ⟨(3,7),(3,4),none⟩ :: path29
private theorem h30 : Link path30 g13 := step h29 (by decide) (nextPos (by decide) (by decide))
def path31 := ⟨(2,2),(3,4),none⟩ :: path30
private theorem h31 : Link path31 g7 := step h30 (by decide) (nextPos (by decide) (by decide))
private def p20 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0cc0000000000000600c00000000000000006660666635412453 .white true true true true (some (0,5))
private def g20 : Game := ⟨p20,0,[]⟩
def path32 := ⟨(0,6),(0,4),none⟩ :: path3
private theorem h32 : Link path32 g20 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g21 : Game := ⟨p12,1,[p20]⟩
def path33 := ⟨(1,0),(2,2),none⟩ :: path32
private theorem h33 : Link path33 g21 := step h32 (by decide) (nextPos (by decide) (by decide))
def path34 := ⟨(3,7),(3,4),none⟩ :: path33
private theorem h34 : Link path34 g13 := step h33 (by decide) (nextPos (by decide) (by decide))
def path35 := ⟨(2,2),(3,4),none⟩ :: path34
private theorem h35 : Link path35 g7 := step h34 (by decide) (nextPos (by decide) (by decide))
private def p21 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0cc00000000c0000800000000000000005006660666635412403 .white true true true true none
private def g22 : Game := ⟨p21,0,[]⟩
def path36 := ⟨(0,6),(0,5),none⟩ :: path5
private theorem h36 : Link path36 g22 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p22 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0cc00000000c0000500000000000000000006660666635412403 .black true true true true none
private def g23 : Game := ⟨p22,0,[]⟩
def path37 := ⟨(2,2),(3,4),none⟩ :: path36
private theorem h37 : Link path37 g23 := step h36 (by decide) (nextPos (by decide) (by decide))
private def p23 := ChessDefenseAdvance.packed 0x9ba78ab9ccccccc00000000c0000000000000000000005006666666635412403 .white true true true true none
private def g24 : Game := ⟨p23,0,[]⟩
def path38 := ⟨(0,6),(0,5),none⟩ :: path8
private theorem h38 : Link path38 g24 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p24 := ChessDefenseAdvance.packed 0x9ba78ab9ccccccc00000000c0000000000060000000005006660666635412403 .black true true true true (some (4,2))
private def g25 : Game := ⟨p24,0,[]⟩
def path39 := ⟨(4,1),(4,3),none⟩ :: path38
private theorem h39 : Link path39 g25 := step h38 (by decide) (nextPos (by decide) (by decide))
private def p25 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0cc00000000c0000c00000060000000005006660666635412403 .white true true true true (some (3,5))
private def g26 : Game := ⟨p25,0,[]⟩
def path40 := ⟨(3,6),(3,4),none⟩ :: path39
private theorem h40 : Link path40 g26 := step h39 (by decide) (nextPos (by decide) (by decide))
private def p26 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0cc00000000c0000600000000000000005006660666635412403 .black true true true true none
private def g27 : Game := ⟨p26,0,[]⟩
def path41 := ⟨(4,3),(3,4),none⟩ :: path40
private theorem h41 : Link path41 g27 := step h40 (by decide) (nextPos (by decide) (by decide))
def path42 := ⟨(3,7),(3,4),none⟩ :: path41
private theorem h42 : Link path42 g22 := step h41 (by decide) (nextPos (by decide) (by decide))
def path43 := ⟨(2,2),(3,4),none⟩ :: path42
private theorem h43 : Link path43 g23 := step h42 (by decide) (nextPos (by decide) (by decide))
private def p27 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0cc00000000c0000c00000060000000005006660666635412403 .white true true true true none
private def g28 : Game := ⟨p27,0,[]⟩
def path44 := ⟨(0,6),(0,5),none⟩ :: path16
private theorem h44 : Link path44 g28 := step h16 (by decide) (nextPos (by decide) (by decide))
def path45 := ⟨(4,3),(3,4),none⟩ :: path44
private theorem h45 : Link path45 g27 := step h44 (by decide) (nextPos (by decide) (by decide))
def path46 := ⟨(3,7),(3,4),none⟩ :: path45
private theorem h46 : Link path46 g22 := step h45 (by decide) (nextPos (by decide) (by decide))
def path47 := ⟨(2,2),(3,4),none⟩ :: path46
private theorem h47 : Link path47 g23 := step h46 (by decide) (nextPos (by decide) (by decide))
private def p28 := ChessDefenseAdvance.packed 0x9ba78ab9ccccccc00000000c0000000000060000000000006660666635412453 .white true true true true none
private def g29 : Game := ⟨p28,0,[]⟩
def path48 := ⟨(0,6),(0,5),none⟩ :: path1
private theorem h48 : Link path48 g29 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p29 := ChessDefenseAdvance.packed 0x9ba78ab9ccccccc00000000c0000000000060000000005006660666635412403 .black true true true true none
private def g30 : Game := ⟨p29,1,[p28]⟩
def path49 := ⟨(1,0),(2,2),none⟩ :: path48
private theorem h49 : Link path49 g30 := step h48 (by decide) (nextPos (by decide) (by decide))
def path50 := ⟨(3,6),(3,4),none⟩ :: path49
private theorem h50 : Link path50 g26 := step h49 (by decide) (nextPos (by decide) (by decide))
def path51 := ⟨(4,3),(3,4),none⟩ :: path50
private theorem h51 : Link path51 g27 := step h50 (by decide) (nextPos (by decide) (by decide))
def path52 := ⟨(3,7),(3,4),none⟩ :: path51
private theorem h52 : Link path52 g22 := step h51 (by decide) (nextPos (by decide) (by decide))
def path53 := ⟨(2,2),(3,4),none⟩ :: path52
private theorem h53 : Link path53 g23 := step h52 (by decide) (nextPos (by decide) (by decide))
def path54 := ⟨(0,6),(0,5),none⟩ :: path27
private theorem h54 : Link path54 g28 := step h27 (by decide) (nextPos (by decide) (by decide))
def path55 := ⟨(4,3),(3,4),none⟩ :: path54
private theorem h55 : Link path55 g27 := step h54 (by decide) (nextPos (by decide) (by decide))
def path56 := ⟨(3,7),(3,4),none⟩ :: path55
private theorem h56 : Link path56 g22 := step h55 (by decide) (nextPos (by decide) (by decide))
def path57 := ⟨(2,2),(3,4),none⟩ :: path56
private theorem h57 : Link path57 g23 := step h56 (by decide) (nextPos (by decide) (by decide))
private def p30 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0cc00000000c0000600000000000000000006660666635412453 .white true true true true none
private def g31 : Game := ⟨p30,0,[]⟩
def path58 := ⟨(0,6),(0,5),none⟩ :: path3
private theorem h58 : Link path58 g31 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g32 : Game := ⟨p26,1,[p30]⟩
def path59 := ⟨(1,0),(2,2),none⟩ :: path58
private theorem h59 : Link path59 g32 := step h58 (by decide) (nextPos (by decide) (by decide))
def path60 := ⟨(3,7),(3,4),none⟩ :: path59
private theorem h60 : Link path60 g22 := step h59 (by decide) (nextPos (by decide) (by decide))
def path61 := ⟨(2,2),(3,4),none⟩ :: path60
private theorem h61 : Link path61 g23 := step h60 (by decide) (nextPos (by decide) (by decide))
private def p31 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0c0c00000000000080c000000000000005006660666635412403 .white true true true true (some (1,5))
private def g33 : Game := ⟨p31,0,[]⟩
def path62 := ⟨(1,6),(1,4),none⟩ :: path5
private theorem h62 : Link path62 g33 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p32 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0c0c00000000000050c000000000000000006660666635412403 .black true true true true none
private def g34 : Game := ⟨p32,0,[]⟩
def path63 := ⟨(2,2),(3,4),none⟩ :: path62
private theorem h63 : Link path63 g34 := step h62 (by decide) (nextPos (by decide) (by decide))
private def p33 := ChessDefenseAdvance.packed 0x9ba78ab9cccccc0c00000000000000c000000000000005006666666635412403 .white true true true true (some (1,5))
private def g35 : Game := ⟨p33,0,[]⟩
def path64 := ⟨(1,6),(1,4),none⟩ :: path8
private theorem h64 : Link path64 g35 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p34 := ChessDefenseAdvance.packed 0x9ba78ab9cccccc0c00000000000000c000060000000005006660666635412403 .black true true true true (some (4,2))
private def g36 : Game := ⟨p34,0,[]⟩
def path65 := ⟨(4,1),(4,3),none⟩ :: path64
private theorem h65 : Link path65 g36 := step h64 (by decide) (nextPos (by decide) (by decide))
private def p35 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0c0c000000000000c0c000060000000005006660666635412403 .white true true true true (some (3,5))
private def g37 : Game := ⟨p35,0,[]⟩
def path66 := ⟨(3,6),(3,4),none⟩ :: path65
private theorem h66 : Link path66 g37 := step h65 (by decide) (nextPos (by decide) (by decide))
private def p36 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0c0c00000000000060c000000000000005006660666635412403 .black true true true true none
private def g38 : Game := ⟨p36,0,[]⟩
def path67 := ⟨(4,3),(3,4),none⟩ :: path66
private theorem h67 : Link path67 g38 := step h66 (by decide) (nextPos (by decide) (by decide))
private def p37 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0c0c00000000000080c000000000000005006660666635412403 .white true true true true none
private def g39 : Game := ⟨p37,0,[]⟩
def path68 := ⟨(3,7),(3,4),none⟩ :: path67
private theorem h68 : Link path68 g39 := step h67 (by decide) (nextPos (by decide) (by decide))
def path69 := ⟨(2,2),(3,4),none⟩ :: path68
private theorem h69 : Link path69 g34 := step h68 (by decide) (nextPos (by decide) (by decide))
private def p38 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0c0c000000000000c0c000060000000005006660666635412403 .white true true true true (some (1,5))
private def g40 : Game := ⟨p38,0,[]⟩
def path70 := ⟨(1,6),(1,4),none⟩ :: path16
private theorem h70 : Link path70 g40 := step h16 (by decide) (nextPos (by decide) (by decide))
def path71 := ⟨(4,3),(3,4),none⟩ :: path70
private theorem h71 : Link path71 g38 := step h70 (by decide) (nextPos (by decide) (by decide))
def path72 := ⟨(3,7),(3,4),none⟩ :: path71
private theorem h72 : Link path72 g39 := step h71 (by decide) (nextPos (by decide) (by decide))
def path73 := ⟨(2,2),(3,4),none⟩ :: path72
private theorem h73 : Link path73 g34 := step h72 (by decide) (nextPos (by decide) (by decide))
private def p39 := ChessDefenseAdvance.packed 0x9ba78ab9cccccc0c00000000000000c000060000000000006660666635412453 .white true true true true (some (1,5))
private def g41 : Game := ⟨p39,0,[]⟩
def path74 := ⟨(1,6),(1,4),none⟩ :: path1
private theorem h74 : Link path74 g41 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p40 := ChessDefenseAdvance.packed 0x9ba78ab9cccccc0c00000000000000c000060000000005006660666635412403 .black true true true true none
private def g42 : Game := ⟨p40,1,[p39]⟩
def path75 := ⟨(1,0),(2,2),none⟩ :: path74
private theorem h75 : Link path75 g42 := step h74 (by decide) (nextPos (by decide) (by decide))
def path76 := ⟨(3,6),(3,4),none⟩ :: path75
private theorem h76 : Link path76 g37 := step h75 (by decide) (nextPos (by decide) (by decide))
def path77 := ⟨(4,3),(3,4),none⟩ :: path76
private theorem h77 : Link path77 g38 := step h76 (by decide) (nextPos (by decide) (by decide))
def path78 := ⟨(3,7),(3,4),none⟩ :: path77
private theorem h78 : Link path78 g39 := step h77 (by decide) (nextPos (by decide) (by decide))
def path79 := ⟨(2,2),(3,4),none⟩ :: path78
private theorem h79 : Link path79 g34 := step h78 (by decide) (nextPos (by decide) (by decide))
def path80 := ⟨(1,6),(1,4),none⟩ :: path27
private theorem h80 : Link path80 g40 := step h27 (by decide) (nextPos (by decide) (by decide))
def path81 := ⟨(4,3),(3,4),none⟩ :: path80
private theorem h81 : Link path81 g38 := step h80 (by decide) (nextPos (by decide) (by decide))
def path82 := ⟨(3,7),(3,4),none⟩ :: path81
private theorem h82 : Link path82 g39 := step h81 (by decide) (nextPos (by decide) (by decide))
def path83 := ⟨(2,2),(3,4),none⟩ :: path82
private theorem h83 : Link path83 g34 := step h82 (by decide) (nextPos (by decide) (by decide))
private def p41 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0c0c00000000000060c000000000000000006660666635412453 .white true true true true (some (1,5))
private def g43 : Game := ⟨p41,0,[]⟩
def path84 := ⟨(1,6),(1,4),none⟩ :: path3
private theorem h84 : Link path84 g43 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g44 : Game := ⟨p36,1,[p41]⟩
def path85 := ⟨(1,0),(2,2),none⟩ :: path84
private theorem h85 : Link path85 g44 := step h84 (by decide) (nextPos (by decide) (by decide))
def path86 := ⟨(3,7),(3,4),none⟩ :: path85
private theorem h86 : Link path86 g39 := step h85 (by decide) (nextPos (by decide) (by decide))
def path87 := ⟨(2,2),(3,4),none⟩ :: path86
private theorem h87 : Link path87 g34 := step h86 (by decide) (nextPos (by decide) (by decide))
private def p42 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0c0c000000c00000800000000000000005006660666635412403 .white true true true true none
private def g45 : Game := ⟨p42,0,[]⟩
def path88 := ⟨(1,6),(1,5),none⟩ :: path5
private theorem h88 : Link path88 g45 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p43 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0c0c000000c00000500000000000000000006660666635412403 .black true true true true none
private def g46 : Game := ⟨p43,0,[]⟩
def path89 := ⟨(2,2),(3,4),none⟩ :: path88
private theorem h89 : Link path89 g46 := step h88 (by decide) (nextPos (by decide) (by decide))
private def p44 := ChessDefenseAdvance.packed 0x9ba78ab9cccccc0c000000c00000000000000000000005006666666635412403 .white true true true true none
private def g47 : Game := ⟨p44,0,[]⟩
def path90 := ⟨(1,6),(1,5),none⟩ :: path8
private theorem h90 : Link path90 g47 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p45 := ChessDefenseAdvance.packed 0x9ba78ab9cccccc0c000000c00000000000060000000005006660666635412403 .black true true true true (some (4,2))
private def g48 : Game := ⟨p45,0,[]⟩
def path91 := ⟨(4,1),(4,3),none⟩ :: path90
private theorem h91 : Link path91 g48 := step h90 (by decide) (nextPos (by decide) (by decide))
private def p46 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0c0c000000c00000c00000060000000005006660666635412403 .white true true true true (some (3,5))
private def g49 : Game := ⟨p46,0,[]⟩
def path92 := ⟨(3,6),(3,4),none⟩ :: path91
private theorem h92 : Link path92 g49 := step h91 (by decide) (nextPos (by decide) (by decide))
private def p47 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0c0c000000c00000600000000000000005006660666635412403 .black true true true true none
private def g50 : Game := ⟨p47,0,[]⟩
def path93 := ⟨(4,3),(3,4),none⟩ :: path92
private theorem h93 : Link path93 g50 := step h92 (by decide) (nextPos (by decide) (by decide))
def path94 := ⟨(3,7),(3,4),none⟩ :: path93
private theorem h94 : Link path94 g45 := step h93 (by decide) (nextPos (by decide) (by decide))
def path95 := ⟨(2,2),(3,4),none⟩ :: path94
private theorem h95 : Link path95 g46 := step h94 (by decide) (nextPos (by decide) (by decide))
private def p48 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0c0c000000c00000c00000060000000005006660666635412403 .white true true true true none
private def g51 : Game := ⟨p48,0,[]⟩
def path96 := ⟨(1,6),(1,5),none⟩ :: path16
private theorem h96 : Link path96 g51 := step h16 (by decide) (nextPos (by decide) (by decide))
def path97 := ⟨(4,3),(3,4),none⟩ :: path96
private theorem h97 : Link path97 g50 := step h96 (by decide) (nextPos (by decide) (by decide))
def path98 := ⟨(3,7),(3,4),none⟩ :: path97
private theorem h98 : Link path98 g45 := step h97 (by decide) (nextPos (by decide) (by decide))
def path99 := ⟨(2,2),(3,4),none⟩ :: path98
private theorem h99 : Link path99 g46 := step h98 (by decide) (nextPos (by decide) (by decide))
private def p49 := ChessDefenseAdvance.packed 0x9ba78ab9cccccc0c000000c00000000000060000000000006660666635412453 .white true true true true none
private def g52 : Game := ⟨p49,0,[]⟩
def path100 := ⟨(1,6),(1,5),none⟩ :: path1
private theorem h100 : Link path100 g52 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p50 := ChessDefenseAdvance.packed 0x9ba78ab9cccccc0c000000c00000000000060000000005006660666635412403 .black true true true true none
private def g53 : Game := ⟨p50,1,[p49]⟩
def path101 := ⟨(1,0),(2,2),none⟩ :: path100
private theorem h101 : Link path101 g53 := step h100 (by decide) (nextPos (by decide) (by decide))
def path102 := ⟨(3,6),(3,4),none⟩ :: path101
private theorem h102 : Link path102 g49 := step h101 (by decide) (nextPos (by decide) (by decide))
def path103 := ⟨(4,3),(3,4),none⟩ :: path102
private theorem h103 : Link path103 g50 := step h102 (by decide) (nextPos (by decide) (by decide))
def path104 := ⟨(3,7),(3,4),none⟩ :: path103
private theorem h104 : Link path104 g45 := step h103 (by decide) (nextPos (by decide) (by decide))
def path105 := ⟨(2,2),(3,4),none⟩ :: path104
private theorem h105 : Link path105 g46 := step h104 (by decide) (nextPos (by decide) (by decide))
def path106 := ⟨(1,6),(1,5),none⟩ :: path27
private theorem h106 : Link path106 g51 := step h27 (by decide) (nextPos (by decide) (by decide))
def path107 := ⟨(4,3),(3,4),none⟩ :: path106
private theorem h107 : Link path107 g50 := step h106 (by decide) (nextPos (by decide) (by decide))
def path108 := ⟨(3,7),(3,4),none⟩ :: path107
private theorem h108 : Link path108 g45 := step h107 (by decide) (nextPos (by decide) (by decide))
def path109 := ⟨(2,2),(3,4),none⟩ :: path108
private theorem h109 : Link path109 g46 := step h108 (by decide) (nextPos (by decide) (by decide))
private def p51 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0c0c000000c00000600000000000000000006660666635412453 .white true true true true none
private def g54 : Game := ⟨p51,0,[]⟩
def path110 := ⟨(1,6),(1,5),none⟩ :: path3
private theorem h110 : Link path110 g54 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g55 : Game := ⟨p47,1,[p51]⟩
def path111 := ⟨(1,0),(2,2),none⟩ :: path110
private theorem h111 : Link path111 g55 := step h110 (by decide) (nextPos (by decide) (by decide))
def path112 := ⟨(3,7),(3,4),none⟩ :: path111
private theorem h112 : Link path112 g45 := step h111 (by decide) (nextPos (by decide) (by decide))
def path113 := ⟨(2,2),(3,4),none⟩ :: path112
private theorem h113 : Link path113 g46 := step h112 (by decide) (nextPos (by decide) (by decide))
private def p52 := ChessDefenseAdvance.packed 0x9ba70a09cccc0ccc0000000b0000800000000000000005006660666635412403 .white true true true true none
private def g56 : Game := ⟨p52,2,[p5,p4]⟩
def path114 := ⟨(1,7),(0,5),none⟩ :: path5
private theorem h114 : Link path114 g56 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p53 := ChessDefenseAdvance.packed 0x9ba70a09cccc0ccc0000000b0000500000000000000000006660666635412403 .black true true true true none
private def g57 : Game := ⟨p53,0,[]⟩
def path115 := ⟨(2,2),(3,4),none⟩ :: path114
private theorem h115 : Link path115 g57 := step h114 (by decide) (nextPos (by decide) (by decide))
private def p54 := ChessDefenseAdvance.packed 0x9ba78a09cccccccc0000000b0000000000000000000005006666666635412403 .white true true true true none
private def g58 : Game := ⟨p54,2,[p8,p1]⟩
def path116 := ⟨(1,7),(0,5),none⟩ :: path8
private theorem h116 : Link path116 g58 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p55 := ChessDefenseAdvance.packed 0x9ba78a09cccccccc0000000b0000000000060000000005006660666635412403 .black true true true true (some (4,2))
private def g59 : Game := ⟨p55,0,[]⟩
def path117 := ⟨(4,1),(4,3),none⟩ :: path116
private theorem h117 : Link path117 g59 := step h116 (by decide) (nextPos (by decide) (by decide))
private def p56 := ChessDefenseAdvance.packed 0x9ba78a09cccc0ccc0000000b0000c00000060000000005006660666635412403 .white true true true true (some (3,5))
private def g60 : Game := ⟨p56,0,[]⟩
def path118 := ⟨(3,6),(3,4),none⟩ :: path117
private theorem h118 : Link path118 g60 := step h117 (by decide) (nextPos (by decide) (by decide))
private def p57 := ChessDefenseAdvance.packed 0x9ba78a09cccc0ccc0000000b0000600000000000000005006660666635412403 .black true true true true none
private def g61 : Game := ⟨p57,0,[]⟩
def path119 := ⟨(4,3),(3,4),none⟩ :: path118
private theorem h119 : Link path119 g61 := step h118 (by decide) (nextPos (by decide) (by decide))
private def g62 : Game := ⟨p52,0,[]⟩
def path120 := ⟨(3,7),(3,4),none⟩ :: path119
private theorem h120 : Link path120 g62 := step h119 (by decide) (nextPos (by decide) (by decide))
def path121 := ⟨(2,2),(3,4),none⟩ :: path120
private theorem h121 : Link path121 g57 := step h120 (by decide) (nextPos (by decide) (by decide))
private def p58 := ChessDefenseAdvance.packed 0x9ba78a09cccc0ccc0000000b0000c00000060000000005006660666635412403 .white true true true true none
private def g63 : Game := ⟨p58,1,[p15]⟩
def path122 := ⟨(1,7),(0,5),none⟩ :: path16
private theorem h122 : Link path122 g63 := step h16 (by decide) (nextPos (by decide) (by decide))
def path123 := ⟨(4,3),(3,4),none⟩ :: path122
private theorem h123 : Link path123 g61 := step h122 (by decide) (nextPos (by decide) (by decide))
def path124 := ⟨(3,7),(3,4),none⟩ :: path123
private theorem h124 : Link path124 g62 := step h123 (by decide) (nextPos (by decide) (by decide))
def path125 := ⟨(2,2),(3,4),none⟩ :: path124
private theorem h125 : Link path125 g57 := step h124 (by decide) (nextPos (by decide) (by decide))
private def p59 := ChessDefenseAdvance.packed 0x9ba78a09cccccccc0000000b0000000000060000000000006660666635412453 .white true true true true none
private def g64 : Game := ⟨p59,1,[p0]⟩
def path126 := ⟨(1,7),(0,5),none⟩ :: path1
private theorem h126 : Link path126 g64 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p60 := ChessDefenseAdvance.packed 0x9ba78a09cccccccc0000000b0000000000060000000005006660666635412403 .black true true true true none
private def g65 : Game := ⟨p60,2,[p59,p0]⟩
def path127 := ⟨(1,0),(2,2),none⟩ :: path126
private theorem h127 : Link path127 g65 := step h126 (by decide) (nextPos (by decide) (by decide))
def path128 := ⟨(3,6),(3,4),none⟩ :: path127
private theorem h128 : Link path128 g60 := step h127 (by decide) (nextPos (by decide) (by decide))
def path129 := ⟨(4,3),(3,4),none⟩ :: path128
private theorem h129 : Link path129 g61 := step h128 (by decide) (nextPos (by decide) (by decide))
def path130 := ⟨(3,7),(3,4),none⟩ :: path129
private theorem h130 : Link path130 g62 := step h129 (by decide) (nextPos (by decide) (by decide))
def path131 := ⟨(2,2),(3,4),none⟩ :: path130
private theorem h131 : Link path131 g57 := step h130 (by decide) (nextPos (by decide) (by decide))
private def g66 : Game := ⟨p58,2,[p19,p2]⟩
def path132 := ⟨(1,7),(0,5),none⟩ :: path27
private theorem h132 : Link path132 g66 := step h27 (by decide) (nextPos (by decide) (by decide))
def path133 := ⟨(4,3),(3,4),none⟩ :: path132
private theorem h133 : Link path133 g61 := step h132 (by decide) (nextPos (by decide) (by decide))
def path134 := ⟨(3,7),(3,4),none⟩ :: path133
private theorem h134 : Link path134 g62 := step h133 (by decide) (nextPos (by decide) (by decide))
def path135 := ⟨(2,2),(3,4),none⟩ :: path134
private theorem h135 : Link path135 g57 := step h134 (by decide) (nextPos (by decide) (by decide))
private def p61 := ChessDefenseAdvance.packed 0x9ba78a09cccc0ccc0000000b0000600000000000000000006660666635412453 .white true true true true none
private def g67 : Game := ⟨p61,1,[p3]⟩
def path136 := ⟨(1,7),(0,5),none⟩ :: path3
private theorem h136 : Link path136 g67 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g68 : Game := ⟨p57,2,[p61,p3]⟩
def path137 := ⟨(1,0),(2,2),none⟩ :: path136
private theorem h137 : Link path137 g68 := step h136 (by decide) (nextPos (by decide) (by decide))
def path138 := ⟨(3,7),(3,4),none⟩ :: path137
private theorem h138 : Link path138 g62 := step h137 (by decide) (nextPos (by decide) (by decide))
def path139 := ⟨(2,2),(3,4),none⟩ :: path138
private theorem h139 : Link path139 g57 := step h138 (by decide) (nextPos (by decide) (by decide))
private def p62 := ChessDefenseAdvance.packed 0x9ba70a09cccc0ccc00000b000000800000000000000005006660666635412403 .white true true true true none
private def g69 : Game := ⟨p62,2,[p5,p4]⟩
def path140 := ⟨(1,7),(2,5),none⟩ :: path5
private theorem h140 : Link path140 g69 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p63 := ChessDefenseAdvance.packed 0x9ba70a09cccc0ccc00000b000000500000000000000000006660666635412403 .black true true true true none
private def g70 : Game := ⟨p63,0,[]⟩
def path141 := ⟨(2,2),(3,4),none⟩ :: path140
private theorem h141 : Link path141 g70 := step h140 (by decide) (nextPos (by decide) (by decide))
private def p64 := ChessDefenseAdvance.packed 0x9ba78a09cccccccc00000b000000000000000000000005006666666635412403 .white true true true true none
private def g71 : Game := ⟨p64,2,[p8,p1]⟩
def path142 := ⟨(1,7),(2,5),none⟩ :: path8
private theorem h142 : Link path142 g71 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p65 := ChessDefenseAdvance.packed 0x9ba78a09cccccccc00000b000000000000060000000005006660666635412403 .black true true true true (some (4,2))
private def g72 : Game := ⟨p65,0,[]⟩
def path143 := ⟨(4,1),(4,3),none⟩ :: path142
private theorem h143 : Link path143 g72 := step h142 (by decide) (nextPos (by decide) (by decide))
private def p66 := ChessDefenseAdvance.packed 0x9ba78a09cccc0ccc00000b000000c00000060000000005006660666635412403 .white true true true true (some (3,5))
private def g73 : Game := ⟨p66,0,[]⟩
def path144 := ⟨(3,6),(3,4),none⟩ :: path143
private theorem h144 : Link path144 g73 := step h143 (by decide) (nextPos (by decide) (by decide))
private def p67 := ChessDefenseAdvance.packed 0x9ba78a09cccc0ccc00000b000000600000000000000005006660666635412403 .black true true true true none
private def g74 : Game := ⟨p67,0,[]⟩
def path145 := ⟨(4,3),(3,4),none⟩ :: path144
private theorem h145 : Link path145 g74 := step h144 (by decide) (nextPos (by decide) (by decide))
private def g75 : Game := ⟨p62,0,[]⟩
def path146 := ⟨(3,7),(3,4),none⟩ :: path145
private theorem h146 : Link path146 g75 := step h145 (by decide) (nextPos (by decide) (by decide))
def path147 := ⟨(2,2),(3,4),none⟩ :: path146
private theorem h147 : Link path147 g70 := step h146 (by decide) (nextPos (by decide) (by decide))
private def p68 := ChessDefenseAdvance.packed 0x9ba78a09cccc0ccc00000b000000c00000060000000005006660666635412403 .white true true true true none
private def g76 : Game := ⟨p68,1,[p15]⟩
def path148 := ⟨(1,7),(2,5),none⟩ :: path16
private theorem h148 : Link path148 g76 := step h16 (by decide) (nextPos (by decide) (by decide))
def path149 := ⟨(4,3),(3,4),none⟩ :: path148
private theorem h149 : Link path149 g74 := step h148 (by decide) (nextPos (by decide) (by decide))
def path150 := ⟨(3,7),(3,4),none⟩ :: path149
private theorem h150 : Link path150 g75 := step h149 (by decide) (nextPos (by decide) (by decide))
def path151 := ⟨(2,2),(3,4),none⟩ :: path150
private theorem h151 : Link path151 g70 := step h150 (by decide) (nextPos (by decide) (by decide))
private def p69 := ChessDefenseAdvance.packed 0x9ba78a09cccccccc00000b000000000000060000000000006660666635412453 .white true true true true none
private def g77 : Game := ⟨p69,1,[p0]⟩
def path152 := ⟨(1,7),(2,5),none⟩ :: path1
private theorem h152 : Link path152 g77 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p70 := ChessDefenseAdvance.packed 0x9ba78a09cccccccc00000b000000000000060000000005006660666635412403 .black true true true true none
private def g78 : Game := ⟨p70,2,[p69,p0]⟩
def path153 := ⟨(1,0),(2,2),none⟩ :: path152
private theorem h153 : Link path153 g78 := step h152 (by decide) (nextPos (by decide) (by decide))
def path154 := ⟨(3,6),(3,4),none⟩ :: path153
private theorem h154 : Link path154 g73 := step h153 (by decide) (nextPos (by decide) (by decide))
def path155 := ⟨(4,3),(3,4),none⟩ :: path154
private theorem h155 : Link path155 g74 := step h154 (by decide) (nextPos (by decide) (by decide))
def path156 := ⟨(3,7),(3,4),none⟩ :: path155
private theorem h156 : Link path156 g75 := step h155 (by decide) (nextPos (by decide) (by decide))
def path157 := ⟨(2,2),(3,4),none⟩ :: path156
private theorem h157 : Link path157 g70 := step h156 (by decide) (nextPos (by decide) (by decide))
private def g79 : Game := ⟨p68,2,[p19,p2]⟩
def path158 := ⟨(1,7),(2,5),none⟩ :: path27
private theorem h158 : Link path158 g79 := step h27 (by decide) (nextPos (by decide) (by decide))
def path159 := ⟨(4,3),(3,4),none⟩ :: path158
private theorem h159 : Link path159 g74 := step h158 (by decide) (nextPos (by decide) (by decide))
def path160 := ⟨(3,7),(3,4),none⟩ :: path159
private theorem h160 : Link path160 g75 := step h159 (by decide) (nextPos (by decide) (by decide))
def path161 := ⟨(2,2),(3,4),none⟩ :: path160
private theorem h161 : Link path161 g70 := step h160 (by decide) (nextPos (by decide) (by decide))
private def p71 := ChessDefenseAdvance.packed 0x9ba78a09cccc0ccc00000b000000600000000000000000006660666635412453 .white true true true true none
private def g80 : Game := ⟨p71,1,[p3]⟩
def path162 := ⟨(1,7),(2,5),none⟩ :: path3
private theorem h162 : Link path162 g80 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g81 : Game := ⟨p67,2,[p71,p3]⟩
def path163 := ⟨(1,0),(2,2),none⟩ :: path162
private theorem h163 : Link path163 g81 := step h162 (by decide) (nextPos (by decide) (by decide))
def path164 := ⟨(3,7),(3,4),none⟩ :: path163
private theorem h164 : Link path164 g75 := step h163 (by decide) (nextPos (by decide) (by decide))
def path165 := ⟨(2,2),(3,4),none⟩ :: path164
private theorem h165 : Link path165 g70 := step h164 (by decide) (nextPos (by decide) (by decide))
private def p72 := ChessDefenseAdvance.packed 0x9ba70a09ccccbccc000000000000800000000000000005006660666635412403 .white true true true true none
private def g82 : Game := ⟨p72,2,[p5,p4]⟩
def path166 := ⟨(1,7),(3,6),none⟩ :: path5
private theorem h166 : Link path166 g82 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p73 := ChessDefenseAdvance.packed 0x9ba70a09ccccbccc000000000000500000000000000000006660666635412403 .black true true true true none
private def g83 : Game := ⟨p73,0,[]⟩
def path167 := ⟨(2,2),(3,4),none⟩ :: path166
private theorem h167 : Link path167 g83 := step h166 (by decide) (nextPos (by decide) (by decide))
private def p74 := ChessDefenseAdvance.packed 0x9ba70ab9cccc00cc0000000000008c0000000000000005006660666635412403 .white true true true true (some (2,5))
private def g84 : Game := ⟨p74,0,[]⟩
def path168 := ⟨(2,6),(2,4),none⟩ :: path5
private theorem h168 : Link path168 g84 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p75 := ChessDefenseAdvance.packed 0x9ba70ab9cccc00cc0000000000005c0000000000000000006660666635412403 .black true true true true none
private def g85 : Game := ⟨p75,0,[]⟩
def path169 := ⟨(2,2),(3,4),none⟩ :: path168
private theorem h169 : Link path169 g85 := step h168 (by decide) (nextPos (by decide) (by decide))
private def p76 := ChessDefenseAdvance.packed 0x9ba78ab9ccccc0cc0000000000000c0000000000000005006666666635412403 .white true true true true (some (2,5))
private def g86 : Game := ⟨p76,0,[]⟩
def path170 := ⟨(2,6),(2,4),none⟩ :: path8
private theorem h170 : Link path170 g86 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p77 := ChessDefenseAdvance.packed 0x9ba78ab9ccccc0cc0000000000000c0000060000000005006660666635412403 .black true true true true (some (4,2))
private def g87 : Game := ⟨p77,0,[]⟩
def path171 := ⟨(4,1),(4,3),none⟩ :: path170
private theorem h171 : Link path171 g87 := step h170 (by decide) (nextPos (by decide) (by decide))
private def p78 := ChessDefenseAdvance.packed 0x9ba78ab9cccc00cc000000000000cc0000060000000005006660666635412403 .white true true true true (some (3,5))
private def g88 : Game := ⟨p78,0,[]⟩
def path172 := ⟨(3,6),(3,4),none⟩ :: path171
private theorem h172 : Link path172 g88 := step h171 (by decide) (nextPos (by decide) (by decide))
private def p79 := ChessDefenseAdvance.packed 0x9ba78ab9cccc00cc0000000000006c0000000000000005006660666635412403 .black true true true true none
private def g89 : Game := ⟨p79,0,[]⟩
def path173 := ⟨(4,3),(3,4),none⟩ :: path172
private theorem h173 : Link path173 g89 := step h172 (by decide) (nextPos (by decide) (by decide))
private def p80 := ChessDefenseAdvance.packed 0x9ba70ab9cccc00cc0000000000008c0000000000000005006660666635412403 .white true true true true none
private def g90 : Game := ⟨p80,0,[]⟩
def path174 := ⟨(3,7),(3,4),none⟩ :: path173
private theorem h174 : Link path174 g90 := step h173 (by decide) (nextPos (by decide) (by decide))
def path175 := ⟨(2,2),(3,4),none⟩ :: path174
private theorem h175 : Link path175 g85 := step h174 (by decide) (nextPos (by decide) (by decide))
private def p81 := ChessDefenseAdvance.packed 0x9ba78ab9cccc00cc000000000000cc0000060000000005006660666635412403 .white true true true true (some (2,5))
private def g91 : Game := ⟨p81,0,[]⟩
def path176 := ⟨(2,6),(2,4),none⟩ :: path16
private theorem h176 : Link path176 g91 := step h16 (by decide) (nextPos (by decide) (by decide))
def path177 := ⟨(4,3),(3,4),none⟩ :: path176
private theorem h177 : Link path177 g89 := step h176 (by decide) (nextPos (by decide) (by decide))
def path178 := ⟨(3,7),(3,4),none⟩ :: path177
private theorem h178 : Link path178 g90 := step h177 (by decide) (nextPos (by decide) (by decide))
def path179 := ⟨(2,2),(3,4),none⟩ :: path178
private theorem h179 : Link path179 g85 := step h178 (by decide) (nextPos (by decide) (by decide))
private def p82 := ChessDefenseAdvance.packed 0x9ba78ab9ccccc0cc0000000000000c0000060000000000006660666635412453 .white true true true true (some (2,5))
private def g92 : Game := ⟨p82,0,[]⟩
def path180 := ⟨(2,6),(2,4),none⟩ :: path1
private theorem h180 : Link path180 g92 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p83 := ChessDefenseAdvance.packed 0x9ba78ab9ccccc0cc0000000000000c0000060000000005006660666635412403 .black true true true true none
private def g93 : Game := ⟨p83,1,[p82]⟩
def path181 := ⟨(1,0),(2,2),none⟩ :: path180
private theorem h181 : Link path181 g93 := step h180 (by decide) (nextPos (by decide) (by decide))
def path182 := ⟨(3,6),(3,4),none⟩ :: path181
private theorem h182 : Link path182 g88 := step h181 (by decide) (nextPos (by decide) (by decide))
def path183 := ⟨(4,3),(3,4),none⟩ :: path182
private theorem h183 : Link path183 g89 := step h182 (by decide) (nextPos (by decide) (by decide))
def path184 := ⟨(3,7),(3,4),none⟩ :: path183
private theorem h184 : Link path184 g90 := step h183 (by decide) (nextPos (by decide) (by decide))
def path185 := ⟨(2,2),(3,4),none⟩ :: path184
private theorem h185 : Link path185 g85 := step h184 (by decide) (nextPos (by decide) (by decide))
def path186 := ⟨(2,6),(2,4),none⟩ :: path27
private theorem h186 : Link path186 g91 := step h27 (by decide) (nextPos (by decide) (by decide))
def path187 := ⟨(4,3),(3,4),none⟩ :: path186
private theorem h187 : Link path187 g89 := step h186 (by decide) (nextPos (by decide) (by decide))
def path188 := ⟨(3,7),(3,4),none⟩ :: path187
private theorem h188 : Link path188 g90 := step h187 (by decide) (nextPos (by decide) (by decide))
def path189 := ⟨(2,2),(3,4),none⟩ :: path188
private theorem h189 : Link path189 g85 := step h188 (by decide) (nextPos (by decide) (by decide))
private def p84 := ChessDefenseAdvance.packed 0x9ba78ab9cccc00cc0000000000006c0000000000000000006660666635412453 .white true true true true (some (2,5))
private def g94 : Game := ⟨p84,0,[]⟩
def path190 := ⟨(2,6),(2,4),none⟩ :: path3
private theorem h190 : Link path190 g94 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g95 : Game := ⟨p79,1,[p84]⟩
def path191 := ⟨(1,0),(2,2),none⟩ :: path190
private theorem h191 : Link path191 g95 := step h190 (by decide) (nextPos (by decide) (by decide))
def path192 := ⟨(3,7),(3,4),none⟩ :: path191
private theorem h192 : Link path192 g90 := step h191 (by decide) (nextPos (by decide) (by decide))
def path193 := ⟨(2,2),(3,4),none⟩ :: path192
private theorem h193 : Link path193 g85 := step h192 (by decide) (nextPos (by decide) (by decide))
private def p85 := ChessDefenseAdvance.packed 0x9ba70ab9cccc00cc00000c000000800000000000000005006660666635412403 .white true true true true none
private def g96 : Game := ⟨p85,0,[]⟩
def path194 := ⟨(2,6),(2,5),none⟩ :: path5
private theorem h194 : Link path194 g96 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p86 := ChessDefenseAdvance.packed 0x9ba70ab9cccc00cc00000c000000500000000000000000006660666635412403 .black true true true true none
private def g97 : Game := ⟨p86,0,[]⟩
def path195 := ⟨(2,2),(3,4),none⟩ :: path194
private theorem h195 : Link path195 g97 := step h194 (by decide) (nextPos (by decide) (by decide))
private def p87 := ChessDefenseAdvance.packed 0x9ba78ab9ccccc0cc00000c000000000000000000000005006666666635412403 .white true true true true none
private def g98 : Game := ⟨p87,0,[]⟩
def path196 := ⟨(2,6),(2,5),none⟩ :: path8
private theorem h196 : Link path196 g98 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p88 := ChessDefenseAdvance.packed 0x9ba78ab9ccccc0cc00000c000000000000060000000005006660666635412403 .black true true true true (some (4,2))
private def g99 : Game := ⟨p88,0,[]⟩
def path197 := ⟨(4,1),(4,3),none⟩ :: path196
private theorem h197 : Link path197 g99 := step h196 (by decide) (nextPos (by decide) (by decide))
private def p89 := ChessDefenseAdvance.packed 0x9ba78ab9cccc00cc00000c000000c00000060000000005006660666635412403 .white true true true true (some (3,5))
private def g100 : Game := ⟨p89,0,[]⟩
def path198 := ⟨(3,6),(3,4),none⟩ :: path197
private theorem h198 : Link path198 g100 := step h197 (by decide) (nextPos (by decide) (by decide))
private def p90 := ChessDefenseAdvance.packed 0x9ba78ab9cccc00cc00000c000000600000000000000005006660666635412403 .black true true true true none
private def g101 : Game := ⟨p90,0,[]⟩
def path199 := ⟨(4,3),(3,4),none⟩ :: path198
private theorem h199 : Link path199 g101 := step h198 (by decide) (nextPos (by decide) (by decide))
def path200 := ⟨(3,7),(3,4),none⟩ :: path199
private theorem h200 : Link path200 g96 := step h199 (by decide) (nextPos (by decide) (by decide))
def path201 := ⟨(2,2),(3,4),none⟩ :: path200
private theorem h201 : Link path201 g97 := step h200 (by decide) (nextPos (by decide) (by decide))
private def p91 := ChessDefenseAdvance.packed 0x9ba78ab9cccc00cc00000c000000c00000060000000005006660666635412403 .white true true true true none
private def g102 : Game := ⟨p91,0,[]⟩
def path202 := ⟨(2,6),(2,5),none⟩ :: path16
private theorem h202 : Link path202 g102 := step h16 (by decide) (nextPos (by decide) (by decide))
def path203 := ⟨(4,3),(3,4),none⟩ :: path202
private theorem h203 : Link path203 g101 := step h202 (by decide) (nextPos (by decide) (by decide))
def path204 := ⟨(3,7),(3,4),none⟩ :: path203
private theorem h204 : Link path204 g96 := step h203 (by decide) (nextPos (by decide) (by decide))
def path205 := ⟨(2,2),(3,4),none⟩ :: path204
private theorem h205 : Link path205 g97 := step h204 (by decide) (nextPos (by decide) (by decide))
private def p92 := ChessDefenseAdvance.packed 0x9ba78ab9ccccc0cc00000c000000000000060000000000006660666635412453 .white true true true true none
private def g103 : Game := ⟨p92,0,[]⟩
def path206 := ⟨(2,6),(2,5),none⟩ :: path1
private theorem h206 : Link path206 g103 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p93 := ChessDefenseAdvance.packed 0x9ba78ab9ccccc0cc00000c000000000000060000000005006660666635412403 .black true true true true none
private def g104 : Game := ⟨p93,1,[p92]⟩
def path207 := ⟨(1,0),(2,2),none⟩ :: path206
private theorem h207 : Link path207 g104 := step h206 (by decide) (nextPos (by decide) (by decide))
def path208 := ⟨(3,6),(3,4),none⟩ :: path207
private theorem h208 : Link path208 g100 := step h207 (by decide) (nextPos (by decide) (by decide))
def path209 := ⟨(4,3),(3,4),none⟩ :: path208
private theorem h209 : Link path209 g101 := step h208 (by decide) (nextPos (by decide) (by decide))
def path210 := ⟨(3,7),(3,4),none⟩ :: path209
private theorem h210 : Link path210 g96 := step h209 (by decide) (nextPos (by decide) (by decide))
def path211 := ⟨(2,2),(3,4),none⟩ :: path210
private theorem h211 : Link path211 g97 := step h210 (by decide) (nextPos (by decide) (by decide))
def path212 := ⟨(2,6),(2,5),none⟩ :: path27
private theorem h212 : Link path212 g102 := step h27 (by decide) (nextPos (by decide) (by decide))
def path213 := ⟨(4,3),(3,4),none⟩ :: path212
private theorem h213 : Link path213 g101 := step h212 (by decide) (nextPos (by decide) (by decide))
def path214 := ⟨(3,7),(3,4),none⟩ :: path213
private theorem h214 : Link path214 g96 := step h213 (by decide) (nextPos (by decide) (by decide))
def path215 := ⟨(2,2),(3,4),none⟩ :: path214
private theorem h215 : Link path215 g97 := step h214 (by decide) (nextPos (by decide) (by decide))
private def p94 := ChessDefenseAdvance.packed 0x9ba78ab9cccc00cc00000c000000600000000000000000006660666635412453 .white true true true true none
private def g105 : Game := ⟨p94,0,[]⟩
def path216 := ⟨(2,6),(2,5),none⟩ :: path3
private theorem h216 : Link path216 g105 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g106 : Game := ⟨p90,1,[p94]⟩
def path217 := ⟨(1,0),(2,2),none⟩ :: path216
private theorem h217 : Link path217 g106 := step h216 (by decide) (nextPos (by decide) (by decide))
def path218 := ⟨(3,7),(3,4),none⟩ :: path217
private theorem h218 : Link path218 g96 := step h217 (by decide) (nextPos (by decide) (by decide))
def path219 := ⟨(2,2),(3,4),none⟩ :: path218
private theorem h219 : Link path219 g97 := step h218 (by decide) (nextPos (by decide) (by decide))
private def p95 := ChessDefenseAdvance.packed 0x9ba700b9ccccaccc000000000000800000000000000005006660666635412403 .white true true true true none
private def g107 : Game := ⟨p95,2,[p5,p4]⟩
def path220 := ⟨(2,7),(3,6),none⟩ :: path5
private theorem h220 : Link path220 g107 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p96 := ChessDefenseAdvance.packed 0x9ba700b9ccccaccc000000000000500000000000000000006660666635412403 .black true true true true none
private def g108 : Game := ⟨p96,0,[]⟩
def path221 := ⟨(2,2),(3,4),none⟩ :: path220
private theorem h221 : Link path221 g108 := step h220 (by decide) (nextPos (by decide) (by decide))
private def p97 := ChessDefenseAdvance.packed 0x9ba700b9cccc0ccc000a00000000800000000000000005006660666635412403 .white true true true true none
private def g109 : Game := ⟨p97,2,[p5,p4]⟩
def path222 := ⟨(2,7),(4,5),none⟩ :: path5
private theorem h222 : Link path222 g109 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p98 := ChessDefenseAdvance.packed 0x9ba700b9cccc0ccc000a00000000500000000000000000006660666635412403 .black true true true true none
private def g110 : Game := ⟨p98,0,[]⟩
def path223 := ⟨(2,2),(3,4),none⟩ :: path222
private theorem h223 : Link path223 g110 := step h222 (by decide) (nextPos (by decide) (by decide))
private def p99 := ChessDefenseAdvance.packed 0x9ba780b9cccc0ccc000a00000000c00000060000000005006660666635412403 .white true true true true none
private def g111 : Game := ⟨p99,1,[p15]⟩
def path224 := ⟨(2,7),(4,5),none⟩ :: path16
private theorem h224 : Link path224 g111 := step h16 (by decide) (nextPos (by decide) (by decide))
private def p100 := ChessDefenseAdvance.packed 0x9ba780b9cccc0ccc000a00000000600000000000000005006660666635412403 .black true true true true none
private def g112 : Game := ⟨p100,0,[]⟩
def path225 := ⟨(4,3),(3,4),none⟩ :: path224
private theorem h225 : Link path225 g112 := step h224 (by decide) (nextPos (by decide) (by decide))
private def g113 : Game := ⟨p97,0,[]⟩
def path226 := ⟨(3,7),(3,4),none⟩ :: path225
private theorem h226 : Link path226 g113 := step h225 (by decide) (nextPos (by decide) (by decide))
def path227 := ⟨(2,2),(3,4),none⟩ :: path226
private theorem h227 : Link path227 g110 := step h226 (by decide) (nextPos (by decide) (by decide))
private def g114 : Game := ⟨p99,2,[p19,p2]⟩
def path228 := ⟨(2,7),(4,5),none⟩ :: path27
private theorem h228 : Link path228 g114 := step h27 (by decide) (nextPos (by decide) (by decide))
def path229 := ⟨(4,3),(3,4),none⟩ :: path228
private theorem h229 : Link path229 g112 := step h228 (by decide) (nextPos (by decide) (by decide))
def path230 := ⟨(3,7),(3,4),none⟩ :: path229
private theorem h230 : Link path230 g113 := step h229 (by decide) (nextPos (by decide) (by decide))
def path231 := ⟨(2,2),(3,4),none⟩ :: path230
private theorem h231 : Link path231 g110 := step h230 (by decide) (nextPos (by decide) (by decide))
private def p101 := ChessDefenseAdvance.packed 0x9ba780b9cccc0ccc000a00000000600000000000000000006660666635412453 .white true true true true none
private def g115 : Game := ⟨p101,1,[p3]⟩
def path232 := ⟨(2,7),(4,5),none⟩ :: path3
private theorem h232 : Link path232 g115 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g116 : Game := ⟨p100,2,[p101,p3]⟩
def path233 := ⟨(1,0),(2,2),none⟩ :: path232
private theorem h233 : Link path233 g116 := step h232 (by decide) (nextPos (by decide) (by decide))
def path234 := ⟨(3,7),(3,4),none⟩ :: path233
private theorem h234 : Link path234 g113 := step h233 (by decide) (nextPos (by decide) (by decide))
def path235 := ⟨(2,2),(3,4),none⟩ :: path234
private theorem h235 : Link path235 g110 := step h234 (by decide) (nextPos (by decide) (by decide))
private def p102 := ChessDefenseAdvance.packed 0x9ba700b9cccc0ccc0000000000a0800000000000000005006660666635412403 .white true true true true none
private def g117 : Game := ⟨p102,2,[p5,p4]⟩
def path236 := ⟨(2,7),(5,4),none⟩ :: path5
private theorem h236 : Link path236 g117 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p103 := ChessDefenseAdvance.packed 0x9ba700b9cccc0ccc0000000000a0500000000000000000006660666635412403 .black true true true true none
private def g118 : Game := ⟨p103,0,[]⟩
def path237 := ⟨(2,2),(3,4),none⟩ :: path236
private theorem h237 : Link path237 g118 := step h236 (by decide) (nextPos (by decide) (by decide))
private def p104 := ChessDefenseAdvance.packed 0x9ba780b9cccc0ccc0000000000a0c00000060000000005006660666635412403 .white true true true true none
private def g119 : Game := ⟨p104,1,[p15]⟩
def path238 := ⟨(2,7),(5,4),none⟩ :: path16
private theorem h238 : Link path238 g119 := step h16 (by decide) (nextPos (by decide) (by decide))
private def p105 := ChessDefenseAdvance.packed 0x9ba780b9cccc0ccc0000000000a0600000000000000005006660666635412403 .black true true true true none
private def g120 : Game := ⟨p105,0,[]⟩
def path239 := ⟨(4,3),(3,4),none⟩ :: path238
private theorem h239 : Link path239 g120 := step h238 (by decide) (nextPos (by decide) (by decide))
private def g121 : Game := ⟨p102,0,[]⟩
def path240 := ⟨(3,7),(3,4),none⟩ :: path239
private theorem h240 : Link path240 g121 := step h239 (by decide) (nextPos (by decide) (by decide))
def path241 := ⟨(2,2),(3,4),none⟩ :: path240
private theorem h241 : Link path241 g118 := step h240 (by decide) (nextPos (by decide) (by decide))
private def g122 : Game := ⟨p104,2,[p19,p2]⟩
def path242 := ⟨(2,7),(5,4),none⟩ :: path27
private theorem h242 : Link path242 g122 := step h27 (by decide) (nextPos (by decide) (by decide))
def path243 := ⟨(4,3),(3,4),none⟩ :: path242
private theorem h243 : Link path243 g120 := step h242 (by decide) (nextPos (by decide) (by decide))
def path244 := ⟨(3,7),(3,4),none⟩ :: path243
private theorem h244 : Link path244 g121 := step h243 (by decide) (nextPos (by decide) (by decide))
def path245 := ⟨(2,2),(3,4),none⟩ :: path244
private theorem h245 : Link path245 g118 := step h244 (by decide) (nextPos (by decide) (by decide))
private def p106 := ChessDefenseAdvance.packed 0x9ba780b9cccc0ccc0000000000a0600000000000000000006660666635412453 .white true true true true none
private def g123 : Game := ⟨p106,1,[p3]⟩
def path246 := ⟨(2,7),(5,4),none⟩ :: path3
private theorem h246 : Link path246 g123 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g124 : Game := ⟨p105,2,[p106,p3]⟩
def path247 := ⟨(1,0),(2,2),none⟩ :: path246
private theorem h247 : Link path247 g124 := step h246 (by decide) (nextPos (by decide) (by decide))
def path248 := ⟨(3,7),(3,4),none⟩ :: path247
private theorem h248 : Link path248 g121 := step h247 (by decide) (nextPos (by decide) (by decide))
def path249 := ⟨(2,2),(3,4),none⟩ :: path248
private theorem h249 : Link path249 g118 := step h248 (by decide) (nextPos (by decide) (by decide))
private def p107 := ChessDefenseAdvance.packed 0x9ba700b9cccc0ccc00000000000080000a000000000005006660666635412403 .white true true true true none
private def g125 : Game := ⟨p107,2,[p5,p4]⟩
def path250 := ⟨(2,7),(6,3),none⟩ :: path5
private theorem h250 : Link path250 g125 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p108 := ChessDefenseAdvance.packed 0x9ba700b9cccc0ccc00000000000050000a000000000000006660666635412403 .black true true true true none
private def g126 : Game := ⟨p108,0,[]⟩
def path251 := ⟨(2,2),(3,4),none⟩ :: path250
private theorem h251 : Link path251 g126 := step h250 (by decide) (nextPos (by decide) (by decide))
private def p109 := ChessDefenseAdvance.packed 0x9ba780b9cccc0ccc000000000000c0000a060000000005006660666635412403 .white true true true true none
private def g127 : Game := ⟨p109,1,[p15]⟩
def path252 := ⟨(2,7),(6,3),none⟩ :: path16
private theorem h252 : Link path252 g127 := step h16 (by decide) (nextPos (by decide) (by decide))
private def p110 := ChessDefenseAdvance.packed 0x9ba780b9cccc0ccc00000000000060000a000000000005006660666635412403 .black true true true true none
private def g128 : Game := ⟨p110,0,[]⟩
def path253 := ⟨(4,3),(3,4),none⟩ :: path252
private theorem h253 : Link path253 g128 := step h252 (by decide) (nextPos (by decide) (by decide))
private def g129 : Game := ⟨p107,0,[]⟩
def path254 := ⟨(3,7),(3,4),none⟩ :: path253
private theorem h254 : Link path254 g129 := step h253 (by decide) (nextPos (by decide) (by decide))
def path255 := ⟨(2,2),(3,4),none⟩ :: path254
private theorem h255 : Link path255 g126 := step h254 (by decide) (nextPos (by decide) (by decide))
private def g130 : Game := ⟨p109,2,[p19,p2]⟩
def path256 := ⟨(2,7),(6,3),none⟩ :: path27
private theorem h256 : Link path256 g130 := step h27 (by decide) (nextPos (by decide) (by decide))
def path257 := ⟨(4,3),(3,4),none⟩ :: path256
private theorem h257 : Link path257 g128 := step h256 (by decide) (nextPos (by decide) (by decide))
def path258 := ⟨(3,7),(3,4),none⟩ :: path257
private theorem h258 : Link path258 g129 := step h257 (by decide) (nextPos (by decide) (by decide))
def path259 := ⟨(2,2),(3,4),none⟩ :: path258
private theorem h259 : Link path259 g126 := step h258 (by decide) (nextPos (by decide) (by decide))
private def p111 := ChessDefenseAdvance.packed 0x9ba780b9cccc0ccc00000000000060000a000000000000006660666635412453 .white true true true true none
private def g131 : Game := ⟨p111,1,[p3]⟩
def path260 := ⟨(2,7),(6,3),none⟩ :: path3
private theorem h260 : Link path260 g131 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g132 : Game := ⟨p110,2,[p111,p3]⟩
def path261 := ⟨(1,0),(2,2),none⟩ :: path260
private theorem h261 : Link path261 g132 := step h260 (by decide) (nextPos (by decide) (by decide))
def path262 := ⟨(3,7),(3,4),none⟩ :: path261
private theorem h262 : Link path262 g129 := step h261 (by decide) (nextPos (by decide) (by decide))
def path263 := ⟨(2,2),(3,4),none⟩ :: path262
private theorem h263 : Link path263 g126 := step h262 (by decide) (nextPos (by decide) (by decide))
private def p112 := ChessDefenseAdvance.packed 0x9ba700b9cccc0ccc000000000000800000000000a00005006660666635412403 .white true true true true none
private def g133 : Game := ⟨p112,2,[p5,p4]⟩
def path264 := ⟨(2,7),(7,2),none⟩ :: path5
private theorem h264 : Link path264 g133 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p113 := ChessDefenseAdvance.packed 0x9ba700b9cccc0ccc000000000000500000000000a00000006660666635412403 .black true true true true none
private def g134 : Game := ⟨p113,0,[]⟩
def path265 := ⟨(2,2),(3,4),none⟩ :: path264
private theorem h265 : Link path265 g134 := step h264 (by decide) (nextPos (by decide) (by decide))
private def p114 := ChessDefenseAdvance.packed 0x9ba780b9cccc0ccc000000000000c00000060000a00005006660666635412403 .white true true true true none
private def g135 : Game := ⟨p114,1,[p15]⟩
def path266 := ⟨(2,7),(7,2),none⟩ :: path16
private theorem h266 : Link path266 g135 := step h16 (by decide) (nextPos (by decide) (by decide))
private def p115 := ChessDefenseAdvance.packed 0x9ba780b9cccc0ccc000000000000600000000000a00005006660666635412403 .black true true true true none
private def g136 : Game := ⟨p115,0,[]⟩
def path267 := ⟨(4,3),(3,4),none⟩ :: path266
private theorem h267 : Link path267 g136 := step h266 (by decide) (nextPos (by decide) (by decide))
private def g137 : Game := ⟨p112,0,[]⟩
def path268 := ⟨(3,7),(3,4),none⟩ :: path267
private theorem h268 : Link path268 g137 := step h267 (by decide) (nextPos (by decide) (by decide))
def path269 := ⟨(2,2),(3,4),none⟩ :: path268
private theorem h269 : Link path269 g134 := step h268 (by decide) (nextPos (by decide) (by decide))
private def g138 : Game := ⟨p114,2,[p19,p2]⟩
def path270 := ⟨(2,7),(7,2),none⟩ :: path27
private theorem h270 : Link path270 g138 := step h27 (by decide) (nextPos (by decide) (by decide))
def path271 := ⟨(4,3),(3,4),none⟩ :: path270
private theorem h271 : Link path271 g136 := step h270 (by decide) (nextPos (by decide) (by decide))
def path272 := ⟨(3,7),(3,4),none⟩ :: path271
private theorem h272 : Link path272 g137 := step h271 (by decide) (nextPos (by decide) (by decide))
def path273 := ⟨(2,2),(3,4),none⟩ :: path272
private theorem h273 : Link path273 g134 := step h272 (by decide) (nextPos (by decide) (by decide))
private def p116 := ChessDefenseAdvance.packed 0x9ba780b9cccc0ccc000000000000600000000000a00000006660666635412453 .white true true true true none
private def g139 : Game := ⟨p116,1,[p3]⟩
def path274 := ⟨(2,7),(7,2),none⟩ :: path3
private theorem h274 : Link path274 g139 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g140 : Game := ⟨p115,2,[p116,p3]⟩
def path275 := ⟨(1,0),(2,2),none⟩ :: path274
private theorem h275 : Link path275 g140 := step h274 (by decide) (nextPos (by decide) (by decide))
def path276 := ⟨(3,7),(3,4),none⟩ :: path275
private theorem h276 : Link path276 g137 := step h275 (by decide) (nextPos (by decide) (by decide))
def path277 := ⟨(2,2),(3,4),none⟩ :: path276
private theorem h277 : Link path277 g134 := step h276 (by decide) (nextPos (by decide) (by decide))
private def p117 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000000005006660666835412403 .white true true true true none
private def g141 : Game := ⟨p117,0,[]⟩
def path278 := ⟨(3,4),(0,1),none⟩ :: path5
private theorem h278 : Link path278 g141 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p118 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000000000006660666535412403 .black true true true true none
private def g142 : Game := ⟨p118,0,[]⟩
def path279 := ⟨(2,2),(0,1),none⟩ :: path278
private theorem h279 : Link path279 g142 := step h278 (by decide) (nextPos (by decide) (by decide))
private def p119 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000800000000000005006660666635412403 .white true true true true none
private def g143 : Game := ⟨p119,2,[p5,p4]⟩
def path280 := ⟨(3,4),(0,4),none⟩ :: path5
private theorem h280 : Link path280 g143 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p120 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000800006000000005006660066635412403 .black true true true true (some (3,2))
private def g144 : Game := ⟨p120,0,[]⟩
def path281 := ⟨(3,1),(3,3),none⟩ :: path280
private theorem h281 : Link path281 g144 := step h280 (by decide) (nextPos (by decide) (by decide))
private def p121 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000000005806660666635412403 .white true true true true none
private def g145 : Game := ⟨p121,2,[p5,p4]⟩
def path282 := ⟨(3,4),(1,2),none⟩ :: path5
private theorem h282 : Link path282 g145 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p122 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000000005606660606635412403 .black true true true true none
private def g146 : Game := ⟨p122,0,[]⟩
def path283 := ⟨(2,1),(1,2),none⟩ :: path282
private theorem h283 : Link path283 g146 := step h282 (by decide) (nextPos (by decide) (by decide))
private def p123 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000008000000000000005006660666635412403 .white true true true true none
private def g147 : Game := ⟨p123,2,[p5,p4]⟩
def path284 := ⟨(3,4),(1,4),none⟩ :: path5
private theorem h284 : Link path284 g147 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p124 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000005000000000000000006660666635412403 .black true true true true none
private def g148 : Game := ⟨p124,0,[]⟩
def path285 := ⟨(2,2),(1,4),none⟩ :: path284
private theorem h285 : Link path285 g148 := step h284 (by decide) (nextPos (by decide) (by decide))
private def p125 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000800000005006660666635412403 .white true true true true none
private def g149 : Game := ⟨p125,2,[p5,p4]⟩
def path286 := ⟨(3,4),(2,3),none⟩ :: path5
private theorem h286 : Link path286 g149 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p126 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000400000005006660666635012403 .black true true true true none
private def g150 : Game := ⟨p126,0,[]⟩
def path287 := ⟨(5,0),(2,3),none⟩ :: path286
private theorem h287 : Link path287 g150 := step h286 (by decide) (nextPos (by decide) (by decide))
private def p127 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000080000000000000005006660666635412403 .white true true true true none
private def g151 : Game := ⟨p127,2,[p5,p4]⟩
def path288 := ⟨(3,4),(2,4),none⟩ :: path5
private theorem h288 : Link path288 g151 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p128 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000080000006000000005006660066635412403 .black true true true true (some (3,2))
private def g152 : Game := ⟨p128,0,[]⟩
def path289 := ⟨(3,1),(3,3),none⟩ :: path288
private theorem h289 : Link path289 g152 := step h288 (by decide) (nextPos (by decide) (by decide))
private def p129 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000008000000000000000000000005006660666635412403 .white true true true true none
private def g153 : Game := ⟨p129,2,[p5,p4]⟩
def path290 := ⟨(3,4),(2,5),none⟩ :: path5
private theorem h290 : Link path290 g153 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p130 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000008000000000000006000000005006660066635412403 .black true true true true (some (3,2))
private def g154 : Game := ⟨p130,0,[]⟩
def path291 := ⟨(3,1),(3,3),none⟩ :: path290
private theorem h291 : Link path291 g154 := step h290 (by decide) (nextPos (by decide) (by decide))
private def p131 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000000005006660866635412403 .white true true true true none
private def g155 : Game := ⟨p131,0,[]⟩
def path292 := ⟨(3,4),(3,1),none⟩ :: path5
private theorem h292 : Link path292 g155 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p132 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000000005006660166635402403 .black false true false true none
private def g156 : Game := ⟨p132,0,[]⟩
def path293 := ⟨(4,0),(3,1),none⟩ :: path292
private theorem h293 : Link path293 g156 := step h292 (by decide) (nextPos (by decide) (by decide))
private def p133 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000000085006660666635412403 .white true true true true none
private def g157 : Game := ⟨p133,2,[p5,p4]⟩
def path294 := ⟨(3,4),(3,2),none⟩ :: path5
private theorem h294 : Link path294 g157 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p134 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000000045006660666635012403 .black true true true true none
private def g158 : Game := ⟨p134,0,[]⟩
def path295 := ⟨(5,0),(3,2),none⟩ :: path294
private theorem h295 : Link path295 g158 := step h294 (by decide) (nextPos (by decide) (by decide))
private def p135 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000008000000005006660666635412403 .white true true true true none
private def g159 : Game := ⟨p135,2,[p5,p4]⟩
def path296 := ⟨(3,4),(3,3),none⟩ :: path5
private theorem h296 : Link path296 g159 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p136 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000008000005005006660666630412403 .black true true true true none
private def g160 : Game := ⟨p136,3,[p135,p5,p4]⟩
def path297 := ⟨(6,0),(5,2),none⟩ :: path296
private theorem h297 : Link path297 g160 := step h296 (by decide) (nextPos (by decide) (by decide))
private def p137 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000080000000000000000000000005006660666635412403 .white true true true true none
private def g161 : Game := ⟨p137,2,[p5,p4]⟩
def path298 := ⟨(3,4),(3,5),none⟩ :: path5
private theorem h298 : Link path298 g161 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p138 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000080000000000000006000000005006660066635412403 .black true true true true (some (3,2))
private def g162 : Game := ⟨p138,0,[]⟩
def path299 := ⟨(3,1),(3,3),none⟩ :: path298
private theorem h299 : Link path299 g162 := step h298 (by decide) (nextPos (by decide) (by decide))
private def p139 := ChessDefenseAdvance.packed 0x9ba70ab9cccc8ccc000000000000000000000000000005006660666635412403 .white true true true true none
private def g163 : Game := ⟨p139,2,[p5,p4]⟩
def path300 := ⟨(3,4),(3,6),none⟩ :: path5
private theorem h300 : Link path300 g163 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p140 := ChessDefenseAdvance.packed 0x9ba70ab9cccc8ccc000000000000000000006000000005006660066635412403 .black true true true true (some (3,2))
private def g164 : Game := ⟨p140,0,[]⟩
def path301 := ⟨(3,1),(3,3),none⟩ :: path300
private theorem h301 : Link path301 g164 := step h300 (by decide) (nextPos (by decide) (by decide))
private def p141 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0ccc000000000000000000000000000005006660666635412403 .white true true true true none
private def g165 : Game := ⟨p141,2,[p5,p4]⟩
def path302 := ⟨(3,4),(3,7),none⟩ :: path5
private theorem h302 : Link path302 g165 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p142 := ChessDefenseAdvance.packed 0x9ba78ab9cccc0ccc000000000000000000006000000005006660066635412403 .black true true true true (some (3,2))
private def g166 : Game := ⟨p142,0,[]⟩
def path303 := ⟨(3,1),(3,3),none⟩ :: path302
private theorem h303 : Link path303 g166 := step h302 (by decide) (nextPos (by decide) (by decide))
private def p143 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000080000000005006660666635412403 .white true true true true none
private def g167 : Game := ⟨p143,2,[p5,p4]⟩
def path304 := ⟨(3,4),(4,3),none⟩ :: path5
private theorem h304 : Link path304 g167 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p144 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000050000000000006660666635412403 .black true true true true none
private def g168 : Game := ⟨p144,0,[]⟩
def path305 := ⟨(2,2),(4,3),none⟩ :: path304
private theorem h305 : Link path305 g168 := step h304 (by decide) (nextPos (by decide) (by decide))
private def p145 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000008000000000000000005006660666635412403 .white true true true true none
private def g169 : Game := ⟨p145,2,[p5,p4]⟩
def path306 := ⟨(3,4),(4,4),none⟩ :: path5
private theorem h306 : Link path306 g169 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p146 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000008000000000000000005006664666635012403 .black true true true true none
private def g170 : Game := ⟨p146,3,[p145,p5,p4]⟩
def path307 := ⟨(5,0),(4,1),none⟩ :: path306
private theorem h307 : Link path307 g170 := step h306 (by decide) (nextPos (by decide) (by decide))
private def p147 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000800000000000000000000000005006660666635412403 .white true true true true none
private def g171 : Game := ⟨p147,2,[p5,p4]⟩
def path308 := ⟨(3,4),(4,5),none⟩ :: path5
private theorem h308 : Link path308 g171 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p148 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000800000000000000000000000005006664666635012403 .black true true true true none
private def g172 : Game := ⟨p148,3,[p147,p5,p4]⟩
def path309 := ⟨(5,0),(4,1),none⟩ :: path308
private theorem h309 : Link path309 g172 := step h308 (by decide) (nextPos (by decide) (by decide))
private def p149 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000008005006660666635412403 .white true true true true none
private def g173 : Game := ⟨p149,2,[p5,p4]⟩
def path310 := ⟨(3,4),(5,2),none⟩ :: path5
private theorem h310 : Link path310 g173 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p150 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000005005006660666630412403 .black true true true true none
private def g174 : Game := ⟨p150,0,[]⟩
def path311 := ⟨(6,0),(5,2),none⟩ :: path310
private theorem h311 : Link path311 g174 := step h310 (by decide) (nextPos (by decide) (by decide))
private def p151 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000080000000000000000005006660666635412403 .white true true true true none
private def g175 : Game := ⟨p151,2,[p5,p4]⟩
def path312 := ⟨(3,4),(5,4),none⟩ :: path5
private theorem h312 : Link path312 g175 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p152 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000080000000006000000005006660066635412403 .black true true true true (some (3,2))
private def g176 : Game := ⟨p152,0,[]⟩
def path313 := ⟨(3,1),(3,3),none⟩ :: path312
private theorem h313 : Link path313 g176 := step h312 (by decide) (nextPos (by decide) (by decide))
private def p153 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000000005006860666635412403 .white true true true true none
private def g177 : Game := ⟨p153,0,[]⟩
def path314 := ⟨(3,4),(6,1),none⟩ :: path5
private theorem h314 : Link path314 g177 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p154 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000000005006460666635012403 .black true true true true none
private def g178 : Game := ⟨p154,0,[]⟩
def path315 := ⟨(5,0),(6,1),none⟩ :: path314
private theorem h315 : Link path315 g178 := step h314 (by decide) (nextPos (by decide) (by decide))
private def p155 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000800000000000000000005006660666635412403 .white true true true true none
private def g179 : Game := ⟨p155,2,[p5,p4]⟩
def path316 := ⟨(3,4),(6,4),none⟩ :: path5
private theorem h316 : Link path316 g179 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p156 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000800000000000400000005006660666635012403 .black true true true true none
private def g180 : Game := ⟨p156,3,[p155,p5,p4]⟩
def path317 := ⟨(5,0),(2,3),none⟩ :: path316
private theorem h317 : Link path317 g180 := step h316 (by decide) (nextPos (by decide) (by decide))
private def p157 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000008000000000000000000005006660666635412403 .white true true true true none
private def g181 : Game := ⟨p157,2,[p5,p4]⟩
def path318 := ⟨(3,4),(7,4),none⟩ :: path5
private theorem h318 : Link path318 g181 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p158 := ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000002000000000000000000005006660666635410403 .black true true true true none
private def g182 : Game := ⟨p158,0,[]⟩
def path319 := ⟨(3,0),(7,4),none⟩ :: path318
private theorem h319 : Link path319 g182 := step h318 (by decide) (nextPos (by decide) (by decide))
private def p159 := ChessDefenseAdvance.packed 0x9ba70ab9ccc00ccc00000000000c800000000000000005006660666635412403 .white true true true true (some (4,5))
private def g183 : Game := ⟨p159,0,[]⟩
def path320 := ⟨(4,6),(4,4),none⟩ :: path5
private theorem h320 : Link path320 g183 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p160 := ChessDefenseAdvance.packed 0x9ba70ab9ccc00ccc00000000000c500000000000000000006660666635412403 .black true true true true none
private def g184 : Game := ⟨p160,0,[]⟩
def path321 := ⟨(2,2),(3,4),none⟩ :: path320
private theorem h321 : Link path321 g184 := step h320 (by decide) (nextPos (by decide) (by decide))
private def p161 := ChessDefenseAdvance.packed 0x9ba78ab9ccc00ccc00000000000cc00000060000000005006660666635412403 .white true true true true (some (4,5))
private def g185 : Game := ⟨p161,0,[]⟩
def path322 := ⟨(4,6),(4,4),none⟩ :: path16
private theorem h322 : Link path322 g185 := step h16 (by decide) (nextPos (by decide) (by decide))
private def p162 := ChessDefenseAdvance.packed 0x9ba78ab9ccc00ccc00000000000c600000000000000005006660666635412403 .black true true true true none
private def g186 : Game := ⟨p162,0,[]⟩
def path323 := ⟨(4,3),(3,4),none⟩ :: path322
private theorem h323 : Link path323 g186 := step h322 (by decide) (nextPos (by decide) (by decide))
private def p163 := ChessDefenseAdvance.packed 0x9ba70ab9ccc00ccc00000000000c800000000000000005006660666635412403 .white true true true true none
private def g187 : Game := ⟨p163,0,[]⟩
def path324 := ⟨(3,7),(3,4),none⟩ :: path323
private theorem h324 : Link path324 g187 := step h323 (by decide) (nextPos (by decide) (by decide))
def path325 := ⟨(2,2),(3,4),none⟩ :: path324
private theorem h325 : Link path325 g184 := step h324 (by decide) (nextPos (by decide) (by decide))
private def p164 := ChessDefenseAdvance.packed 0x9ba78ab9ccc0cccc00000000000c000000000000000005006666666635412403 .white true true true true (some (4,5))
private def g188 : Game := ⟨p164,0,[]⟩
def path326 := ⟨(4,6),(4,4),none⟩ :: path8
private theorem h326 : Link path326 g188 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p165 := ChessDefenseAdvance.packed 0x9ba78ab9ccc0cccc00000000000c000000060000000005006660666635412403 .black true true true true (some (4,2))
private def g189 : Game := ⟨p165,0,[]⟩
def path327 := ⟨(4,1),(4,3),none⟩ :: path326
private theorem h327 : Link path327 g189 := step h326 (by decide) (nextPos (by decide) (by decide))
private def p166 := ChessDefenseAdvance.packed 0x9ba78ab9ccc00ccc00000000000cc00000060000000005006660666635412403 .white true true true true (some (3,5))
private def g190 : Game := ⟨p166,0,[]⟩
def path328 := ⟨(3,6),(3,4),none⟩ :: path327
private theorem h328 : Link path328 g190 := step h327 (by decide) (nextPos (by decide) (by decide))
def path329 := ⟨(4,3),(3,4),none⟩ :: path328
private theorem h329 : Link path329 g186 := step h328 (by decide) (nextPos (by decide) (by decide))
def path330 := ⟨(3,7),(3,4),none⟩ :: path329
private theorem h330 : Link path330 g187 := step h329 (by decide) (nextPos (by decide) (by decide))
def path331 := ⟨(2,2),(3,4),none⟩ :: path330
private theorem h331 : Link path331 g184 := step h330 (by decide) (nextPos (by decide) (by decide))
def path332 := ⟨(4,6),(4,4),none⟩ :: path27
private theorem h332 : Link path332 g185 := step h27 (by decide) (nextPos (by decide) (by decide))
def path333 := ⟨(4,3),(3,4),none⟩ :: path332
private theorem h333 : Link path333 g186 := step h332 (by decide) (nextPos (by decide) (by decide))
def path334 := ⟨(3,7),(3,4),none⟩ :: path333
private theorem h334 : Link path334 g187 := step h333 (by decide) (nextPos (by decide) (by decide))
def path335 := ⟨(2,2),(3,4),none⟩ :: path334
private theorem h335 : Link path335 g184 := step h334 (by decide) (nextPos (by decide) (by decide))
private def p167 := ChessDefenseAdvance.packed 0x9ba78ab9ccc00ccc00000000000c600000000000000000006660666635412453 .white true true true true (some (4,5))
private def g191 : Game := ⟨p167,0,[]⟩
def path336 := ⟨(4,6),(4,4),none⟩ :: path3
private theorem h336 : Link path336 g191 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g192 : Game := ⟨p162,1,[p167]⟩
def path337 := ⟨(1,0),(2,2),none⟩ :: path336
private theorem h337 : Link path337 g192 := step h336 (by decide) (nextPos (by decide) (by decide))
def path338 := ⟨(3,7),(3,4),none⟩ :: path337
private theorem h338 : Link path338 g187 := step h337 (by decide) (nextPos (by decide) (by decide))
def path339 := ⟨(2,2),(3,4),none⟩ :: path338
private theorem h339 : Link path339 g184 := step h338 (by decide) (nextPos (by decide) (by decide))
private def p168 := ChessDefenseAdvance.packed 0x9ba78ab9ccc0cccc00000000000c000000060000000000006660666635412453 .white true true true true (some (4,5))
private def g193 : Game := ⟨p168,0,[]⟩
def path340 := ⟨(4,6),(4,4),none⟩ :: path1
private theorem h340 : Link path340 g193 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p169 := ChessDefenseAdvance.packed 0x9ba78ab9ccc0cccc00000000000c000000060000000005006660666635412403 .black true true true true none
private def g194 : Game := ⟨p169,1,[p168]⟩
def path341 := ⟨(1,0),(2,2),none⟩ :: path340
private theorem h341 : Link path341 g194 := step h340 (by decide) (nextPos (by decide) (by decide))
def path342 := ⟨(3,6),(3,4),none⟩ :: path341
private theorem h342 : Link path342 g190 := step h341 (by decide) (nextPos (by decide) (by decide))
def path343 := ⟨(4,3),(3,4),none⟩ :: path342
private theorem h343 : Link path343 g186 := step h342 (by decide) (nextPos (by decide) (by decide))
def path344 := ⟨(3,7),(3,4),none⟩ :: path343
private theorem h344 : Link path344 g187 := step h343 (by decide) (nextPos (by decide) (by decide))
def path345 := ⟨(2,2),(3,4),none⟩ :: path344
private theorem h345 : Link path345 g184 := step h344 (by decide) (nextPos (by decide) (by decide))
private def p170 := ChessDefenseAdvance.packed 0x9ba70ab9ccc00ccc000c00000000800000000000000005006660666635412403 .white true true true true none
private def g195 : Game := ⟨p170,0,[]⟩
def path346 := ⟨(4,6),(4,5),none⟩ :: path5
private theorem h346 : Link path346 g195 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p171 := ChessDefenseAdvance.packed 0x9ba70ab9ccc00ccc000c00000000500000000000000000006660666635412403 .black true true true true none
private def g196 : Game := ⟨p171,0,[]⟩
def path347 := ⟨(2,2),(3,4),none⟩ :: path346
private theorem h347 : Link path347 g196 := step h346 (by decide) (nextPos (by decide) (by decide))
private def p172 := ChessDefenseAdvance.packed 0x9ba78ab9ccc00ccc000c00000000c00000060000000005006660666635412403 .white true true true true none
private def g197 : Game := ⟨p172,0,[]⟩
def path348 := ⟨(4,6),(4,5),none⟩ :: path16
private theorem h348 : Link path348 g197 := step h16 (by decide) (nextPos (by decide) (by decide))
private def p173 := ChessDefenseAdvance.packed 0x9ba78ab9ccc00ccc000c00000000600000000000000005006660666635412403 .black true true true true none
private def g198 : Game := ⟨p173,0,[]⟩
def path349 := ⟨(4,3),(3,4),none⟩ :: path348
private theorem h349 : Link path349 g198 := step h348 (by decide) (nextPos (by decide) (by decide))
def path350 := ⟨(3,7),(3,4),none⟩ :: path349
private theorem h350 : Link path350 g195 := step h349 (by decide) (nextPos (by decide) (by decide))
def path351 := ⟨(2,2),(3,4),none⟩ :: path350
private theorem h351 : Link path351 g196 := step h350 (by decide) (nextPos (by decide) (by decide))
private def p174 := ChessDefenseAdvance.packed 0x9ba78ab9ccc0cccc000c00000000000000000000000005006666666635412403 .white true true true true none
private def g199 : Game := ⟨p174,0,[]⟩
def path352 := ⟨(4,6),(4,5),none⟩ :: path8
private theorem h352 : Link path352 g199 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p175 := ChessDefenseAdvance.packed 0x9ba78ab9ccc0cccc000c00000000000000060000000005006660666635412403 .black true true true true (some (4,2))
private def g200 : Game := ⟨p175,0,[]⟩
def path353 := ⟨(4,1),(4,3),none⟩ :: path352
private theorem h353 : Link path353 g200 := step h352 (by decide) (nextPos (by decide) (by decide))
private def p176 := ChessDefenseAdvance.packed 0x9ba78ab9ccc00ccc000c00000000c00000060000000005006660666635412403 .white true true true true (some (3,5))
private def g201 : Game := ⟨p176,0,[]⟩
def path354 := ⟨(3,6),(3,4),none⟩ :: path353
private theorem h354 : Link path354 g201 := step h353 (by decide) (nextPos (by decide) (by decide))
def path355 := ⟨(4,3),(3,4),none⟩ :: path354
private theorem h355 : Link path355 g198 := step h354 (by decide) (nextPos (by decide) (by decide))
def path356 := ⟨(3,7),(3,4),none⟩ :: path355
private theorem h356 : Link path356 g195 := step h355 (by decide) (nextPos (by decide) (by decide))
def path357 := ⟨(2,2),(3,4),none⟩ :: path356
private theorem h357 : Link path357 g196 := step h356 (by decide) (nextPos (by decide) (by decide))
def path358 := ⟨(4,6),(4,5),none⟩ :: path27
private theorem h358 : Link path358 g197 := step h27 (by decide) (nextPos (by decide) (by decide))
def path359 := ⟨(4,3),(3,4),none⟩ :: path358
private theorem h359 : Link path359 g198 := step h358 (by decide) (nextPos (by decide) (by decide))
def path360 := ⟨(3,7),(3,4),none⟩ :: path359
private theorem h360 : Link path360 g195 := step h359 (by decide) (nextPos (by decide) (by decide))
def path361 := ⟨(2,2),(3,4),none⟩ :: path360
private theorem h361 : Link path361 g196 := step h360 (by decide) (nextPos (by decide) (by decide))
private def p177 := ChessDefenseAdvance.packed 0x9ba78ab9ccc00ccc000c00000000600000000000000000006660666635412453 .white true true true true none
private def g202 : Game := ⟨p177,0,[]⟩
def path362 := ⟨(4,6),(4,5),none⟩ :: path3
private theorem h362 : Link path362 g202 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g203 : Game := ⟨p173,1,[p177]⟩
def path363 := ⟨(1,0),(2,2),none⟩ :: path362
private theorem h363 : Link path363 g203 := step h362 (by decide) (nextPos (by decide) (by decide))
def path364 := ⟨(3,7),(3,4),none⟩ :: path363
private theorem h364 : Link path364 g195 := step h363 (by decide) (nextPos (by decide) (by decide))
def path365 := ⟨(2,2),(3,4),none⟩ :: path364
private theorem h365 : Link path365 g196 := step h364 (by decide) (nextPos (by decide) (by decide))
private def p178 := ChessDefenseAdvance.packed 0x9ba78ab9ccc0cccc000c00000000000000060000000000006660666635412453 .white true true true true none
private def g204 : Game := ⟨p178,0,[]⟩
def path366 := ⟨(4,6),(4,5),none⟩ :: path1
private theorem h366 : Link path366 g204 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p179 := ChessDefenseAdvance.packed 0x9ba78ab9ccc0cccc000c00000000000000060000000005006660666635412403 .black true true true true none
private def g205 : Game := ⟨p179,1,[p178]⟩
def path367 := ⟨(1,0),(2,2),none⟩ :: path366
private theorem h367 : Link path367 g205 := step h366 (by decide) (nextPos (by decide) (by decide))
def path368 := ⟨(3,6),(3,4),none⟩ :: path367
private theorem h368 : Link path368 g201 := step h367 (by decide) (nextPos (by decide) (by decide))
def path369 := ⟨(4,3),(3,4),none⟩ :: path368
private theorem h369 : Link path369 g198 := step h368 (by decide) (nextPos (by decide) (by decide))
def path370 := ⟨(3,7),(3,4),none⟩ :: path369
private theorem h370 : Link path370 g195 := step h369 (by decide) (nextPos (by decide) (by decide))
def path371 := ⟨(2,2),(3,4),none⟩ :: path370
private theorem h371 : Link path371 g196 := step h370 (by decide) (nextPos (by decide) (by decide))
private def p180 := ChessDefenseAdvance.packed 0x9ba00ab9cccc7ccc000000000000800000000000000005006660666635412403 .white true false true false none
private def g206 : Game := ⟨p180,2,[p5,p4]⟩
def path372 := ⟨(4,7),(3,6),none⟩ :: path5
private theorem h372 : Link path372 g206 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p181 := ChessDefenseAdvance.packed 0x9ba00ab9cccc7ccc000000000000500000000000000000006660666635412403 .black true false true false none
private def g207 : Game := ⟨p181,0,[]⟩
def path373 := ⟨(2,2),(3,4),none⟩ :: path372
private theorem h373 : Link path373 g207 := step h372 (by decide) (nextPos (by decide) (by decide))
private def p182 := ChessDefenseAdvance.packed 0x9ba07ab9cccc0ccc000000000000800000000000000005006660666635412403 .white true false true false none
private def g208 : Game := ⟨p182,2,[p5,p4]⟩
def path374 := ⟨(4,7),(3,7),none⟩ :: path5
private theorem h374 : Link path374 g208 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p183 := ChessDefenseAdvance.packed 0x9ba07ab9cccc0ccc000000000000500000000000000000006660666635412403 .black true false true false none
private def g209 : Game := ⟨p183,0,[]⟩
def path375 := ⟨(2,2),(3,4),none⟩ :: path374
private theorem h375 : Link path375 g209 := step h374 (by decide) (nextPos (by decide) (by decide))
private def p184 := ChessDefenseAdvance.packed 0x9ba70ab9cc0c0ccc0000000000c0800000000000000005006660666635412403 .white true true true true (some (5,5))
private def g210 : Game := ⟨p184,0,[]⟩
def path376 := ⟨(5,6),(5,4),none⟩ :: path5
private theorem h376 : Link path376 g210 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p185 := ChessDefenseAdvance.packed 0x9ba70ab9cc0c0ccc0000000000c0500000000000000000006660666635412403 .black true true true true none
private def g211 : Game := ⟨p185,0,[]⟩
def path377 := ⟨(2,2),(3,4),none⟩ :: path376
private theorem h377 : Link path377 g211 := step h376 (by decide) (nextPos (by decide) (by decide))
private def p186 := ChessDefenseAdvance.packed 0x9ba78ab9cc0c0ccc0000000000c0c00000060000000005006660666635412403 .white true true true true (some (5,5))
private def g212 : Game := ⟨p186,0,[]⟩
def path378 := ⟨(5,6),(5,4),none⟩ :: path16
private theorem h378 : Link path378 g212 := step h16 (by decide) (nextPos (by decide) (by decide))
private def p187 := ChessDefenseAdvance.packed 0x9ba78ab9cc0c0ccc0000000000c0600000000000000005006660666635412403 .black true true true true none
private def g213 : Game := ⟨p187,0,[]⟩
def path379 := ⟨(4,3),(3,4),none⟩ :: path378
private theorem h379 : Link path379 g213 := step h378 (by decide) (nextPos (by decide) (by decide))
private def p188 := ChessDefenseAdvance.packed 0x9ba70ab9cc0c0ccc0000000000c0800000000000000005006660666635412403 .white true true true true none
private def g214 : Game := ⟨p188,0,[]⟩
def path380 := ⟨(3,7),(3,4),none⟩ :: path379
private theorem h380 : Link path380 g214 := step h379 (by decide) (nextPos (by decide) (by decide))
def path381 := ⟨(2,2),(3,4),none⟩ :: path380
private theorem h381 : Link path381 g211 := step h380 (by decide) (nextPos (by decide) (by decide))
private def p189 := ChessDefenseAdvance.packed 0x9ba78ab9cc0ccccc0000000000c0000000000000000005006666666635412403 .white true true true true (some (5,5))
private def g215 : Game := ⟨p189,0,[]⟩
def path382 := ⟨(5,6),(5,4),none⟩ :: path8
private theorem h382 : Link path382 g215 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p190 := ChessDefenseAdvance.packed 0x9ba78ab9cc0ccccc0000000000c0000000060000000005006660666635412403 .black true true true true (some (4,2))
private def g216 : Game := ⟨p190,0,[]⟩
def path383 := ⟨(4,1),(4,3),none⟩ :: path382
private theorem h383 : Link path383 g216 := step h382 (by decide) (nextPos (by decide) (by decide))
private def p191 := ChessDefenseAdvance.packed 0x9ba78ab9cc0c0ccc0000000000c0c00000060000000005006660666635412403 .white true true true true (some (3,5))
private def g217 : Game := ⟨p191,0,[]⟩
def path384 := ⟨(3,6),(3,4),none⟩ :: path383
private theorem h384 : Link path384 g217 := step h383 (by decide) (nextPos (by decide) (by decide))
def path385 := ⟨(4,3),(3,4),none⟩ :: path384
private theorem h385 : Link path385 g213 := step h384 (by decide) (nextPos (by decide) (by decide))
def path386 := ⟨(3,7),(3,4),none⟩ :: path385
private theorem h386 : Link path386 g214 := step h385 (by decide) (nextPos (by decide) (by decide))
def path387 := ⟨(2,2),(3,4),none⟩ :: path386
private theorem h387 : Link path387 g211 := step h386 (by decide) (nextPos (by decide) (by decide))
def path388 := ⟨(5,6),(5,4),none⟩ :: path27
private theorem h388 : Link path388 g212 := step h27 (by decide) (nextPos (by decide) (by decide))
def path389 := ⟨(4,3),(3,4),none⟩ :: path388
private theorem h389 : Link path389 g213 := step h388 (by decide) (nextPos (by decide) (by decide))
def path390 := ⟨(3,7),(3,4),none⟩ :: path389
private theorem h390 : Link path390 g214 := step h389 (by decide) (nextPos (by decide) (by decide))
def path391 := ⟨(2,2),(3,4),none⟩ :: path390
private theorem h391 : Link path391 g211 := step h390 (by decide) (nextPos (by decide) (by decide))
private def p192 := ChessDefenseAdvance.packed 0x9ba78ab9cc0c0ccc0000000000c0600000000000000000006660666635412453 .white true true true true (some (5,5))
private def g218 : Game := ⟨p192,0,[]⟩
def path392 := ⟨(5,6),(5,4),none⟩ :: path3
private theorem h392 : Link path392 g218 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g219 : Game := ⟨p187,1,[p192]⟩
def path393 := ⟨(1,0),(2,2),none⟩ :: path392
private theorem h393 : Link path393 g219 := step h392 (by decide) (nextPos (by decide) (by decide))
def path394 := ⟨(3,7),(3,4),none⟩ :: path393
private theorem h394 : Link path394 g214 := step h393 (by decide) (nextPos (by decide) (by decide))
def path395 := ⟨(2,2),(3,4),none⟩ :: path394
private theorem h395 : Link path395 g211 := step h394 (by decide) (nextPos (by decide) (by decide))
private def p193 := ChessDefenseAdvance.packed 0x9ba78ab9cc0ccccc0000000000c0000000060000000000006660666635412453 .white true true true true (some (5,5))
private def g220 : Game := ⟨p193,0,[]⟩
def path396 := ⟨(5,6),(5,4),none⟩ :: path1
private theorem h396 : Link path396 g220 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p194 := ChessDefenseAdvance.packed 0x9ba78ab9cc0ccccc0000000000c0000000060000000005006660666635412403 .black true true true true none
private def g221 : Game := ⟨p194,1,[p193]⟩
def path397 := ⟨(1,0),(2,2),none⟩ :: path396
private theorem h397 : Link path397 g221 := step h396 (by decide) (nextPos (by decide) (by decide))
def path398 := ⟨(3,6),(3,4),none⟩ :: path397
private theorem h398 : Link path398 g217 := step h397 (by decide) (nextPos (by decide) (by decide))
def path399 := ⟨(4,3),(3,4),none⟩ :: path398
private theorem h399 : Link path399 g213 := step h398 (by decide) (nextPos (by decide) (by decide))
def path400 := ⟨(3,7),(3,4),none⟩ :: path399
private theorem h400 : Link path400 g214 := step h399 (by decide) (nextPos (by decide) (by decide))
def path401 := ⟨(2,2),(3,4),none⟩ :: path400
private theorem h401 : Link path401 g211 := step h400 (by decide) (nextPos (by decide) (by decide))
private def p195 := ChessDefenseAdvance.packed 0x9ba70ab9cc0c0ccc00c000000000800000000000000005006660666635412403 .white true true true true none
private def g222 : Game := ⟨p195,0,[]⟩
def path402 := ⟨(5,6),(5,5),none⟩ :: path5
private theorem h402 : Link path402 g222 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p196 := ChessDefenseAdvance.packed 0x9ba70ab9cc0c0ccc00c000000000500000000000000000006660666635412403 .black true true true true none
private def g223 : Game := ⟨p196,0,[]⟩
def path403 := ⟨(2,2),(3,4),none⟩ :: path402
private theorem h403 : Link path403 g223 := step h402 (by decide) (nextPos (by decide) (by decide))
private def p197 := ChessDefenseAdvance.packed 0x9ba78ab9cc0c0ccc00c000000000c00000060000000005006660666635412403 .white true true true true none
private def g224 : Game := ⟨p197,0,[]⟩
def path404 := ⟨(5,6),(5,5),none⟩ :: path16
private theorem h404 : Link path404 g224 := step h16 (by decide) (nextPos (by decide) (by decide))
private def p198 := ChessDefenseAdvance.packed 0x9ba78ab9cc0c0ccc00c000000000600000000000000005006660666635412403 .black true true true true none
private def g225 : Game := ⟨p198,0,[]⟩
def path405 := ⟨(4,3),(3,4),none⟩ :: path404
private theorem h405 : Link path405 g225 := step h404 (by decide) (nextPos (by decide) (by decide))
def path406 := ⟨(3,7),(3,4),none⟩ :: path405
private theorem h406 : Link path406 g222 := step h405 (by decide) (nextPos (by decide) (by decide))
def path407 := ⟨(2,2),(3,4),none⟩ :: path406
private theorem h407 : Link path407 g223 := step h406 (by decide) (nextPos (by decide) (by decide))
private def p199 := ChessDefenseAdvance.packed 0x9ba78ab9cc0ccccc00c000000000000000000000000005006666666635412403 .white true true true true none
private def g226 : Game := ⟨p199,0,[]⟩
def path408 := ⟨(5,6),(5,5),none⟩ :: path8
private theorem h408 : Link path408 g226 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p200 := ChessDefenseAdvance.packed 0x9ba78ab9cc0ccccc00c000000000000000060000000005006660666635412403 .black true true true true (some (4,2))
private def g227 : Game := ⟨p200,0,[]⟩
def path409 := ⟨(4,1),(4,3),none⟩ :: path408
private theorem h409 : Link path409 g227 := step h408 (by decide) (nextPos (by decide) (by decide))
private def p201 := ChessDefenseAdvance.packed 0x9ba78ab9cc0c0ccc00c000000000c00000060000000005006660666635412403 .white true true true true (some (3,5))
private def g228 : Game := ⟨p201,0,[]⟩
def path410 := ⟨(3,6),(3,4),none⟩ :: path409
private theorem h410 : Link path410 g228 := step h409 (by decide) (nextPos (by decide) (by decide))
def path411 := ⟨(4,3),(3,4),none⟩ :: path410
private theorem h411 : Link path411 g225 := step h410 (by decide) (nextPos (by decide) (by decide))
def path412 := ⟨(3,7),(3,4),none⟩ :: path411
private theorem h412 : Link path412 g222 := step h411 (by decide) (nextPos (by decide) (by decide))
def path413 := ⟨(2,2),(3,4),none⟩ :: path412
private theorem h413 : Link path413 g223 := step h412 (by decide) (nextPos (by decide) (by decide))
def path414 := ⟨(5,6),(5,5),none⟩ :: path27
private theorem h414 : Link path414 g224 := step h27 (by decide) (nextPos (by decide) (by decide))
def path415 := ⟨(4,3),(3,4),none⟩ :: path414
private theorem h415 : Link path415 g225 := step h414 (by decide) (nextPos (by decide) (by decide))
def path416 := ⟨(3,7),(3,4),none⟩ :: path415
private theorem h416 : Link path416 g222 := step h415 (by decide) (nextPos (by decide) (by decide))
def path417 := ⟨(2,2),(3,4),none⟩ :: path416
private theorem h417 : Link path417 g223 := step h416 (by decide) (nextPos (by decide) (by decide))
private def p202 := ChessDefenseAdvance.packed 0x9ba78ab9cc0c0ccc00c000000000600000000000000000006660666635412453 .white true true true true none
private def g229 : Game := ⟨p202,0,[]⟩
def path418 := ⟨(5,6),(5,5),none⟩ :: path3
private theorem h418 : Link path418 g229 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g230 : Game := ⟨p198,1,[p202]⟩
def path419 := ⟨(1,0),(2,2),none⟩ :: path418
private theorem h419 : Link path419 g230 := step h418 (by decide) (nextPos (by decide) (by decide))
def path420 := ⟨(3,7),(3,4),none⟩ :: path419
private theorem h420 : Link path420 g222 := step h419 (by decide) (nextPos (by decide) (by decide))
def path421 := ⟨(2,2),(3,4),none⟩ :: path420
private theorem h421 : Link path421 g223 := step h420 (by decide) (nextPos (by decide) (by decide))
private def p203 := ChessDefenseAdvance.packed 0x9ba78ab9cc0ccccc00c000000000000000060000000000006660666635412453 .white true true true true none
private def g231 : Game := ⟨p203,0,[]⟩
def path422 := ⟨(5,6),(5,5),none⟩ :: path1
private theorem h422 : Link path422 g231 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p204 := ChessDefenseAdvance.packed 0x9ba78ab9cc0ccccc00c000000000000000060000000005006660666635412403 .black true true true true none
private def g232 : Game := ⟨p204,1,[p203]⟩
def path423 := ⟨(1,0),(2,2),none⟩ :: path422
private theorem h423 : Link path423 g232 := step h422 (by decide) (nextPos (by decide) (by decide))
def path424 := ⟨(3,6),(3,4),none⟩ :: path423
private theorem h424 : Link path424 g228 := step h423 (by decide) (nextPos (by decide) (by decide))
def path425 := ⟨(4,3),(3,4),none⟩ :: path424
private theorem h425 : Link path425 g225 := step h424 (by decide) (nextPos (by decide) (by decide))
def path426 := ⟨(3,7),(3,4),none⟩ :: path425
private theorem h426 : Link path426 g222 := step h425 (by decide) (nextPos (by decide) (by decide))
def path427 := ⟨(2,2),(3,4),none⟩ :: path426
private theorem h427 : Link path427 g223 := step h426 (by decide) (nextPos (by decide) (by decide))
private def p205 := ChessDefenseAdvance.packed 0x9ba70ab9c0cc0ccc000000000c00800000000000000005006660666635412403 .white true true true true (some (6,5))
private def g233 : Game := ⟨p205,0,[]⟩
def path428 := ⟨(6,6),(6,4),none⟩ :: path5
private theorem h428 : Link path428 g233 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p206 := ChessDefenseAdvance.packed 0x9ba70ab9c0cc0ccc000000000c00500000000000000000006660666635412403 .black true true true true none
private def g234 : Game := ⟨p206,0,[]⟩
def path429 := ⟨(2,2),(3,4),none⟩ :: path428
private theorem h429 : Link path429 g234 := step h428 (by decide) (nextPos (by decide) (by decide))
private def p207 := ChessDefenseAdvance.packed 0x9ba78ab9c0cc0ccc000000000c00c00000060000000005006660666635412403 .white true true true true (some (6,5))
private def g235 : Game := ⟨p207,0,[]⟩
def path430 := ⟨(6,6),(6,4),none⟩ :: path16
private theorem h430 : Link path430 g235 := step h16 (by decide) (nextPos (by decide) (by decide))
private def p208 := ChessDefenseAdvance.packed 0x9ba78ab9c0cc0ccc000000000c00600000000000000005006660666635412403 .black true true true true none
private def g236 : Game := ⟨p208,0,[]⟩
def path431 := ⟨(4,3),(3,4),none⟩ :: path430
private theorem h431 : Link path431 g236 := step h430 (by decide) (nextPos (by decide) (by decide))
private def p209 := ChessDefenseAdvance.packed 0x9ba70ab9c0cc0ccc000000000c00800000000000000005006660666635412403 .white true true true true none
private def g237 : Game := ⟨p209,0,[]⟩
def path432 := ⟨(3,7),(3,4),none⟩ :: path431
private theorem h432 : Link path432 g237 := step h431 (by decide) (nextPos (by decide) (by decide))
def path433 := ⟨(2,2),(3,4),none⟩ :: path432
private theorem h433 : Link path433 g234 := step h432 (by decide) (nextPos (by decide) (by decide))
private def p210 := ChessDefenseAdvance.packed 0x9ba78ab9c0cccccc000000000c00000000000000000005006666666635412403 .white true true true true (some (6,5))
private def g238 : Game := ⟨p210,0,[]⟩
def path434 := ⟨(6,6),(6,4),none⟩ :: path8
private theorem h434 : Link path434 g238 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p211 := ChessDefenseAdvance.packed 0x9ba78ab9c0cccccc000000000c00000000060000000005006660666635412403 .black true true true true (some (4,2))
private def g239 : Game := ⟨p211,0,[]⟩
def path435 := ⟨(4,1),(4,3),none⟩ :: path434
private theorem h435 : Link path435 g239 := step h434 (by decide) (nextPos (by decide) (by decide))
private def p212 := ChessDefenseAdvance.packed 0x9ba78ab9c0cc0ccc000000000c00c00000060000000005006660666635412403 .white true true true true (some (3,5))
private def g240 : Game := ⟨p212,0,[]⟩
def path436 := ⟨(3,6),(3,4),none⟩ :: path435
private theorem h436 : Link path436 g240 := step h435 (by decide) (nextPos (by decide) (by decide))
def path437 := ⟨(4,3),(3,4),none⟩ :: path436
private theorem h437 : Link path437 g236 := step h436 (by decide) (nextPos (by decide) (by decide))
def path438 := ⟨(3,7),(3,4),none⟩ :: path437
private theorem h438 : Link path438 g237 := step h437 (by decide) (nextPos (by decide) (by decide))
def path439 := ⟨(2,2),(3,4),none⟩ :: path438
private theorem h439 : Link path439 g234 := step h438 (by decide) (nextPos (by decide) (by decide))
def path440 := ⟨(6,6),(6,4),none⟩ :: path27
private theorem h440 : Link path440 g235 := step h27 (by decide) (nextPos (by decide) (by decide))
def path441 := ⟨(4,3),(3,4),none⟩ :: path440
private theorem h441 : Link path441 g236 := step h440 (by decide) (nextPos (by decide) (by decide))
def path442 := ⟨(3,7),(3,4),none⟩ :: path441
private theorem h442 : Link path442 g237 := step h441 (by decide) (nextPos (by decide) (by decide))
def path443 := ⟨(2,2),(3,4),none⟩ :: path442
private theorem h443 : Link path443 g234 := step h442 (by decide) (nextPos (by decide) (by decide))
private def p213 := ChessDefenseAdvance.packed 0x9ba78ab9c0cc0ccc000000000c00600000000000000000006660666635412453 .white true true true true (some (6,5))
private def g241 : Game := ⟨p213,0,[]⟩
def path444 := ⟨(6,6),(6,4),none⟩ :: path3
private theorem h444 : Link path444 g241 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g242 : Game := ⟨p208,1,[p213]⟩
def path445 := ⟨(1,0),(2,2),none⟩ :: path444
private theorem h445 : Link path445 g242 := step h444 (by decide) (nextPos (by decide) (by decide))
def path446 := ⟨(3,7),(3,4),none⟩ :: path445
private theorem h446 : Link path446 g237 := step h445 (by decide) (nextPos (by decide) (by decide))
def path447 := ⟨(2,2),(3,4),none⟩ :: path446
private theorem h447 : Link path447 g234 := step h446 (by decide) (nextPos (by decide) (by decide))
private def p214 := ChessDefenseAdvance.packed 0x9ba78ab9c0cccccc000000000c00000000060000000000006660666635412453 .white true true true true (some (6,5))
private def g243 : Game := ⟨p214,0,[]⟩
def path448 := ⟨(6,6),(6,4),none⟩ :: path1
private theorem h448 : Link path448 g243 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p215 := ChessDefenseAdvance.packed 0x9ba78ab9c0cccccc000000000c00000000060000000005006660666635412403 .black true true true true none
private def g244 : Game := ⟨p215,1,[p214]⟩
def path449 := ⟨(1,0),(2,2),none⟩ :: path448
private theorem h449 : Link path449 g244 := step h448 (by decide) (nextPos (by decide) (by decide))
def path450 := ⟨(3,6),(3,4),none⟩ :: path449
private theorem h450 : Link path450 g240 := step h449 (by decide) (nextPos (by decide) (by decide))
def path451 := ⟨(4,3),(3,4),none⟩ :: path450
private theorem h451 : Link path451 g236 := step h450 (by decide) (nextPos (by decide) (by decide))
def path452 := ⟨(3,7),(3,4),none⟩ :: path451
private theorem h452 : Link path452 g237 := step h451 (by decide) (nextPos (by decide) (by decide))
def path453 := ⟨(2,2),(3,4),none⟩ :: path452
private theorem h453 : Link path453 g234 := step h452 (by decide) (nextPos (by decide) (by decide))
private def p216 := ChessDefenseAdvance.packed 0x9ba70ab9c0cc0ccc0c0000000000800000000000000005006660666635412403 .white true true true true none
private def g245 : Game := ⟨p216,0,[]⟩
def path454 := ⟨(6,6),(6,5),none⟩ :: path5
private theorem h454 : Link path454 g245 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p217 := ChessDefenseAdvance.packed 0x9ba70ab9c0cc0ccc0c0000000000500000000000000000006660666635412403 .black true true true true none
private def g246 : Game := ⟨p217,0,[]⟩
def path455 := ⟨(2,2),(3,4),none⟩ :: path454
private theorem h455 : Link path455 g246 := step h454 (by decide) (nextPos (by decide) (by decide))
private def p218 := ChessDefenseAdvance.packed 0x9ba78ab9c0cc0ccc0c0000000000c00000060000000005006660666635412403 .white true true true true none
private def g247 : Game := ⟨p218,0,[]⟩
def path456 := ⟨(6,6),(6,5),none⟩ :: path16
private theorem h456 : Link path456 g247 := step h16 (by decide) (nextPos (by decide) (by decide))
private def p219 := ChessDefenseAdvance.packed 0x9ba78ab9c0cc0ccc0c0000000000600000000000000005006660666635412403 .black true true true true none
private def g248 : Game := ⟨p219,0,[]⟩
def path457 := ⟨(4,3),(3,4),none⟩ :: path456
private theorem h457 : Link path457 g248 := step h456 (by decide) (nextPos (by decide) (by decide))
def path458 := ⟨(3,7),(3,4),none⟩ :: path457
private theorem h458 : Link path458 g245 := step h457 (by decide) (nextPos (by decide) (by decide))
def path459 := ⟨(2,2),(3,4),none⟩ :: path458
private theorem h459 : Link path459 g246 := step h458 (by decide) (nextPos (by decide) (by decide))
private def p220 := ChessDefenseAdvance.packed 0x9ba78ab9c0cccccc0c0000000000000000000000000005006666666635412403 .white true true true true none
private def g249 : Game := ⟨p220,0,[]⟩
def path460 := ⟨(6,6),(6,5),none⟩ :: path8
private theorem h460 : Link path460 g249 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p221 := ChessDefenseAdvance.packed 0x9ba78ab9c0cccccc0c0000000000000000060000000005006660666635412403 .black true true true true (some (4,2))
private def g250 : Game := ⟨p221,0,[]⟩
def path461 := ⟨(4,1),(4,3),none⟩ :: path460
private theorem h461 : Link path461 g250 := step h460 (by decide) (nextPos (by decide) (by decide))
private def p222 := ChessDefenseAdvance.packed 0x9ba78ab9c0cc0ccc0c0000000000c00000060000000005006660666635412403 .white true true true true (some (3,5))
private def g251 : Game := ⟨p222,0,[]⟩
def path462 := ⟨(3,6),(3,4),none⟩ :: path461
private theorem h462 : Link path462 g251 := step h461 (by decide) (nextPos (by decide) (by decide))
def path463 := ⟨(4,3),(3,4),none⟩ :: path462
private theorem h463 : Link path463 g248 := step h462 (by decide) (nextPos (by decide) (by decide))
def path464 := ⟨(3,7),(3,4),none⟩ :: path463
private theorem h464 : Link path464 g245 := step h463 (by decide) (nextPos (by decide) (by decide))
def path465 := ⟨(2,2),(3,4),none⟩ :: path464
private theorem h465 : Link path465 g246 := step h464 (by decide) (nextPos (by decide) (by decide))
def path466 := ⟨(6,6),(6,5),none⟩ :: path27
private theorem h466 : Link path466 g247 := step h27 (by decide) (nextPos (by decide) (by decide))
def path467 := ⟨(4,3),(3,4),none⟩ :: path466
private theorem h467 : Link path467 g248 := step h466 (by decide) (nextPos (by decide) (by decide))
def path468 := ⟨(3,7),(3,4),none⟩ :: path467
private theorem h468 : Link path468 g245 := step h467 (by decide) (nextPos (by decide) (by decide))
def path469 := ⟨(2,2),(3,4),none⟩ :: path468
private theorem h469 : Link path469 g246 := step h468 (by decide) (nextPos (by decide) (by decide))
private def p223 := ChessDefenseAdvance.packed 0x9ba78ab9c0cc0ccc0c0000000000600000000000000000006660666635412453 .white true true true true none
private def g252 : Game := ⟨p223,0,[]⟩
def path470 := ⟨(6,6),(6,5),none⟩ :: path3
private theorem h470 : Link path470 g252 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g253 : Game := ⟨p219,1,[p223]⟩
def path471 := ⟨(1,0),(2,2),none⟩ :: path470
private theorem h471 : Link path471 g253 := step h470 (by decide) (nextPos (by decide) (by decide))
def path472 := ⟨(3,7),(3,4),none⟩ :: path471
private theorem h472 : Link path472 g245 := step h471 (by decide) (nextPos (by decide) (by decide))
def path473 := ⟨(2,2),(3,4),none⟩ :: path472
private theorem h473 : Link path473 g246 := step h472 (by decide) (nextPos (by decide) (by decide))
private def p224 := ChessDefenseAdvance.packed 0x9ba78ab9c0cccccc0c0000000000000000060000000000006660666635412453 .white true true true true none
private def g254 : Game := ⟨p224,0,[]⟩
def path474 := ⟨(6,6),(6,5),none⟩ :: path1
private theorem h474 : Link path474 g254 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p225 := ChessDefenseAdvance.packed 0x9ba78ab9c0cccccc0c0000000000000000060000000005006660666635412403 .black true true true true none
private def g255 : Game := ⟨p225,1,[p224]⟩
def path475 := ⟨(1,0),(2,2),none⟩ :: path474
private theorem h475 : Link path475 g255 := step h474 (by decide) (nextPos (by decide) (by decide))
def path476 := ⟨(3,6),(3,4),none⟩ :: path475
private theorem h476 : Link path476 g251 := step h475 (by decide) (nextPos (by decide) (by decide))
def path477 := ⟨(4,3),(3,4),none⟩ :: path476
private theorem h477 : Link path477 g248 := step h476 (by decide) (nextPos (by decide) (by decide))
def path478 := ⟨(3,7),(3,4),none⟩ :: path477
private theorem h478 : Link path478 g245 := step h477 (by decide) (nextPos (by decide) (by decide))
def path479 := ⟨(2,2),(3,4),none⟩ :: path478
private theorem h479 : Link path479 g246 := step h478 (by decide) (nextPos (by decide) (by decide))
private def p226 := ChessDefenseAdvance.packed 0x90a70ab9cccc0ccc00b000000000800000000000000005006660666635412403 .white true true true true none
private def g256 : Game := ⟨p226,2,[p5,p4]⟩
def path480 := ⟨(6,7),(5,5),none⟩ :: path5
private theorem h480 : Link path480 g256 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p227 := ChessDefenseAdvance.packed 0x90a70ab9cccc0ccc00b000000000500000000000000000006660666635412403 .black true true true true none
private def g257 : Game := ⟨p227,0,[]⟩
def path481 := ⟨(2,2),(3,4),none⟩ :: path480
private theorem h481 : Link path481 g257 := step h480 (by decide) (nextPos (by decide) (by decide))
private def p228 := ChessDefenseAdvance.packed 0x90a78ab9cccc0ccc00b000000000c00000060000000005006660666635412403 .white true true true true none
private def g258 : Game := ⟨p228,1,[p15]⟩
def path482 := ⟨(6,7),(5,5),none⟩ :: path16
private theorem h482 : Link path482 g258 := step h16 (by decide) (nextPos (by decide) (by decide))
private def p229 := ChessDefenseAdvance.packed 0x90a78ab9cccc0ccc00b000000000600000000000000005006660666635412403 .black true true true true none
private def g259 : Game := ⟨p229,0,[]⟩
def path483 := ⟨(4,3),(3,4),none⟩ :: path482
private theorem h483 : Link path483 g259 := step h482 (by decide) (nextPos (by decide) (by decide))
private def g260 : Game := ⟨p226,0,[]⟩
def path484 := ⟨(3,7),(3,4),none⟩ :: path483
private theorem h484 : Link path484 g260 := step h483 (by decide) (nextPos (by decide) (by decide))
def path485 := ⟨(2,2),(3,4),none⟩ :: path484
private theorem h485 : Link path485 g257 := step h484 (by decide) (nextPos (by decide) (by decide))
private def p230 := ChessDefenseAdvance.packed 0x90a78ab9cccccccc00b000000000000000000000000005006666666635412403 .white true true true true none
private def g261 : Game := ⟨p230,2,[p8,p1]⟩
def path486 := ⟨(6,7),(5,5),none⟩ :: path8
private theorem h486 : Link path486 g261 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p231 := ChessDefenseAdvance.packed 0x90a78ab9cccccccc00b000000000000000060000000005006660666635412403 .black true true true true (some (4,2))
private def g262 : Game := ⟨p231,0,[]⟩
def path487 := ⟨(4,1),(4,3),none⟩ :: path486
private theorem h487 : Link path487 g262 := step h486 (by decide) (nextPos (by decide) (by decide))
private def p232 := ChessDefenseAdvance.packed 0x90a78ab9cccc0ccc00b000000000c00000060000000005006660666635412403 .white true true true true (some (3,5))
private def g263 : Game := ⟨p232,0,[]⟩
def path488 := ⟨(3,6),(3,4),none⟩ :: path487
private theorem h488 : Link path488 g263 := step h487 (by decide) (nextPos (by decide) (by decide))
def path489 := ⟨(4,3),(3,4),none⟩ :: path488
private theorem h489 : Link path489 g259 := step h488 (by decide) (nextPos (by decide) (by decide))
def path490 := ⟨(3,7),(3,4),none⟩ :: path489
private theorem h490 : Link path490 g260 := step h489 (by decide) (nextPos (by decide) (by decide))
def path491 := ⟨(2,2),(3,4),none⟩ :: path490
private theorem h491 : Link path491 g257 := step h490 (by decide) (nextPos (by decide) (by decide))
private def g264 : Game := ⟨p228,2,[p19,p2]⟩
def path492 := ⟨(6,7),(5,5),none⟩ :: path27
private theorem h492 : Link path492 g264 := step h27 (by decide) (nextPos (by decide) (by decide))
def path493 := ⟨(4,3),(3,4),none⟩ :: path492
private theorem h493 : Link path493 g259 := step h492 (by decide) (nextPos (by decide) (by decide))
def path494 := ⟨(3,7),(3,4),none⟩ :: path493
private theorem h494 : Link path494 g260 := step h493 (by decide) (nextPos (by decide) (by decide))
def path495 := ⟨(2,2),(3,4),none⟩ :: path494
private theorem h495 : Link path495 g257 := step h494 (by decide) (nextPos (by decide) (by decide))
private def p233 := ChessDefenseAdvance.packed 0x90a78ab9cccc0ccc00b000000000600000000000000000006660666635412453 .white true true true true none
private def g265 : Game := ⟨p233,1,[p3]⟩
def path496 := ⟨(6,7),(5,5),none⟩ :: path3
private theorem h496 : Link path496 g265 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g266 : Game := ⟨p229,2,[p233,p3]⟩
def path497 := ⟨(1,0),(2,2),none⟩ :: path496
private theorem h497 : Link path497 g266 := step h496 (by decide) (nextPos (by decide) (by decide))
def path498 := ⟨(3,7),(3,4),none⟩ :: path497
private theorem h498 : Link path498 g260 := step h497 (by decide) (nextPos (by decide) (by decide))
def path499 := ⟨(2,2),(3,4),none⟩ :: path498
private theorem h499 : Link path499 g257 := step h498 (by decide) (nextPos (by decide) (by decide))
private def p234 := ChessDefenseAdvance.packed 0x90a78ab9cccccccc00b000000000000000060000000000006660666635412453 .white true true true true none
private def g267 : Game := ⟨p234,1,[p0]⟩
def path500 := ⟨(6,7),(5,5),none⟩ :: path1
private theorem h500 : Link path500 g267 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p235 := ChessDefenseAdvance.packed 0x90a78ab9cccccccc00b000000000000000060000000005006660666635412403 .black true true true true none
private def g268 : Game := ⟨p235,2,[p234,p0]⟩
def path501 := ⟨(1,0),(2,2),none⟩ :: path500
private theorem h501 : Link path501 g268 := step h500 (by decide) (nextPos (by decide) (by decide))
def path502 := ⟨(3,6),(3,4),none⟩ :: path501
private theorem h502 : Link path502 g263 := step h501 (by decide) (nextPos (by decide) (by decide))
def path503 := ⟨(4,3),(3,4),none⟩ :: path502
private theorem h503 : Link path503 g259 := step h502 (by decide) (nextPos (by decide) (by decide))
def path504 := ⟨(3,7),(3,4),none⟩ :: path503
private theorem h504 : Link path504 g260 := step h503 (by decide) (nextPos (by decide) (by decide))
def path505 := ⟨(2,2),(3,4),none⟩ :: path504
private theorem h505 : Link path505 g257 := step h504 (by decide) (nextPos (by decide) (by decide))
private def p236 := ChessDefenseAdvance.packed 0x90a70ab9cccc0cccb00000000000800000000000000005006660666635412403 .white true true true true none
private def g269 : Game := ⟨p236,2,[p5,p4]⟩
def path506 := ⟨(6,7),(7,5),none⟩ :: path5
private theorem h506 : Link path506 g269 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p237 := ChessDefenseAdvance.packed 0x90a70ab9cccc0cccb00000000000500000000000000000006660666635412403 .black true true true true none
private def g270 : Game := ⟨p237,0,[]⟩
def path507 := ⟨(2,2),(3,4),none⟩ :: path506
private theorem h507 : Link path507 g270 := step h506 (by decide) (nextPos (by decide) (by decide))
private def p238 := ChessDefenseAdvance.packed 0x90a78ab9cccc0cccb00000000000c00000060000000005006660666635412403 .white true true true true none
private def g271 : Game := ⟨p238,1,[p15]⟩
def path508 := ⟨(6,7),(7,5),none⟩ :: path16
private theorem h508 : Link path508 g271 := step h16 (by decide) (nextPos (by decide) (by decide))
private def p239 := ChessDefenseAdvance.packed 0x90a78ab9cccc0cccb00000000000600000000000000005006660666635412403 .black true true true true none
private def g272 : Game := ⟨p239,0,[]⟩
def path509 := ⟨(4,3),(3,4),none⟩ :: path508
private theorem h509 : Link path509 g272 := step h508 (by decide) (nextPos (by decide) (by decide))
private def g273 : Game := ⟨p236,0,[]⟩
def path510 := ⟨(3,7),(3,4),none⟩ :: path509
private theorem h510 : Link path510 g273 := step h509 (by decide) (nextPos (by decide) (by decide))
def path511 := ⟨(2,2),(3,4),none⟩ :: path510
private theorem h511 : Link path511 g270 := step h510 (by decide) (nextPos (by decide) (by decide))
private def p240 := ChessDefenseAdvance.packed 0x90a78ab9ccccccccb00000000000000000000000000005006666666635412403 .white true true true true none
private def g274 : Game := ⟨p240,2,[p8,p1]⟩
def path512 := ⟨(6,7),(7,5),none⟩ :: path8
private theorem h512 : Link path512 g274 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p241 := ChessDefenseAdvance.packed 0x90a78ab9ccccccccb00000000000000000060000000005006660666635412403 .black true true true true (some (4,2))
private def g275 : Game := ⟨p241,0,[]⟩
def path513 := ⟨(4,1),(4,3),none⟩ :: path512
private theorem h513 : Link path513 g275 := step h512 (by decide) (nextPos (by decide) (by decide))
private def p242 := ChessDefenseAdvance.packed 0x90a78ab9cccc0cccb00000000000c00000060000000005006660666635412403 .white true true true true (some (3,5))
private def g276 : Game := ⟨p242,0,[]⟩
def path514 := ⟨(3,6),(3,4),none⟩ :: path513
private theorem h514 : Link path514 g276 := step h513 (by decide) (nextPos (by decide) (by decide))
def path515 := ⟨(4,3),(3,4),none⟩ :: path514
private theorem h515 : Link path515 g272 := step h514 (by decide) (nextPos (by decide) (by decide))
def path516 := ⟨(3,7),(3,4),none⟩ :: path515
private theorem h516 : Link path516 g273 := step h515 (by decide) (nextPos (by decide) (by decide))
def path517 := ⟨(2,2),(3,4),none⟩ :: path516
private theorem h517 : Link path517 g270 := step h516 (by decide) (nextPos (by decide) (by decide))
private def g277 : Game := ⟨p238,2,[p19,p2]⟩
def path518 := ⟨(6,7),(7,5),none⟩ :: path27
private theorem h518 : Link path518 g277 := step h27 (by decide) (nextPos (by decide) (by decide))
def path519 := ⟨(4,3),(3,4),none⟩ :: path518
private theorem h519 : Link path519 g272 := step h518 (by decide) (nextPos (by decide) (by decide))
def path520 := ⟨(3,7),(3,4),none⟩ :: path519
private theorem h520 : Link path520 g273 := step h519 (by decide) (nextPos (by decide) (by decide))
def path521 := ⟨(2,2),(3,4),none⟩ :: path520
private theorem h521 : Link path521 g270 := step h520 (by decide) (nextPos (by decide) (by decide))
private def p243 := ChessDefenseAdvance.packed 0x90a78ab9cccc0cccb00000000000600000000000000000006660666635412453 .white true true true true none
private def g278 : Game := ⟨p243,1,[p3]⟩
def path522 := ⟨(6,7),(7,5),none⟩ :: path3
private theorem h522 : Link path522 g278 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g279 : Game := ⟨p239,2,[p243,p3]⟩
def path523 := ⟨(1,0),(2,2),none⟩ :: path522
private theorem h523 : Link path523 g279 := step h522 (by decide) (nextPos (by decide) (by decide))
def path524 := ⟨(3,7),(3,4),none⟩ :: path523
private theorem h524 : Link path524 g273 := step h523 (by decide) (nextPos (by decide) (by decide))
def path525 := ⟨(2,2),(3,4),none⟩ :: path524
private theorem h525 : Link path525 g270 := step h524 (by decide) (nextPos (by decide) (by decide))
private def p244 := ChessDefenseAdvance.packed 0x90a78ab9ccccccccb00000000000000000060000000000006660666635412453 .white true true true true none
private def g280 : Game := ⟨p244,1,[p0]⟩
def path526 := ⟨(6,7),(7,5),none⟩ :: path1
private theorem h526 : Link path526 g280 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p245 := ChessDefenseAdvance.packed 0x90a78ab9ccccccccb00000000000000000060000000005006660666635412403 .black true true true true none
private def g281 : Game := ⟨p245,2,[p244,p0]⟩
def path527 := ⟨(1,0),(2,2),none⟩ :: path526
private theorem h527 : Link path527 g281 := step h526 (by decide) (nextPos (by decide) (by decide))
def path528 := ⟨(3,6),(3,4),none⟩ :: path527
private theorem h528 : Link path528 g276 := step h527 (by decide) (nextPos (by decide) (by decide))
def path529 := ⟨(4,3),(3,4),none⟩ :: path528
private theorem h529 : Link path529 g272 := step h528 (by decide) (nextPos (by decide) (by decide))
def path530 := ⟨(3,7),(3,4),none⟩ :: path529
private theorem h530 : Link path530 g273 := step h529 (by decide) (nextPos (by decide) (by decide))
def path531 := ⟨(2,2),(3,4),none⟩ :: path530
private theorem h531 : Link path531 g270 := step h530 (by decide) (nextPos (by decide) (by decide))
private def p246 := ChessDefenseAdvance.packed 0x9ba70ab90ccc0ccc00000000c000800000000000000005006660666635412403 .white true true true true (some (7,5))
private def g282 : Game := ⟨p246,0,[]⟩
def path532 := ⟨(7,6),(7,4),none⟩ :: path5
private theorem h532 : Link path532 g282 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p247 := ChessDefenseAdvance.packed 0x9ba70ab90ccc0ccc00000000c000500000000000000000006660666635412403 .black true true true true none
private def g283 : Game := ⟨p247,0,[]⟩
def path533 := ⟨(2,2),(3,4),none⟩ :: path532
private theorem h533 : Link path533 g283 := step h532 (by decide) (nextPos (by decide) (by decide))
private def p248 := ChessDefenseAdvance.packed 0x9ba78ab90ccc0ccc00000000c000c00000060000000005006660666635412403 .white true true true true (some (7,5))
private def g284 : Game := ⟨p248,0,[]⟩
def path534 := ⟨(7,6),(7,4),none⟩ :: path16
private theorem h534 : Link path534 g284 := step h16 (by decide) (nextPos (by decide) (by decide))
private def p249 := ChessDefenseAdvance.packed 0x9ba78ab90ccc0ccc00000000c000600000000000000005006660666635412403 .black true true true true none
private def g285 : Game := ⟨p249,0,[]⟩
def path535 := ⟨(4,3),(3,4),none⟩ :: path534
private theorem h535 : Link path535 g285 := step h534 (by decide) (nextPos (by decide) (by decide))
private def p250 := ChessDefenseAdvance.packed 0x9ba70ab90ccc0ccc00000000c000800000000000000005006660666635412403 .white true true true true none
private def g286 : Game := ⟨p250,0,[]⟩
def path536 := ⟨(3,7),(3,4),none⟩ :: path535
private theorem h536 : Link path536 g286 := step h535 (by decide) (nextPos (by decide) (by decide))
def path537 := ⟨(2,2),(3,4),none⟩ :: path536
private theorem h537 : Link path537 g283 := step h536 (by decide) (nextPos (by decide) (by decide))
private def p251 := ChessDefenseAdvance.packed 0x9ba78ab90ccccccc00000000c000000000000000000005006666666635412403 .white true true true true (some (7,5))
private def g287 : Game := ⟨p251,0,[]⟩
def path538 := ⟨(7,6),(7,4),none⟩ :: path8
private theorem h538 : Link path538 g287 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p252 := ChessDefenseAdvance.packed 0x9ba78ab90ccccccc00000000c000000000060000000005006660666635412403 .black true true true true (some (4,2))
private def g288 : Game := ⟨p252,0,[]⟩
def path539 := ⟨(4,1),(4,3),none⟩ :: path538
private theorem h539 : Link path539 g288 := step h538 (by decide) (nextPos (by decide) (by decide))
private def p253 := ChessDefenseAdvance.packed 0x9ba78ab90ccc0ccc00000000c000c00000060000000005006660666635412403 .white true true true true (some (3,5))
private def g289 : Game := ⟨p253,0,[]⟩
def path540 := ⟨(3,6),(3,4),none⟩ :: path539
private theorem h540 : Link path540 g289 := step h539 (by decide) (nextPos (by decide) (by decide))
def path541 := ⟨(4,3),(3,4),none⟩ :: path540
private theorem h541 : Link path541 g285 := step h540 (by decide) (nextPos (by decide) (by decide))
def path542 := ⟨(3,7),(3,4),none⟩ :: path541
private theorem h542 : Link path542 g286 := step h541 (by decide) (nextPos (by decide) (by decide))
def path543 := ⟨(2,2),(3,4),none⟩ :: path542
private theorem h543 : Link path543 g283 := step h542 (by decide) (nextPos (by decide) (by decide))
def path544 := ⟨(7,6),(7,4),none⟩ :: path27
private theorem h544 : Link path544 g284 := step h27 (by decide) (nextPos (by decide) (by decide))
def path545 := ⟨(4,3),(3,4),none⟩ :: path544
private theorem h545 : Link path545 g285 := step h544 (by decide) (nextPos (by decide) (by decide))
def path546 := ⟨(3,7),(3,4),none⟩ :: path545
private theorem h546 : Link path546 g286 := step h545 (by decide) (nextPos (by decide) (by decide))
def path547 := ⟨(2,2),(3,4),none⟩ :: path546
private theorem h547 : Link path547 g283 := step h546 (by decide) (nextPos (by decide) (by decide))
private def p254 := ChessDefenseAdvance.packed 0x9ba78ab90ccc0ccc00000000c000600000000000000000006660666635412453 .white true true true true (some (7,5))
private def g290 : Game := ⟨p254,0,[]⟩
def path548 := ⟨(7,6),(7,4),none⟩ :: path3
private theorem h548 : Link path548 g290 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g291 : Game := ⟨p249,1,[p254]⟩
def path549 := ⟨(1,0),(2,2),none⟩ :: path548
private theorem h549 : Link path549 g291 := step h548 (by decide) (nextPos (by decide) (by decide))
def path550 := ⟨(3,7),(3,4),none⟩ :: path549
private theorem h550 : Link path550 g286 := step h549 (by decide) (nextPos (by decide) (by decide))
def path551 := ⟨(2,2),(3,4),none⟩ :: path550
private theorem h551 : Link path551 g283 := step h550 (by decide) (nextPos (by decide) (by decide))
private def p255 := ChessDefenseAdvance.packed 0x9ba78ab90ccccccc00000000c000000000060000000000006660666635412453 .white true true true true (some (7,5))
private def g292 : Game := ⟨p255,0,[]⟩
def path552 := ⟨(7,6),(7,4),none⟩ :: path1
private theorem h552 : Link path552 g292 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p256 := ChessDefenseAdvance.packed 0x9ba78ab90ccccccc00000000c000000000060000000005006660666635412403 .black true true true true none
private def g293 : Game := ⟨p256,1,[p255]⟩
def path553 := ⟨(1,0),(2,2),none⟩ :: path552
private theorem h553 : Link path553 g293 := step h552 (by decide) (nextPos (by decide) (by decide))
def path554 := ⟨(3,6),(3,4),none⟩ :: path553
private theorem h554 : Link path554 g289 := step h553 (by decide) (nextPos (by decide) (by decide))
def path555 := ⟨(4,3),(3,4),none⟩ :: path554
private theorem h555 : Link path555 g285 := step h554 (by decide) (nextPos (by decide) (by decide))
def path556 := ⟨(3,7),(3,4),none⟩ :: path555
private theorem h556 : Link path556 g286 := step h555 (by decide) (nextPos (by decide) (by decide))
def path557 := ⟨(2,2),(3,4),none⟩ :: path556
private theorem h557 : Link path557 g283 := step h556 (by decide) (nextPos (by decide) (by decide))
private def p257 := ChessDefenseAdvance.packed 0x9ba70ab90ccc0cccc00000000000800000000000000005006660666635412403 .white true true true true none
private def g294 : Game := ⟨p257,0,[]⟩
def path558 := ⟨(7,6),(7,5),none⟩ :: path5
private theorem h558 : Link path558 g294 := step h5 (by decide) (nextPos (by decide) (by decide))
private def p258 := ChessDefenseAdvance.packed 0x9ba70ab90ccc0cccc00000000000500000000000000000006660666635412403 .black true true true true none
private def g295 : Game := ⟨p258,0,[]⟩
def path559 := ⟨(2,2),(3,4),none⟩ :: path558
private theorem h559 : Link path559 g295 := step h558 (by decide) (nextPos (by decide) (by decide))
private def p259 := ChessDefenseAdvance.packed 0x9ba78ab90ccc0cccc00000000000c00000060000000005006660666635412403 .white true true true true none
private def g296 : Game := ⟨p259,0,[]⟩
def path560 := ⟨(7,6),(7,5),none⟩ :: path16
private theorem h560 : Link path560 g296 := step h16 (by decide) (nextPos (by decide) (by decide))
private def p260 := ChessDefenseAdvance.packed 0x9ba78ab90ccc0cccc00000000000600000000000000005006660666635412403 .black true true true true none
private def g297 : Game := ⟨p260,0,[]⟩
def path561 := ⟨(4,3),(3,4),none⟩ :: path560
private theorem h561 : Link path561 g297 := step h560 (by decide) (nextPos (by decide) (by decide))
def path562 := ⟨(3,7),(3,4),none⟩ :: path561
private theorem h562 : Link path562 g294 := step h561 (by decide) (nextPos (by decide) (by decide))
def path563 := ⟨(2,2),(3,4),none⟩ :: path562
private theorem h563 : Link path563 g295 := step h562 (by decide) (nextPos (by decide) (by decide))
private def p261 := ChessDefenseAdvance.packed 0x9ba78ab90cccccccc00000000000000000000000000005006666666635412403 .white true true true true none
private def g298 : Game := ⟨p261,0,[]⟩
def path564 := ⟨(7,6),(7,5),none⟩ :: path8
private theorem h564 : Link path564 g298 := step h8 (by decide) (nextPos (by decide) (by decide))
private def p262 := ChessDefenseAdvance.packed 0x9ba78ab90cccccccc00000000000000000060000000005006660666635412403 .black true true true true (some (4,2))
private def g299 : Game := ⟨p262,0,[]⟩
def path565 := ⟨(4,1),(4,3),none⟩ :: path564
private theorem h565 : Link path565 g299 := step h564 (by decide) (nextPos (by decide) (by decide))
private def p263 := ChessDefenseAdvance.packed 0x9ba78ab90ccc0cccc00000000000c00000060000000005006660666635412403 .white true true true true (some (3,5))
private def g300 : Game := ⟨p263,0,[]⟩
def path566 := ⟨(3,6),(3,4),none⟩ :: path565
private theorem h566 : Link path566 g300 := step h565 (by decide) (nextPos (by decide) (by decide))
def path567 := ⟨(4,3),(3,4),none⟩ :: path566
private theorem h567 : Link path567 g297 := step h566 (by decide) (nextPos (by decide) (by decide))
def path568 := ⟨(3,7),(3,4),none⟩ :: path567
private theorem h568 : Link path568 g294 := step h567 (by decide) (nextPos (by decide) (by decide))
def path569 := ⟨(2,2),(3,4),none⟩ :: path568
private theorem h569 : Link path569 g295 := step h568 (by decide) (nextPos (by decide) (by decide))
def path570 := ⟨(7,6),(7,5),none⟩ :: path27
private theorem h570 : Link path570 g296 := step h27 (by decide) (nextPos (by decide) (by decide))
def path571 := ⟨(4,3),(3,4),none⟩ :: path570
private theorem h571 : Link path571 g297 := step h570 (by decide) (nextPos (by decide) (by decide))
def path572 := ⟨(3,7),(3,4),none⟩ :: path571
private theorem h572 : Link path572 g294 := step h571 (by decide) (nextPos (by decide) (by decide))
def path573 := ⟨(2,2),(3,4),none⟩ :: path572
private theorem h573 : Link path573 g295 := step h572 (by decide) (nextPos (by decide) (by decide))
private def p264 := ChessDefenseAdvance.packed 0x9ba78ab90ccc0cccc00000000000600000000000000000006660666635412453 .white true true true true none
private def g301 : Game := ⟨p264,0,[]⟩
def path574 := ⟨(7,6),(7,5),none⟩ :: path3
private theorem h574 : Link path574 g301 := step h3 (by decide) (nextPos (by decide) (by decide))
private def g302 : Game := ⟨p260,1,[p264]⟩
def path575 := ⟨(1,0),(2,2),none⟩ :: path574
private theorem h575 : Link path575 g302 := step h574 (by decide) (nextPos (by decide) (by decide))
def path576 := ⟨(3,7),(3,4),none⟩ :: path575
private theorem h576 : Link path576 g294 := step h575 (by decide) (nextPos (by decide) (by decide))
def path577 := ⟨(2,2),(3,4),none⟩ :: path576
private theorem h577 : Link path577 g295 := step h576 (by decide) (nextPos (by decide) (by decide))
private def p265 := ChessDefenseAdvance.packed 0x9ba78ab90cccccccc00000000000000000060000000000006660666635412453 .white true true true true none
private def g303 : Game := ⟨p265,0,[]⟩
def path578 := ⟨(7,6),(7,5),none⟩ :: path1
private theorem h578 : Link path578 g303 := step h1 (by decide) (nextPos (by decide) (by decide))
private def p266 := ChessDefenseAdvance.packed 0x9ba78ab90cccccccc00000000000000000060000000005006660666635412403 .black true true true true none
private def g304 : Game := ⟨p266,1,[p265]⟩
def path579 := ⟨(1,0),(2,2),none⟩ :: path578
private theorem h579 : Link path579 g304 := step h578 (by decide) (nextPos (by decide) (by decide))
def path580 := ⟨(3,6),(3,4),none⟩ :: path579
private theorem h580 : Link path580 g300 := step h579 (by decide) (nextPos (by decide) (by decide))
def path581 := ⟨(4,3),(3,4),none⟩ :: path580
private theorem h581 : Link path581 g297 := step h580 (by decide) (nextPos (by decide) (by decide))
def path582 := ⟨(3,7),(3,4),none⟩ :: path581
private theorem h582 : Link path582 g294 := step h581 (by decide) (nextPos (by decide) (by decide))
def path583 := ⟨(2,2),(3,4),none⟩ :: path582
private theorem h583 : Link path583 g295 := step h582 (by decide) (nextPos (by decide) (by decide))
structure Family where
  row : Row
  paths : List (List Move)
def Certified (a : Family) : Prop := ∀ line ∈ a.paths, legalLine line ∧ ∀ c P, Guarantees c P (game line) ↔ Guarantees c P (actual a.row)
private theorem master (r : Row) : game [r.white,r.black,a5,a4,a3,a2,a1] = actual r := by
  simp only [game,edge1,edge2,edge3,edge4,edge5,actual]
def f0 : Family := ⟨row0,[path14, path20, path26, path31, path35, path7]⟩
private theorem cert0 : Certified f0 := by
  intro l mem
  change l ∈ [path14, path20, path26, path31, path35, path7] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h14.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row0)
    rw [← master row0]
    exact same h14 h7 c P
  · refine ⟨h20.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row0)
    rw [← master row0]
    exact same h20 h7 c P
  · refine ⟨h26.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row0)
    rw [← master row0]
    exact same h26 h7 c P
  · refine ⟨h31.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row0)
    rw [← master row0]
    exact same h31 h7 c P
  · refine ⟨h35.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row0)
    rw [← master row0]
    exact same h35 h7 c P
  · refine ⟨h7.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row0)
    rw [← master row0]
    exact same h7 h7 c P
def f1 : Family := ⟨row1,[path43, path47, path53, path57, path61, path37]⟩
private theorem cert1 : Certified f1 := by
  intro l mem
  change l ∈ [path43, path47, path53, path57, path61, path37] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h43.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row1)
    rw [← master row1]
    exact same h43 h37 c P
  · refine ⟨h47.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row1)
    rw [← master row1]
    exact same h47 h37 c P
  · refine ⟨h53.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row1)
    rw [← master row1]
    exact same h53 h37 c P
  · refine ⟨h57.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row1)
    rw [← master row1]
    exact same h57 h37 c P
  · refine ⟨h61.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row1)
    rw [← master row1]
    exact same h61 h37 c P
  · refine ⟨h37.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row1)
    rw [← master row1]
    exact same h37 h37 c P
def f2 : Family := ⟨row2,[path69, path73, path79, path83, path87, path63]⟩
private theorem cert2 : Certified f2 := by
  intro l mem
  change l ∈ [path69, path73, path79, path83, path87, path63] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h69.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row2)
    rw [← master row2]
    exact same h69 h63 c P
  · refine ⟨h73.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row2)
    rw [← master row2]
    exact same h73 h63 c P
  · refine ⟨h79.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row2)
    rw [← master row2]
    exact same h79 h63 c P
  · refine ⟨h83.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row2)
    rw [← master row2]
    exact same h83 h63 c P
  · refine ⟨h87.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row2)
    rw [← master row2]
    exact same h87 h63 c P
  · refine ⟨h63.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row2)
    rw [← master row2]
    exact same h63 h63 c P
def f3 : Family := ⟨row3,[path95, path99, path105, path109, path113, path89]⟩
private theorem cert3 : Certified f3 := by
  intro l mem
  change l ∈ [path95, path99, path105, path109, path113, path89] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h95.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row3)
    rw [← master row3]
    exact same h95 h89 c P
  · refine ⟨h99.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row3)
    rw [← master row3]
    exact same h99 h89 c P
  · refine ⟨h105.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row3)
    rw [← master row3]
    exact same h105 h89 c P
  · refine ⟨h109.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row3)
    rw [← master row3]
    exact same h109 h89 c P
  · refine ⟨h113.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row3)
    rw [← master row3]
    exact same h113 h89 c P
  · refine ⟨h89.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row3)
    rw [← master row3]
    exact same h89 h89 c P
def f4 : Family := ⟨row4,[path121, path125, path131, path135, path139, path115]⟩
private theorem cert4 : Certified f4 := by
  intro l mem
  change l ∈ [path121, path125, path131, path135, path139, path115] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h121.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row4)
    rw [← master row4]
    exact same h121 h115 c P
  · refine ⟨h125.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row4)
    rw [← master row4]
    exact same h125 h115 c P
  · refine ⟨h131.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row4)
    rw [← master row4]
    exact same h131 h115 c P
  · refine ⟨h135.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row4)
    rw [← master row4]
    exact same h135 h115 c P
  · refine ⟨h139.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row4)
    rw [← master row4]
    exact same h139 h115 c P
  · refine ⟨h115.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row4)
    rw [← master row4]
    exact same h115 h115 c P
def f5 : Family := ⟨row5,[path147, path151, path157, path161, path165, path141]⟩
private theorem cert5 : Certified f5 := by
  intro l mem
  change l ∈ [path147, path151, path157, path161, path165, path141] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h147.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row5)
    rw [← master row5]
    exact same h147 h141 c P
  · refine ⟨h151.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row5)
    rw [← master row5]
    exact same h151 h141 c P
  · refine ⟨h157.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row5)
    rw [← master row5]
    exact same h157 h141 c P
  · refine ⟨h161.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row5)
    rw [← master row5]
    exact same h161 h141 c P
  · refine ⟨h165.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row5)
    rw [← master row5]
    exact same h165 h141 c P
  · refine ⟨h141.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row5)
    rw [← master row5]
    exact same h141 h141 c P
def f6 : Family := ⟨row6,[path167]⟩
private theorem cert6 : Certified f6 := by
  intro l mem
  change l ∈ [path167] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h167.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row6)
    rw [← master row6]
    exact same h167 h167 c P
def f7 : Family := ⟨row7,[path175, path179, path185, path189, path193, path169]⟩
private theorem cert7 : Certified f7 := by
  intro l mem
  change l ∈ [path175, path179, path185, path189, path193, path169] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h175.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row7)
    rw [← master row7]
    exact same h175 h169 c P
  · refine ⟨h179.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row7)
    rw [← master row7]
    exact same h179 h169 c P
  · refine ⟨h185.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row7)
    rw [← master row7]
    exact same h185 h169 c P
  · refine ⟨h189.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row7)
    rw [← master row7]
    exact same h189 h169 c P
  · refine ⟨h193.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row7)
    rw [← master row7]
    exact same h193 h169 c P
  · refine ⟨h169.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row7)
    rw [← master row7]
    exact same h169 h169 c P
def f8 : Family := ⟨row8,[path201, path205, path211, path215, path219, path195]⟩
private theorem cert8 : Certified f8 := by
  intro l mem
  change l ∈ [path201, path205, path211, path215, path219, path195] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h201.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row8)
    rw [← master row8]
    exact same h201 h195 c P
  · refine ⟨h205.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row8)
    rw [← master row8]
    exact same h205 h195 c P
  · refine ⟨h211.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row8)
    rw [← master row8]
    exact same h211 h195 c P
  · refine ⟨h215.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row8)
    rw [← master row8]
    exact same h215 h195 c P
  · refine ⟨h219.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row8)
    rw [← master row8]
    exact same h219 h195 c P
  · refine ⟨h195.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row8)
    rw [← master row8]
    exact same h195 h195 c P
def f9 : Family := ⟨row9,[path221]⟩
private theorem cert9 : Certified f9 := by
  intro l mem
  change l ∈ [path221] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h221.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row9)
    rw [← master row9]
    exact same h221 h221 c P
def f10 : Family := ⟨row10,[path227, path231, path235, path223]⟩
private theorem cert10 : Certified f10 := by
  intro l mem
  change l ∈ [path227, path231, path235, path223] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · refine ⟨h227.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row10)
    rw [← master row10]
    exact same h227 h223 c P
  · refine ⟨h231.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row10)
    rw [← master row10]
    exact same h231 h223 c P
  · refine ⟨h235.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row10)
    rw [← master row10]
    exact same h235 h223 c P
  · refine ⟨h223.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row10)
    rw [← master row10]
    exact same h223 h223 c P
def f11 : Family := ⟨row11,[path241, path245, path249, path237]⟩
private theorem cert11 : Certified f11 := by
  intro l mem
  change l ∈ [path241, path245, path249, path237] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · refine ⟨h241.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row11)
    rw [← master row11]
    exact same h241 h237 c P
  · refine ⟨h245.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row11)
    rw [← master row11]
    exact same h245 h237 c P
  · refine ⟨h249.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row11)
    rw [← master row11]
    exact same h249 h237 c P
  · refine ⟨h237.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row11)
    rw [← master row11]
    exact same h237 h237 c P
def f12 : Family := ⟨row12,[path255, path259, path263, path251]⟩
private theorem cert12 : Certified f12 := by
  intro l mem
  change l ∈ [path255, path259, path263, path251] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · refine ⟨h255.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row12)
    rw [← master row12]
    exact same h255 h251 c P
  · refine ⟨h259.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row12)
    rw [← master row12]
    exact same h259 h251 c P
  · refine ⟨h263.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row12)
    rw [← master row12]
    exact same h263 h251 c P
  · refine ⟨h251.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row12)
    rw [← master row12]
    exact same h251 h251 c P
def f13 : Family := ⟨row13,[path269, path273, path277, path265]⟩
private theorem cert13 : Certified f13 := by
  intro l mem
  change l ∈ [path269, path273, path277, path265] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · refine ⟨h269.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row13)
    rw [← master row13]
    exact same h269 h265 c P
  · refine ⟨h273.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row13)
    rw [← master row13]
    exact same h273 h265 c P
  · refine ⟨h277.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row13)
    rw [← master row13]
    exact same h277 h265 c P
  · refine ⟨h265.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row13)
    rw [← master row13]
    exact same h265 h265 c P
def f14 : Family := ⟨row14,[path279]⟩
private theorem cert14 : Certified f14 := by
  intro l mem
  change l ∈ [path279] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h279.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row14)
    rw [← master row14]
    exact same h279 h279 c P
def f15 : Family := ⟨row15,[path281]⟩
private theorem cert15 : Certified f15 := by
  intro l mem
  change l ∈ [path281] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h281.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row15)
    rw [← master row15]
    exact same h281 h281 c P
def f16 : Family := ⟨row16,[path283]⟩
private theorem cert16 : Certified f16 := by
  intro l mem
  change l ∈ [path283] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h283.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row16)
    rw [← master row16]
    exact same h283 h283 c P
def f17 : Family := ⟨row17,[path285]⟩
private theorem cert17 : Certified f17 := by
  intro l mem
  change l ∈ [path285] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h285.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row17)
    rw [← master row17]
    exact same h285 h285 c P
def f18 : Family := ⟨row18,[path287]⟩
private theorem cert18 : Certified f18 := by
  intro l mem
  change l ∈ [path287] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h287.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row18)
    rw [← master row18]
    exact same h287 h287 c P
def f19 : Family := ⟨row19,[path289]⟩
private theorem cert19 : Certified f19 := by
  intro l mem
  change l ∈ [path289] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h289.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row19)
    rw [← master row19]
    exact same h289 h289 c P
def f20 : Family := ⟨row20,[path291]⟩
private theorem cert20 : Certified f20 := by
  intro l mem
  change l ∈ [path291] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h291.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row20)
    rw [← master row20]
    exact same h291 h291 c P
def f21 : Family := ⟨row21,[path293]⟩
private theorem cert21 : Certified f21 := by
  intro l mem
  change l ∈ [path293] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h293.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row21)
    rw [← master row21]
    exact same h293 h293 c P
def f22 : Family := ⟨row22,[path295]⟩
private theorem cert22 : Certified f22 := by
  intro l mem
  change l ∈ [path295] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h295.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row22)
    rw [← master row22]
    exact same h295 h295 c P
def f23 : Family := ⟨row23,[path297]⟩
private theorem cert23 : Certified f23 := by
  intro l mem
  change l ∈ [path297] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h297.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row23)
    rw [← master row23]
    exact same h297 h297 c P
def f24 : Family := ⟨row24,[path299]⟩
private theorem cert24 : Certified f24 := by
  intro l mem
  change l ∈ [path299] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h299.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row24)
    rw [← master row24]
    exact same h299 h299 c P
def f25 : Family := ⟨row25,[path301]⟩
private theorem cert25 : Certified f25 := by
  intro l mem
  change l ∈ [path301] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h301.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row25)
    rw [← master row25]
    exact same h301 h301 c P
def f26 : Family := ⟨row26,[path303]⟩
private theorem cert26 : Certified f26 := by
  intro l mem
  change l ∈ [path303] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h303.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row26)
    rw [← master row26]
    exact same h303 h303 c P
def f27 : Family := ⟨row27,[path305]⟩
private theorem cert27 : Certified f27 := by
  intro l mem
  change l ∈ [path305] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h305.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row27)
    rw [← master row27]
    exact same h305 h305 c P
def f28 : Family := ⟨row28,[path307]⟩
private theorem cert28 : Certified f28 := by
  intro l mem
  change l ∈ [path307] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h307.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row28)
    rw [← master row28]
    exact same h307 h307 c P
def f29 : Family := ⟨row29,[path309]⟩
private theorem cert29 : Certified f29 := by
  intro l mem
  change l ∈ [path309] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h309.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row29)
    rw [← master row29]
    exact same h309 h309 c P
def f30 : Family := ⟨row30,[path311]⟩
private theorem cert30 : Certified f30 := by
  intro l mem
  change l ∈ [path311] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h311.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row30)
    rw [← master row30]
    exact same h311 h311 c P
def f31 : Family := ⟨row31,[path313]⟩
private theorem cert31 : Certified f31 := by
  intro l mem
  change l ∈ [path313] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h313.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row31)
    rw [← master row31]
    exact same h313 h313 c P
def f32 : Family := ⟨row32,[path315]⟩
private theorem cert32 : Certified f32 := by
  intro l mem
  change l ∈ [path315] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h315.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row32)
    rw [← master row32]
    exact same h315 h315 c P
def f33 : Family := ⟨row33,[path317]⟩
private theorem cert33 : Certified f33 := by
  intro l mem
  change l ∈ [path317] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h317.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row33)
    rw [← master row33]
    exact same h317 h317 c P
def f34 : Family := ⟨row34,[path319]⟩
private theorem cert34 : Certified f34 := by
  intro l mem
  change l ∈ [path319] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h319.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row34)
    rw [← master row34]
    exact same h319 h319 c P
def f35 : Family := ⟨row35,[path325, path331, path335, path321, path339, path345]⟩
private theorem cert35 : Certified f35 := by
  intro l mem
  change l ∈ [path325, path331, path335, path321, path339, path345] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h325.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row35)
    rw [← master row35]
    exact same h325 h321 c P
  · refine ⟨h331.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row35)
    rw [← master row35]
    exact same h331 h321 c P
  · refine ⟨h335.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row35)
    rw [← master row35]
    exact same h335 h321 c P
  · refine ⟨h321.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row35)
    rw [← master row35]
    exact same h321 h321 c P
  · refine ⟨h339.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row35)
    rw [← master row35]
    exact same h339 h321 c P
  · refine ⟨h345.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row35)
    rw [← master row35]
    exact same h345 h321 c P
def f36 : Family := ⟨row36,[path351, path357, path361, path347, path365, path371]⟩
private theorem cert36 : Certified f36 := by
  intro l mem
  change l ∈ [path351, path357, path361, path347, path365, path371] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h351.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row36)
    rw [← master row36]
    exact same h351 h347 c P
  · refine ⟨h357.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row36)
    rw [← master row36]
    exact same h357 h347 c P
  · refine ⟨h361.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row36)
    rw [← master row36]
    exact same h361 h347 c P
  · refine ⟨h347.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row36)
    rw [← master row36]
    exact same h347 h347 c P
  · refine ⟨h365.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row36)
    rw [← master row36]
    exact same h365 h347 c P
  · refine ⟨h371.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row36)
    rw [← master row36]
    exact same h371 h347 c P
def f37 : Family := ⟨row37,[path373]⟩
private theorem cert37 : Certified f37 := by
  intro l mem
  change l ∈ [path373] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h373.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row37)
    rw [← master row37]
    exact same h373 h373 c P
def f38 : Family := ⟨row38,[path375]⟩
private theorem cert38 : Certified f38 := by
  intro l mem
  change l ∈ [path375] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · refine ⟨h375.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row38)
    rw [← master row38]
    exact same h375 h375 c P
def f39 : Family := ⟨row39,[path381, path387, path391, path377, path395, path401]⟩
private theorem cert39 : Certified f39 := by
  intro l mem
  change l ∈ [path381, path387, path391, path377, path395, path401] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h381.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row39)
    rw [← master row39]
    exact same h381 h377 c P
  · refine ⟨h387.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row39)
    rw [← master row39]
    exact same h387 h377 c P
  · refine ⟨h391.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row39)
    rw [← master row39]
    exact same h391 h377 c P
  · refine ⟨h377.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row39)
    rw [← master row39]
    exact same h377 h377 c P
  · refine ⟨h395.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row39)
    rw [← master row39]
    exact same h395 h377 c P
  · refine ⟨h401.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row39)
    rw [← master row39]
    exact same h401 h377 c P
def f40 : Family := ⟨row40,[path407, path413, path417, path403, path421, path427]⟩
private theorem cert40 : Certified f40 := by
  intro l mem
  change l ∈ [path407, path413, path417, path403, path421, path427] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h407.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row40)
    rw [← master row40]
    exact same h407 h403 c P
  · refine ⟨h413.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row40)
    rw [← master row40]
    exact same h413 h403 c P
  · refine ⟨h417.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row40)
    rw [← master row40]
    exact same h417 h403 c P
  · refine ⟨h403.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row40)
    rw [← master row40]
    exact same h403 h403 c P
  · refine ⟨h421.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row40)
    rw [← master row40]
    exact same h421 h403 c P
  · refine ⟨h427.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row40)
    rw [← master row40]
    exact same h427 h403 c P
def f41 : Family := ⟨row41,[path433, path439, path443, path429, path447, path453]⟩
private theorem cert41 : Certified f41 := by
  intro l mem
  change l ∈ [path433, path439, path443, path429, path447, path453] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h433.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row41)
    rw [← master row41]
    exact same h433 h429 c P
  · refine ⟨h439.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row41)
    rw [← master row41]
    exact same h439 h429 c P
  · refine ⟨h443.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row41)
    rw [← master row41]
    exact same h443 h429 c P
  · refine ⟨h429.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row41)
    rw [← master row41]
    exact same h429 h429 c P
  · refine ⟨h447.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row41)
    rw [← master row41]
    exact same h447 h429 c P
  · refine ⟨h453.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row41)
    rw [← master row41]
    exact same h453 h429 c P
def f42 : Family := ⟨row42,[path459, path465, path469, path455, path473, path479]⟩
private theorem cert42 : Certified f42 := by
  intro l mem
  change l ∈ [path459, path465, path469, path455, path473, path479] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h459.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row42)
    rw [← master row42]
    exact same h459 h455 c P
  · refine ⟨h465.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row42)
    rw [← master row42]
    exact same h465 h455 c P
  · refine ⟨h469.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row42)
    rw [← master row42]
    exact same h469 h455 c P
  · refine ⟨h455.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row42)
    rw [← master row42]
    exact same h455 h455 c P
  · refine ⟨h473.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row42)
    rw [← master row42]
    exact same h473 h455 c P
  · refine ⟨h479.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row42)
    rw [← master row42]
    exact same h479 h455 c P
def f43 : Family := ⟨row43,[path485, path491, path495, path481, path499, path505]⟩
private theorem cert43 : Certified f43 := by
  intro l mem
  change l ∈ [path485, path491, path495, path481, path499, path505] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h485.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row43)
    rw [← master row43]
    exact same h485 h481 c P
  · refine ⟨h491.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row43)
    rw [← master row43]
    exact same h491 h481 c P
  · refine ⟨h495.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row43)
    rw [← master row43]
    exact same h495 h481 c P
  · refine ⟨h481.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row43)
    rw [← master row43]
    exact same h481 h481 c P
  · refine ⟨h499.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row43)
    rw [← master row43]
    exact same h499 h481 c P
  · refine ⟨h505.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row43)
    rw [← master row43]
    exact same h505 h481 c P
def f44 : Family := ⟨row44,[path511, path517, path521, path507, path525, path531]⟩
private theorem cert44 : Certified f44 := by
  intro l mem
  change l ∈ [path511, path517, path521, path507, path525, path531] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h511.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row44)
    rw [← master row44]
    exact same h511 h507 c P
  · refine ⟨h517.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row44)
    rw [← master row44]
    exact same h517 h507 c P
  · refine ⟨h521.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row44)
    rw [← master row44]
    exact same h521 h507 c P
  · refine ⟨h507.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row44)
    rw [← master row44]
    exact same h507 h507 c P
  · refine ⟨h525.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row44)
    rw [← master row44]
    exact same h525 h507 c P
  · refine ⟨h531.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row44)
    rw [← master row44]
    exact same h531 h507 c P
def f45 : Family := ⟨row45,[path537, path543, path547, path533, path551, path557]⟩
private theorem cert45 : Certified f45 := by
  intro l mem
  change l ∈ [path537, path543, path547, path533, path551, path557] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h537.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row45)
    rw [← master row45]
    exact same h537 h533 c P
  · refine ⟨h543.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row45)
    rw [← master row45]
    exact same h543 h533 c P
  · refine ⟨h547.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row45)
    rw [← master row45]
    exact same h547 h533 c P
  · refine ⟨h533.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row45)
    rw [← master row45]
    exact same h533 h533 c P
  · refine ⟨h551.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row45)
    rw [← master row45]
    exact same h551 h533 c P
  · refine ⟨h557.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row45)
    rw [← master row45]
    exact same h557 h533 c P
def f46 : Family := ⟨row46,[path563, path569, path573, path559, path577, path583]⟩
private theorem cert46 : Certified f46 := by
  intro l mem
  change l ∈ [path563, path569, path573, path559, path577, path583] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨h563.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row46)
    rw [← master row46]
    exact same h563 h559 c P
  · refine ⟨h569.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row46)
    rw [← master row46]
    exact same h569 h559 c P
  · refine ⟨h573.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row46)
    rw [← master row46]
    exact same h573 h559 c P
  · refine ⟨h559.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row46)
    rw [← master row46]
    exact same h559 h559 c P
  · refine ⟨h577.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row46)
    rw [← master row46]
    exact same h577 h559 c P
  · refine ⟨h583.legal,fun c P => ?_⟩
    change _ ↔ Guarantees c P (actual row46)
    rw [← master row46]
    exact same h583 h559 c P
def families : List Family := [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46]
theorem certified (x) (inside : x ∈ families) : Certified x := by
  simp only [families,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20
  · exact cert21
  · exact cert22
  · exact cert23
  · exact cert24
  · exact cert25
  · exact cert26
  · exact cert27
  · exact cert28
  · exact cert29
  · exact cert30
  · exact cert31
  · exact cert32
  · exact cert33
  · exact cert34
  · exact cert35
  · exact cert36
  · exact cert37
  · exact cert38
  · exact cert39
  · exact cert40
  · exact cert41
  · exact cert42
  · exact cert43
  · exact cert44
  · exact cert45
  · exact cert46
def paths : List (List Move) := families.flatMap Family.paths
theorem counts : families.length = 47 ∧ paths.length = 149 ∧ paths.Nodup ∧ (families.filter (fun f => f.paths.length > 1)).length = 22 := by decide +kernel
theorem maps_to_original : families.map Family.row = rows := rfl
#print axioms certified
#print axioms counts
end ChessMasterMoveOrders
