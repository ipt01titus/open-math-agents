import ChessDefenseAdvance
import ChessTacticalTree
namespace ChessTalTactics0
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
private def p0 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b086c0050000006630000600100000 .black false false false false none
private def p1 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b006c0050000006630000600108000 .white false false false false none
private def t0 := Plan.row [(⟨(3,3),(3,0),none⟩,p1,Plan.mate)]
private def p2 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b586c0000000006630000601000000 .black false false false false none
private def p3 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b506c0000000006630000601000008 .white false false false false none
private def p4 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b506c0000000006600000601300008 .black false false false false none
private def p5 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b5a6c0000000006600000601300008 .white false false false false none
private def p6 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b0a6c0000000006650000601300008 .black false false false false none
private def p7 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c2000000000a6c000000000665b000601300008 .white false false false false none
private def p8 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c2000000000a6c000000000665b000610300008 .black false false false false none
private def p9 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c2000000000a6c000000000665b000610800000 .white false false false false none
private def t1 := Plan.row [(⟨(0,0),(5,0),none⟩,p9,Plan.mate)]
private def t2 := Plan.row [(⟨(6,0),(7,0),none⟩,p8,t1)]
private def t3 := Plan.row [(⟨(5,3),(4,1),none⟩,p7,t2)]
private def p10 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b5a6c0000000006600000610300008 .black false false false false none
private def p11 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b5a6c0000000006600000610800000 .white false false false false none
private def t4 := Plan.row [(⟨(0,0),(5,0),none⟩,p11,Plan.mate)]
private def t5 := Plan.row [(⟨(4,3),(5,1),none⟩,p6,t3), (⟨(6,0),(7,0),none⟩,p10,t4)]
private def t6 := Plan.row [(⟨(6,6),(3,3),none⟩,p5,t5)]
private def t7 := Plan.row [(⟨(5,1),(5,0),none⟩,p4,t6)]
private def t8 := Plan.row [(⟨(3,3),(0,0),none⟩,p3,t7)]
private def p12 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b086c0000000006630000651000000 .black false false false false none
private def p13 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c200000000086c000000000663b000651000000 .white false false false false none
private def p14 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c200000000086c000000000663b000650100000 .black false false false false none
private def p15 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c200000000006c000000000663b000650108000 .white false false false false none
private def t9 := Plan.row [(⟨(3,3),(3,0),none⟩,p15,Plan.mate)]
private def t10 := Plan.row [(⟨(6,0),(5,0),none⟩,p14,t9)]
private def t11 := Plan.row [(⟨(5,3),(4,1),none⟩,p13,t10)]
private def p16 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000005c20000000b086c0000000006630000601000000 .black false false false false none
private def p17 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000005c20000000b006c0000000006630000601008000 .white false false false false none
private def p18 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000005c20000000b006c0000000006600000601308000 .black false false false false none
private def p19 := ChessDefenseAdvance.packed 0x7000009000c00ac050000005c20000000b0a6c0000000006600000601308000 .white false false false false none
private def p20 := ChessDefenseAdvance.packed 0x7000009000c00ac050000005c20000000b0a6c0000000006600000610308000 .black false false false false none
private def p21 := ChessDefenseAdvance.packed 0x7000009000c000c050000005c20000000b0a6c0000000006a00000610308000 .white false false false false none
private def t12 := Plan.row [(⟨(1,6),(6,1),none⟩,p21,Plan.mate)]
private def t13 := Plan.row [(⟨(6,0),(7,0),none⟩,p20,t12)]
private def t14 := Plan.row [(⟨(6,6),(3,3),none⟩,p19,t13)]
private def t15 := Plan.row [(⟨(5,1),(5,0),none⟩,p18,t14)]
private def t16 := Plan.row [(⟨(3,3),(3,0),none⟩,p17,t15)]
private def p22 := ChessDefenseAdvance.packed 0x70009000a0c00ac050000000c00b000000080c0050000006630060600100000 .black false false false false none
private def p23 := ChessDefenseAdvance.packed 0x70009000a0c00ac050000000c00b000000000c0050000006630060600108000 .white false false false false none
private def t17 := Plan.row [(⟨(3,3),(3,0),none⟩,p23,Plan.mate)]
def board0 := p0
def plan0 := t0
theorem check0 : check .black 1 board0 plan0 = true := by decide +kernel
theorem forced0 : Forced .black 1 board0 := sound _ _ _ _ check0
def board1 := p2
def plan1 := t8
theorem check1 : check .black 7 board1 plan1 = true := by decide +kernel
theorem forced1 : Forced .black 7 board1 := sound _ _ _ _ check1
def board2 := p12
def plan2 := t11
theorem check2 : check .black 3 board2 plan2 = true := by decide +kernel
theorem forced2 : Forced .black 3 board2 := sound _ _ _ _ check2
def board3 := p16
def plan3 := t16
theorem check3 : check .black 5 board3 plan3 = true := by decide +kernel
theorem forced3 : Forced .black 5 board3 := sound _ _ _ _ check3
def board4 := p22
def plan4 := t17
theorem check4 : check .black 1 board4 plan4 = true := by decide +kernel
theorem forced4 : Forced .black 1 board4 := sound _ _ _ _ check4
#print axioms forced0
end ChessTalTactics0
