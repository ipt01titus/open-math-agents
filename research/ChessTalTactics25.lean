import ChessDefenseAdvance
import ChessTacticalTree
namespace ChessTalTactics25
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
private def p0 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000080c6050000006630060001000000 .black false false false false (some (0,2))
private def p1 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c6050000006680060001000000 .white false false false false none
private def p2 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c6050000006680060010000000 .black false false false false none
private def p3 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c6050000006600060010080000 .white false false false false none
private def p4 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c6000000006600060010580000 .black false false false false none
private def p5 := ChessDefenseAdvance.packed 0x70000000a0c00ac050000000c00b000000000c6000000006600060010980000 .white false false false false none
private def t0 := Plan.row [(⟨(5,7),(5,0),none⟩,p5,Plan.mate)]
private def t1 := Plan.row [(⟨(6,2),(5,0),none⟩,p4,t0)]
private def t2 := Plan.row [(⟨(5,1),(4,0),none⟩,p3,t1)]
private def t3 := Plan.row [(⟨(6,0),(7,0),none⟩,p2,t2)]
private def t4 := Plan.row [(⟨(3,3),(5,1),none⟩,p1,t3)]
private def p6 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000080c0050006006630000601000000 .black false false false false none
private def p7 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0050006006680000601000000 .white false false false false none
private def p8 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0050006006680000610000000 .black false false false false none
private def p9 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0050006006600000610080000 .white false false false false none
private def p10 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0000006006600000610580000 .black false false false false none
private def p11 := ChessDefenseAdvance.packed 0x70000000a0c00ac050000000c00b000000000c0000006006600000610980000 .white false false false false none
private def t5 := Plan.row [(⟨(5,7),(5,0),none⟩,p11,Plan.mate)]
private def t6 := Plan.row [(⟨(6,2),(5,0),none⟩,p10,t5)]
private def t7 := Plan.row [(⟨(5,1),(4,0),none⟩,p9,t6)]
private def t8 := Plan.row [(⟨(6,0),(7,0),none⟩,p8,t7)]
private def t9 := Plan.row [(⟨(3,3),(5,1),none⟩,p7,t8)]
private def p12 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000086c0050000006630000601000000 .black false false false false (some (2,2))
private def p13 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000006c0050000006680000601000000 .white false false false false none
private def p14 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000006c0050000006680000610000000 .black false false false false none
private def p15 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000006c0050000006600000610080000 .white false false false false none
private def p16 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000006c0000000006600000610580000 .black false false false false none
private def p17 := ChessDefenseAdvance.packed 0x70000000a0c00ac050000000c00b000000006c0000000006600000610980000 .white false false false false none
private def t10 := Plan.row [(⟨(5,7),(5,0),none⟩,p17,Plan.mate)]
private def t11 := Plan.row [(⟨(6,2),(5,0),none⟩,p16,t10)]
private def t12 := Plan.row [(⟨(5,1),(4,0),none⟩,p15,t11)]
private def t13 := Plan.row [(⟨(6,0),(7,0),none⟩,p14,t12)]
private def t14 := Plan.row [(⟨(3,3),(5,1),none⟩,p13,t13)]
private def p18 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000080c0050000006630060600100000 .black false false false false none
private def p19 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0050000006680060600100000 .white false false false false none
private def t15 := Plan.row [(⟨(3,3),(5,1),none⟩,p19,Plan.mate)]
private def p20 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000080c0050000006630060610000000 .black false false false false none
private def p21 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0050000006630060610000008 .white false false false false none
private def p22 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0050000006600060610300008 .black false false false false none
private def p23 := ChessDefenseAdvance.packed 0x70000000a0c00ac050000000c00b000000000c0050000006600060610900008 .white false false false false none
private def p24 := ChessDefenseAdvance.packed 0x70000000a0c00ac050000000c00b000000000c0000000006600060610500008 .black false false false false none
private def p25 := ChessDefenseAdvance.packed 0x70000000a0c00ac050000000c00b000000000c0000000006600060610800000 .white false false false false none
private def t16 := Plan.row [(⟨(0,0),(5,0),none⟩,p25,Plan.mate)]
private def t17 := Plan.row [(⟨(6,2),(5,0),none⟩,p24,t16)]
private def t18 := Plan.row [(⟨(5,7),(5,0),none⟩,p23,t17)]
private def p26 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0000000006630060610500008 .black false false false false none
private def p27 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0000000006630060610800000 .white false false false false none
private def p28 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0000000006600060610300000 .black false false false false none
private def p29 := ChessDefenseAdvance.packed 0x70000000a0c00ac050000000c00b000000000c0000000006600060610900000 .white false false false false none
private def t19 := Plan.row [(⟨(5,7),(5,0),none⟩,p29,Plan.mate)]
private def t20 := Plan.row [(⟨(5,1),(5,0),none⟩,p28,t19)]
private def t21 := Plan.row [(⟨(0,0),(5,0),none⟩,p27,t20)]
private def t22 := Plan.row [(⟨(5,1),(5,0),none⟩,p22,t18), (⟨(6,2),(5,0),none⟩,p26,t21)]
private def t23 := Plan.row [(⟨(3,3),(0,0),none⟩,p21,t22)]
def board25 := p0
def plan25 := t4
theorem check25 : check .black 5 board25 plan25 = true := by decide +kernel
theorem forced25 : Forced .black 5 board25 := sound _ _ _ _ check25
def board26 := p6
def plan26 := t9
theorem check26 : check .black 5 board26 plan26 = true := by decide +kernel
theorem forced26 : Forced .black 5 board26 := sound _ _ _ _ check26
def board27 := p12
def plan27 := t14
theorem check27 : check .black 5 board27 plan27 = true := by decide +kernel
theorem forced27 : Forced .black 5 board27 := sound _ _ _ _ check27
def board28 := p18
def plan28 := t15
theorem check28 : check .black 1 board28 plan28 = true := by decide +kernel
theorem forced28 : Forced .black 1 board28 := sound _ _ _ _ check28
def board29 := p20
def plan29 := t23
theorem check29 : check .black 5 board29 plan29 = true := by decide +kernel
theorem forced29 : Forced .black 5 board29 := sound _ _ _ _ check29
#print axioms forced25
end ChessTalTactics25
