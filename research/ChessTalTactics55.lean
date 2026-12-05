import ChessDefenseAdvance
import ChessQuickPlan
namespace ChessTalTactics55
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
private def p0 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00000000b580c0200000006630060601000000 .black false false false false none
private def p1 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000000000580c020000000663b060601000000 .white false false false false none
private def p2 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000000000580c020000000663b060600100000 .black false false false false none
private def p3 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000000000500c020000000663b060600108000 .white false false false false none
private def t0 := Plan.row [(⟨(3,3),(3,0),none⟩,p3,Plan.mate)]
private def p4 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000000000580c020000000663b060610000000 .black false false false false none
private def p5 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000000000500c020000000663b060610000008 .white false false false false none
private def p6 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000000000500c020000000660b060610300008 .black false false false false none
private def p7 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000000000500c020000000660b060610800000 .white false false false false none
private def t1 := Plan.row [(⟨(0,0),(5,0),none⟩,p7,Plan.mate)]
private def t2 := Plan.row [(⟨(5,1),(5,0),none⟩,p6,t1)]
private def t3 := Plan.row [(⟨(3,3),(0,0),none⟩,p5,t2)]
private def t4 := Plan.row [(⟨(6,0),(5,0),none⟩,p2,t0), (⟨(6,0),(7,0),none⟩,p4,t3)]
private def t5 := Plan.row [(⟨(5,3),(4,1),none⟩,p1,t4)]
private def p8 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b580c0000000006630060600100000 .black false false false false none
private def p9 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b500c0000000006630060600100008 .white false false false false none
private def t6 := Plan.row [(⟨(3,3),(0,0),none⟩,p9,Plan.mate)]
private def p10 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b580c0000000006630060610000000 .black false false false false none
private def p11 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b500c0000000006630060610000008 .white false false false false none
private def p12 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b500c0000000006600060610300008 .black false false false false none
private def p13 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b500c0000000006600060610800000 .white false false false false none
private def t7 := Plan.row [(⟨(0,0),(5,0),none⟩,p13,Plan.mate)]
private def t8 := Plan.row [(⟨(5,1),(5,0),none⟩,p12,t7)]
private def t9 := Plan.row [(⟨(3,3),(0,0),none⟩,p11,t8)]
private def p14 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b580c0060000006030060601000000 .black false false false false none
private def p15 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b500c0060000006030060601000008 .white false false false false none
private def p16 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b500c0060000006000060601300008 .black false false false false none
private def p17 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b5a0c0060000006000060601300008 .white false false false false none
private def p18 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b0a0c0060000006050060601300008 .black false false false false none
private def p19 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c2000000000a0c006000000605b060601300008 .white false false false false none
private def t10 := Plan.row [(⟨(5,3),(4,1),none⟩,p19,Plan.mate)]
private def p20 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b5a0c0060000006000060610300008 .black false false false false none
private def p21 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b5a0c0060000006000060610800000 .white false false false false none
private def t11 := Plan.row [(⟨(0,0),(5,0),none⟩,p21,Plan.mate)]
private def t12 := Plan.row [(⟨(4,3),(5,1),none⟩,p18,t10), (⟨(6,0),(7,0),none⟩,p20,t11)]
private def t13 := Plan.row [(⟨(6,6),(3,3),none⟩,p17,t12)]
private def t14 := Plan.row [(⟨(5,1),(5,0),none⟩,p16,t13)]
private def t15 := Plan.row [(⟨(3,3),(0,0),none⟩,p15,t14)]
private def p22 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000006b580c0000000006030060601000000 .black false false false false (some (6,2))
private def p23 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000006b500c0000000006030060601000008 .white false false false false none
private def p24 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000006b500c0000000006000060601300008 .black false false false false none
private def p25 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000006b5a0c0000000006000060601300008 .white false false false false none
private def p26 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000006b0a0c0000000006050060601300008 .black false false false false none
private def p27 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c2000000600a0c000000000605b060601300008 .white false false false false none
private def t16 := Plan.row [(⟨(5,3),(4,1),none⟩,p27,Plan.mate)]
private def p28 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000006b5a0c0000000006000060610300008 .black false false false false none
private def p29 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000006b5a0c0000000006000060610800000 .white false false false false none
private def t17 := Plan.row [(⟨(0,0),(5,0),none⟩,p29,Plan.mate)]
private def t18 := Plan.row [(⟨(4,3),(5,1),none⟩,p26,t16), (⟨(6,0),(7,0),none⟩,p28,t17)]
private def t19 := Plan.row [(⟨(6,6),(3,3),none⟩,p25,t18)]
private def t20 := Plan.row [(⟨(5,1),(5,0),none⟩,p24,t19)]
private def t21 := Plan.row [(⟨(3,3),(0,0),none⟩,p23,t20)]
def board55 := p0
def plan55 := t5
theorem check55 : check .black 5 board55 plan55 = true := ChessQuickPlan.certified _ _ _ _ (by decide +kernel)
theorem forced55 : Forced .black 5 board55 := sound _ _ _ _ check55
def board56 := p8
def plan56 := t6
theorem check56 : check .black 1 board56 plan56 = true := ChessQuickPlan.certified _ _ _ _ (by decide +kernel)
theorem forced56 : Forced .black 1 board56 := sound _ _ _ _ check56
def board57 := p10
def plan57 := t9
theorem check57 : check .black 3 board57 plan57 = true := ChessQuickPlan.certified _ _ _ _ (by decide +kernel)
theorem forced57 : Forced .black 3 board57 := sound _ _ _ _ check57
def board58 := p14
def plan58 := t15
theorem check58 : check .black 5 board58 plan58 = true := ChessQuickPlan.certified _ _ _ _ (by decide +kernel)
theorem forced58 : Forced .black 5 board58 := sound _ _ _ _ check58
def board59 := p22
def plan59 := t21
theorem check59 : check .black 5 board59 plan59 = true := ChessQuickPlan.certified _ _ _ _ (by decide +kernel)
theorem forced59 : Forced .black 5 board59 := sound _ _ _ _ check59
#print axioms forced55
end ChessTalTactics55
