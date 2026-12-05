import ChessDefenseAdvance
import ChessQuickPlan
namespace ChessTalTactics50
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
private def p0 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000520000000b080c0000000006630060601000000 .black false false false false none
private def p1 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000520000000b000c0000000006630060601000008 .white false false false false none
private def p2 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000520000000b000c0000000006600060601300008 .black false false false false none
private def p3 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000520000000b0a0c0000000006600060601300008 .white false false false false none
private def p4 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000520000000b0a0c0000000006600060610300008 .black false false false false none
private def p5 := ChessDefenseAdvance.packed 0x7000009000c000c050000000520000000b0a0c0000000006a00060610300008 .white false false false false none
private def t0 := Plan.row [(⟨(1,6),(6,1),none⟩,p5,Plan.mate)]
private def t1 := Plan.row [(⟨(6,0),(7,0),none⟩,p4,t0)]
private def t2 := Plan.row [(⟨(6,6),(3,3),none⟩,p3,t1)]
private def t3 := Plan.row [(⟨(5,1),(5,0),none⟩,p2,t2)]
private def t4 := Plan.row [(⟨(3,3),(0,0),none⟩,p1,t3)]
private def p6 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00000200b580c0000000006630060601000000 .black false false false false none
private def p7 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000002000580c000000000663b060601000000 .white false false false false none
private def p8 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000002000580c000000000663b060600100000 .black false false false false none
private def p9 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000002000500c000000000663b060600108000 .white false false false false none
private def t5 := Plan.row [(⟨(3,3),(3,0),none⟩,p9,Plan.mate)]
private def p10 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000002000580c000000000663b060610000000 .black false false false false none
private def p11 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000002000500c000000000663b060610000008 .white false false false false none
private def p12 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000002000500c000000000660b060610300008 .black false false false false none
private def p13 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000002000500c000000000660b060610800000 .white false false false false none
private def t6 := Plan.row [(⟨(0,0),(5,0),none⟩,p13,Plan.mate)]
private def t7 := Plan.row [(⟨(5,1),(5,0),none⟩,p12,t6)]
private def t8 := Plan.row [(⟨(3,3),(0,0),none⟩,p11,t7)]
private def t9 := Plan.row [(⟨(6,0),(5,0),none⟩,p8,t5), (⟨(6,0),(7,0),none⟩,p10,t8)]
private def t10 := Plan.row [(⟨(5,3),(4,1),none⟩,p7,t9)]
private def p14 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00020000b580c0000000006630060601000000 .black false false false false none
private def p15 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000200000580c000000000663b060601000000 .white false false false false none
private def p16 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000200000580c000000000663b060600100000 .black false false false false none
private def p17 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000200000500c000000000663b060600108000 .white false false false false none
private def t11 := Plan.row [(⟨(3,3),(3,0),none⟩,p17,Plan.mate)]
private def p18 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000200000580c000000000663b060610000000 .black false false false false none
private def p19 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000200000500c000000000663b060610000008 .white false false false false none
private def p20 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000200000500c000000000660b060610300008 .black false false false false none
private def p21 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000200000500c000000000660b060610800000 .white false false false false none
private def p22 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000000000500c000000000660b060612800000 .black false false false false none
private def p23 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000000000500c000000000660b060618000000 .white false false false false none
private def t12 := Plan.row [(⟨(5,0),(6,0),none⟩,p23,Plan.mate)]
private def t13 := Plan.row [(⟨(2,4),(6,0),none⟩,p22,t12)]
private def t14 := Plan.row [(⟨(0,0),(5,0),none⟩,p21,t13)]
private def t15 := Plan.row [(⟨(5,1),(5,0),none⟩,p20,t14)]
private def t16 := Plan.row [(⟨(3,3),(0,0),none⟩,p19,t15)]
private def t17 := Plan.row [(⟨(6,0),(5,0),none⟩,p16,t11), (⟨(6,0),(7,0),none⟩,p18,t16)]
private def t18 := Plan.row [(⟨(5,3),(4,1),none⟩,p15,t17)]
private def p24 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c02000000b580c0000000006630060601000000 .black false false false false none
private def p25 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c020000000580c000000000663b060601000000 .white false false false false none
private def p26 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c020000000580c000000000663b060600100000 .black false false false false none
private def p27 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c020000000500c000000000663b060600108000 .white false false false false none
private def t19 := Plan.row [(⟨(3,3),(3,0),none⟩,p27,Plan.mate)]
private def p28 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c020000000580c000000000663b060610000000 .black false false false false none
private def p29 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c020000000500c000000000663b060610008000 .white false false false false none
private def p30 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c020000000500c000000000660b060610308000 .black false false false false none
private def p31 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c020000000500c000000000660b060610800000 .white false false false false none
private def t20 := Plan.row [(⟨(3,0),(5,0),none⟩,p31,Plan.mate)]
private def t21 := Plan.row [(⟨(5,1),(5,0),none⟩,p30,t20)]
private def t22 := Plan.row [(⟨(3,3),(3,0),none⟩,p29,t21)]
private def t23 := Plan.row [(⟨(6,0),(5,0),none⟩,p26,t19), (⟨(6,0),(7,0),none⟩,p28,t22)]
private def t24 := Plan.row [(⟨(5,3),(4,1),none⟩,p25,t23)]
private def p32 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000200000000b580c0000000006630060601000000 .black false false false false none
private def p33 := ChessDefenseAdvance.packed 0x70000090a0c00ac0500000002000000000580c000000000663b060601000000 .white false false false false none
private def p34 := ChessDefenseAdvance.packed 0x70000090a0c00ac0500000002000000000580c000000000663b060600100000 .black false false false false none
private def p35 := ChessDefenseAdvance.packed 0x70000090a0c00ac0500000002000000000500c000000000663b060600108000 .white false false false false none
private def t25 := Plan.row [(⟨(3,3),(3,0),none⟩,p35,Plan.mate)]
private def p36 := ChessDefenseAdvance.packed 0x70000090a0c00ac0500000002000000000580c000000000663b060610000000 .black false false false false none
private def p37 := ChessDefenseAdvance.packed 0x70000090a0c00ac0500000002000000000500c000000000663b060610008000 .white false false false false none
private def p38 := ChessDefenseAdvance.packed 0x70000090a0c00ac0500000002000000000500c000000000660b060610308000 .black false false false false none
private def p39 := ChessDefenseAdvance.packed 0x70000090a0c00ac0500000002000000000500c000000000660b060610800000 .white false false false false none
private def t26 := Plan.row [(⟨(3,0),(5,0),none⟩,p39,Plan.mate)]
private def t27 := Plan.row [(⟨(5,1),(5,0),none⟩,p38,t26)]
private def t28 := Plan.row [(⟨(3,3),(3,0),none⟩,p37,t27)]
private def t29 := Plan.row [(⟨(6,0),(5,0),none⟩,p34,t25), (⟨(6,0),(7,0),none⟩,p36,t28)]
private def t30 := Plan.row [(⟨(5,3),(4,1),none⟩,p33,t29)]
def board50 := p0
def plan50 := t4
theorem check50 : check .black 5 board50 plan50 = true := ChessQuickPlan.certified _ _ _ _ (by decide +kernel)
theorem forced50 : Forced .black 5 board50 := sound _ _ _ _ check50
def board51 := p6
def plan51 := t10
theorem check51 : check .black 5 board51 plan51 = true := ChessQuickPlan.certified _ _ _ _ (by decide +kernel)
theorem forced51 : Forced .black 5 board51 := sound _ _ _ _ check51
def board52 := p14
def plan52 := t18
theorem check52 : check .black 7 board52 plan52 = true := ChessQuickPlan.certified _ _ _ _ (by decide +kernel)
theorem forced52 : Forced .black 7 board52 := sound _ _ _ _ check52
def board53 := p24
def plan53 := t24
theorem check53 : check .black 5 board53 plan53 = true := ChessQuickPlan.certified _ _ _ _ (by decide +kernel)
theorem forced53 : Forced .black 5 board53 := sound _ _ _ _ check53
def board54 := p32
def plan54 := t30
theorem check54 : check .black 5 board54 plan54 = true := ChessQuickPlan.certified _ _ _ _ (by decide +kernel)
theorem forced54 : Forced .black 5 board54 := sound _ _ _ _ check54
#print axioms forced50
end ChessTalTactics50
