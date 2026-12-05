import ChessDefenseAdvance
import ChessQuickPlan
namespace ChessTalTactics45
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
private def p0 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b580c0000000066630060001000000 .black false false false false none
private def p1 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b500c0000000066630060001000008 .white false false false false none
private def p2 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b500c0000000066600060001300008 .black false false false false none
private def p3 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b5a0c0000000066600060001300008 .white false false false false none
private def p4 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b0a0c0000000066650060001300008 .black false false false false none
private def p5 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c2000000000a0c000000006665b060001300008 .white false false false false none
private def p6 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c2000000000a0c000000006665b060010300008 .black false false false false none
private def p7 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c2000000000a0c000000006665b060010800000 .white false false false false none
private def t0 := Plan.row [(⟨(0,0),(5,0),none⟩,p7,Plan.mate)]
private def t1 := Plan.row [(⟨(6,0),(7,0),none⟩,p6,t0)]
private def t2 := Plan.row [(⟨(5,3),(4,1),none⟩,p5,t1)]
private def p8 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b5a0c0000000066600060010300008 .black false false false false none
private def p9 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b5a0c0000000066600060010800000 .white false false false false none
private def t3 := Plan.row [(⟨(0,0),(5,0),none⟩,p9,Plan.mate)]
private def t4 := Plan.row [(⟨(4,3),(5,1),none⟩,p4,t2), (⟨(6,0),(7,0),none⟩,p8,t3)]
private def t5 := Plan.row [(⟨(6,6),(3,3),none⟩,p3,t4)]
private def t6 := Plan.row [(⟨(5,1),(5,0),none⟩,p2,t5)]
private def t7 := Plan.row [(⟨(3,3),(0,0),none⟩,p1,t6)]
private def p10 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b580c6000000006630060001000000 .black false false false false (some (0,2))
private def p11 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b500c6000000006630060001000008 .white false false false false none
private def p12 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b500c6000000006600060001300008 .black false false false false none
private def p13 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b5a0c6000000006600060001300008 .white false false false false none
private def p14 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b0a0c6000000006650060001300008 .black false false false false none
private def p15 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c2000000000a0c600000000665b060001300008 .white false false false false none
private def p16 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c2000000000a0c600000000665b060010300008 .black false false false false none
private def p17 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c2000000000a0c600000000665b060010800000 .white false false false false none
private def t8 := Plan.row [(⟨(0,0),(5,0),none⟩,p17,Plan.mate)]
private def t9 := Plan.row [(⟨(6,0),(7,0),none⟩,p16,t8)]
private def t10 := Plan.row [(⟨(5,3),(4,1),none⟩,p15,t9)]
private def p18 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b5a0c6000000006600060010300008 .black false false false false none
private def p19 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b5a0c6000000006600060010800000 .white false false false false none
private def t11 := Plan.row [(⟨(0,0),(5,0),none⟩,p19,Plan.mate)]
private def t12 := Plan.row [(⟨(4,3),(5,1),none⟩,p14,t10), (⟨(6,0),(7,0),none⟩,p18,t11)]
private def t13 := Plan.row [(⟨(6,6),(3,3),none⟩,p13,t12)]
private def t14 := Plan.row [(⟨(5,1),(5,0),none⟩,p12,t13)]
private def t15 := Plan.row [(⟨(3,3),(0,0),none⟩,p11,t14)]
private def p20 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b586c0000000006630000601000000 .black false false false false (some (2,2))
private def p21 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b506c0000000006630000601000008 .white false false false false none
private def p22 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20000000b506c0000000006600000601300008 .black false false false false none
private def p23 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b5a6c0000000006600000601300008 .white false false false false none
private def p24 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b0a6c0000000006650000601300008 .black false false false false none
private def p25 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c2000000000a6c000000000665b000601300008 .white false false false false none
private def p26 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c2000000000a6c000000000665b000610300008 .black false false false false none
private def p27 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c2000000000a6c000000000665b000610800000 .white false false false false none
private def t16 := Plan.row [(⟨(0,0),(5,0),none⟩,p27,Plan.mate)]
private def t17 := Plan.row [(⟨(6,0),(7,0),none⟩,p26,t16)]
private def t18 := Plan.row [(⟨(5,3),(4,1),none⟩,p25,t17)]
private def p28 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b5a6c0000000006600000610300008 .black false false false false none
private def p29 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20000000b5a6c0000000006600000610800000 .white false false false false none
private def t19 := Plan.row [(⟨(0,0),(5,0),none⟩,p29,Plan.mate)]
private def t20 := Plan.row [(⟨(4,3),(5,1),none⟩,p24,t18), (⟨(6,0),(7,0),none⟩,p28,t19)]
private def t21 := Plan.row [(⟨(6,6),(3,3),none⟩,p23,t20)]
private def t22 := Plan.row [(⟨(5,1),(5,0),none⟩,p22,t21)]
private def t23 := Plan.row [(⟨(3,3),(0,0),none⟩,p21,t22)]
private def p30 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20050000b080c0000000006630060601000000 .black false false false false none
private def p31 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20050000b000c0000000006630060601000008 .white false false false false none
private def p32 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20050000b000c0000000006600060601300008 .black false false false false none
private def p33 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20050000b0a0c0000000006600060601300008 .white false false false false none
private def p34 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c20050000b0a0c0000000006600060610300008 .black false false false false none
private def p35 := ChessDefenseAdvance.packed 0x7000009000c000c050000000c20050000b0a0c0000000006a00060610300008 .white false false false false none
private def t24 := Plan.row [(⟨(1,6),(6,1),none⟩,p35,Plan.mate)]
private def t25 := Plan.row [(⟨(6,0),(7,0),none⟩,p34,t24)]
private def t26 := Plan.row [(⟨(6,6),(3,3),none⟩,p33,t25)]
private def t27 := Plan.row [(⟨(5,1),(5,0),none⟩,p32,t26)]
private def t28 := Plan.row [(⟨(3,3),(0,0),none⟩,p31,t27)]
private def p36 := ChessDefenseAdvance.packed 0x70000090a0c00ac050050000c20000000b080c0000000006630060601000000 .black false false false false none
private def p37 := ChessDefenseAdvance.packed 0x70000090a0c00ac050050000c20000000b000c0000000006630060601000008 .white false false false false none
private def p38 := ChessDefenseAdvance.packed 0x70000090a0c00ac050050000c20000000b000c0000000006600060601300008 .black false false false false none
private def p39 := ChessDefenseAdvance.packed 0x7000009000c00ac050050000c20000000b0a0c0000000006600060601300008 .white false false false false none
private def p40 := ChessDefenseAdvance.packed 0x7000009000c00ac050050000c20000000b0a0c0000000006600060610300008 .black false false false false none
private def p41 := ChessDefenseAdvance.packed 0x7000009000c000c050050000c20000000b0a0c0000000006a00060610300008 .white false false false false none
private def t29 := Plan.row [(⟨(1,6),(6,1),none⟩,p41,Plan.mate)]
private def t30 := Plan.row [(⟨(6,0),(7,0),none⟩,p40,t29)]
private def t31 := Plan.row [(⟨(6,6),(3,3),none⟩,p39,t30)]
private def t32 := Plan.row [(⟨(5,1),(5,0),none⟩,p38,t31)]
private def t33 := Plan.row [(⟨(3,3),(0,0),none⟩,p37,t32)]
def board45 := p0
def plan45 := t7
theorem check45 : check .black 7 board45 plan45 = true := ChessQuickPlan.certified _ _ _ _ (by decide +kernel)
theorem forced45 : Forced .black 7 board45 := sound _ _ _ _ check45
def board46 := p10
def plan46 := t15
theorem check46 : check .black 7 board46 plan46 = true := ChessQuickPlan.certified _ _ _ _ (by decide +kernel)
theorem forced46 : Forced .black 7 board46 := sound _ _ _ _ check46
def board47 := p20
def plan47 := t23
theorem check47 : check .black 7 board47 plan47 = true := ChessQuickPlan.certified _ _ _ _ (by decide +kernel)
theorem forced47 : Forced .black 7 board47 := sound _ _ _ _ check47
def board48 := p30
def plan48 := t28
theorem check48 : check .black 5 board48 plan48 = true := ChessQuickPlan.certified _ _ _ _ (by decide +kernel)
theorem forced48 : Forced .black 5 board48 := sound _ _ _ _ check48
def board49 := p36
def plan49 := t33
theorem check49 : check .black 5 board49 plan49 = true := ChessQuickPlan.certified _ _ _ _ (by decide +kernel)
theorem forced49 : Forced .black 5 board49 := sound _ _ _ _ check49
#print axioms forced45
end ChessTalTactics45
