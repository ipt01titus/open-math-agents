import ChessDefenseAdvance
import ChessTacticalTree
namespace ChessTalTactics30
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
private def p0 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000080c0000000006635060601000000 .black false false false false none
private def p1 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0000000006635060601008000 .white false false false false none
private def p2 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0000000006605060601308000 .black false false false false none
private def p3 := ChessDefenseAdvance.packed 0x70000000a0c00ac050000000c00b000000000c0000000006605060601908000 .white false false false false none
private def t0 := Plan.row [(⟨(5,7),(5,0),none⟩,p3,Plan.mate)]
private def t1 := Plan.row [(⟨(5,1),(5,0),none⟩,p2,t0)]
private def t2 := Plan.row [(⟨(3,3),(3,0),none⟩,p1,t1)]
private def p4 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000580c0000000006630060601000000 .black false false false false none
private def p5 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000500c0000000006630060601000008 .white false false false false none
private def p6 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000500c0000000006600060601300008 .black false false false false none
private def p7 := ChessDefenseAdvance.packed 0x70000000a0c00ac050000000c00b000000500c0000000006600060601900008 .white false false false false none
private def t3 := Plan.row [(⟨(5,7),(5,0),none⟩,p7,Plan.mate)]
private def t4 := Plan.row [(⟨(5,1),(5,0),none⟩,p6,t3)]
private def t5 := Plan.row [(⟨(3,3),(0,0),none⟩,p5,t4)]
private def p8 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000080c0000000006630060601500000 .black false false false false none
private def p9 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0000000006680060601500000 .white false false false false none
private def p10 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0000000006680060610500000 .black false false false false none
private def p11 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0000000006600060610800000 .white false false false false none
private def t6 := Plan.row [(⟨(5,1),(5,0),none⟩,p11,Plan.mate)]
private def t7 := Plan.row [(⟨(6,0),(7,0),none⟩,p10,t6)]
private def t8 := Plan.row [(⟨(3,3),(5,1),none⟩,p9,t7)]
private def p12 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c50b000000080c0000000006630060601000000 .black false false false false none
private def p13 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c50b000000000c0000000006630060601000008 .white false false false false none
private def p14 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c50b000000000c0000000006600060601300008 .black false false false false none
private def p15 := ChessDefenseAdvance.packed 0x7900000000c00ac050000000c50b0000000a0c0000000006600060601300008 .white false false false false none
private def p16 := ChessDefenseAdvance.packed 0x7900000000c00ac050000000c00b000000050c0000000006600060601300008 .black false false false false none
private def p17 := ChessDefenseAdvance.packed 0x7000000000c00ac050000000c00b000000050c0000000006600060601900008 .white false false false false none
private def t9 := Plan.row [(⟨(5,7),(5,0),none⟩,p17,Plan.mate)]
private def p18 := ChessDefenseAdvance.packed 0x7900000000c00ac050000000c00b0000000a0c0000500006600060601300008 .black false false false false none
private def p19 := ChessDefenseAdvance.packed 0x7000000000c00ac050000000c00b0000000a0c0000500006600060601900008 .white false false false false none
private def t10 := Plan.row [(⟨(5,7),(5,0),none⟩,p19,Plan.mate)]
private def p20 := ChessDefenseAdvance.packed 0x7900000000c00ac050000000c50b0000000a0c0000000006600060610300008 .black false false false false none
private def p21 := ChessDefenseAdvance.packed 0x7900000000c00ac050000000c50b0000000a0c0000000006600060610800000 .white false false false false none
private def t11 := Plan.row [(⟨(0,0),(5,0),none⟩,p21,Plan.mate)]
private def t12 := Plan.row [(⟨(5,4),(3,3),none⟩,p16,t9), (⟨(5,4),(4,2),none⟩,p18,t10), (⟨(6,0),(7,0),none⟩,p20,t11)]
private def t13 := Plan.row [(⟨(6,6),(3,3),none⟩,p15,t12)]
private def t14 := Plan.row [(⟨(5,1),(5,0),none⟩,p14,t13)]
private def t15 := Plan.row [(⟨(3,3),(0,0),none⟩,p13,t14)]
private def p22 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000080c0000000006630060651000000 .black false false false false none
private def p23 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0000000006630060651000008 .white false false false false none
private def p24 := ChessDefenseAdvance.packed 0x79000000a0c00ac050000000c00b000000000c0000000006600060651300008 .black false false false false none
private def p25 := ChessDefenseAdvance.packed 0x70000000a0c00ac050000000c00b000000000c0000000006600060651900008 .white false false false false none
private def t16 := Plan.row [(⟨(5,7),(5,0),none⟩,p25,Plan.mate)]
private def t17 := Plan.row [(⟨(5,1),(5,0),none⟩,p24,t16)]
private def t18 := Plan.row [(⟨(3,3),(0,0),none⟩,p23,t17)]
def board30 := p0
def plan30 := t2
theorem check30 : check .black 3 board30 plan30 = true := by decide +kernel
theorem forced30 : Forced .black 3 board30 := sound _ _ _ _ check30
def board31 := p4
def plan31 := t5
theorem check31 : check .black 3 board31 plan31 = true := by decide +kernel
theorem forced31 : Forced .black 3 board31 := sound _ _ _ _ check31
def board32 := p8
def plan32 := t8
theorem check32 : check .black 3 board32 plan32 = true := by decide +kernel
theorem forced32 : Forced .black 3 board32 := sound _ _ _ _ check32
def board33 := p12
def plan33 := t15
theorem check33 : check .black 5 board33 plan33 = true := by decide +kernel
theorem forced33 : Forced .black 5 board33 := sound _ _ _ _ check33
def board34 := p22
def plan34 := t18
theorem check34 : check .black 3 board34 plan34 = true := by decide +kernel
theorem forced34 : Forced .black 3 board34 := sound _ _ _ _ check34
#print axioms forced30
end ChessTalTactics30
