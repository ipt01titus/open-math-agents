import ChessDefenseAdvance
namespace ChessDefenseAdvance05
open OMA.S_wp_first_move_advantage_in_chess ChessDefenseAdvance
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def p2 : Position := packed 0x9ba78a09cccccccc00000b000000000000000600000000006666606635412453 .white true true true true (none)
def p00 : Position := packed 0x90a78a09cccccccc00b00b000000000000000600500000006666606630412453 .white true true true true (none)
theorem c00 : third p00 = true := by decide
#print axioms c00
def p01 : Position := packed 0x90a78a09cccccccc00b00b000000000000000600005000006666606630412453 .white true true true true (none)
theorem c01 : third p01 = true := by decide
#print axioms c01
def p02 : Position := packed 0x90a78a09cccccccc00b00b000000000000000602000000006666606635410453 .white true true true true (none)
theorem c02 : third p02 = true := by decide
#print axioms c02
def p03 : Position := packed 0x90a78a09cccccccc00b00b000000000000000600000000206666606635410453 .white true true true true (none)
theorem c03 : third p03 = true := by decide
#print axioms c03
def p04 : Position := packed 0x90a78a09cccccccc00b00b000000000000000600000000006666626635410453 .white true true true true (none)
theorem c04 : third p04 = true := by decide
#print axioms c04
def p05 : Position := packed 0x90a78a09cccccccc00b00b000000000000000600000005006666606635412403 .white true true true true (none)
theorem c05 : third p05 = true := by decide
#print axioms c05
def p06 : Position := packed 0x90a78a09cccccccc00b00b000000000000000600000000056666606635412403 .white true true true true (none)
theorem c06 : third p06 = true := by decide
#print axioms c06
def p07 : Position := packed 0x90a78a09cccccccc00b00b000000060000000000000000006666606635412453 .white true true true true (none)
theorem c07 : third p07 = true := by decide
#print axioms c07
def p08 : Position := packed 0x90a78a09cccccccc00b00b000000000000000600600000000666606635412453 .white true true true true (none)
theorem c08 : third p08 = true := by decide
#print axioms c08
def p09 : Position := packed 0x90a78a09cccccccc00b00b000000000000000600060000006066606635412453 .white true true true true (none)
theorem c09 : third p09 = true := by decide
#print axioms c09
def p10 : Position := packed 0x90a78a09cccccccc00b00b000000000000000600006000006606606635412453 .white true true true true (none)
theorem c10 : third p10 = true := by decide
#print axioms c10
def p11 : Position := packed 0x90a78a09cccccccc00b00b000000000000000600000600006660606635412453 .white true true true true (none)
theorem c11 : third p11 = true := by decide
#print axioms c11
def p12 : Position := packed 0x90a78a09cccccccc00b00b000000000000000600000060006666006635412453 .white true true true true (none)
theorem c12 : third p12 = true := by decide
#print axioms c12
def p13 : Position := packed 0x90a78a09cccccccc00b00b000000000000000600000000606666600635412453 .white true true true true (none)
theorem c13 : third p13 = true := by decide
#print axioms c13
def p14 : Position := packed 0x90a78a09cccccccc00b00b000000000000000600000000066666606035412453 .white true true true true (none)
theorem c14 : third p14 = true := by decide
#print axioms c14
def p15 : Position := packed 0x90a78a09cccccccc00b00b000000000060000600000000000666606635412453 .white true true true true (none)
theorem c15 : third p15 = true := by decide
#print axioms c15
def p16 : Position := packed 0x90a78a09cccccccc00b00b000000000006000600000000006066606635412453 .white true true true true (none)
theorem c16 : third p16 = true := by decide
#print axioms c16
def p17 : Position := packed 0x90a78a09cccccccc00b00b000000000000600600000000006606606635412453 .white true true true true (none)
theorem c17 : third p17 = true := by decide
#print axioms c17
def p18 : Position := packed 0x90a78a09cccccccc00b00b000000000000060600000000006660606635412453 .white true true true true (none)
theorem c18 : third p18 = true := by decide
#print axioms c18
def p19 : Position := packed 0x90a78a09cccccccc00b00b000000000000006600000000006666006635412453 .white true true true true (none)
theorem c19 : third p19 = true := by decide
#print axioms c19
def p20 : Position := packed 0x90a78a09cccccccc00b00b000000000000000660000000006666600635412453 .white true true true true (none)
theorem c20 : third p20 = true := by decide
#print axioms c20
def p21 : Position := packed 0x90a78a09cccccccc00b00b000000000000000606000000006666606035412453 .white true true true true (none)
theorem c21 : third p21 = true := by decide
#print axioms c21
end ChessDefenseAdvance05
