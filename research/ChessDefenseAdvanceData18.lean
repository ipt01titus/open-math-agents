import ChessDefenseAdvance
namespace ChessDefenseAdvance18
open OMA.S_wp_first_move_advantage_in_chess ChessDefenseAdvance
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def p2 : Position := packed 0x9ba78a09cccccccc00000b000000000000000000005000006666666630412453 .white true true true true (none)
def p00 : Position := packed 0x90a78a09cccccccc00b00b000500000000000000000000006666666630412453 .white true true true true (none)
theorem c00 : third p00 = true := by decide
#print axioms c00
def p01 : Position := packed 0x90a78a09cccccccc00b00b000005000000000000000000006666666630412453 .white true true true true (none)
theorem c01 : third p01 = true := by decide
#print axioms c01
def p02 : Position := packed 0x90a78a09cccccccc00b00b000000000050000000000000006666666630412453 .white true true true true (none)
theorem c02 : third p02 = true := by decide
#print axioms c02
def p03 : Position := packed 0x90a78a09cccccccc00b00b000000000000005000000000006666666630412453 .white true true true true (none)
theorem c03 : third p03 = true := by decide
#print axioms c03
def p04 : Position := packed 0x90a78a09cccccccc00b00b000000000000000000000000006666666635412453 .white true true true true (none)
theorem c04 : third p04 = true := by decide
#print axioms c04
def p05 : Position := packed 0x90a78a09cccccccc00b00b000000000000000000005000006666666603412453 .white false true true true (none)
theorem c05 : third p05 = true := by decide
#print axioms c05
def p06 : Position := packed 0x90a78a09cccccccc00b00b000000000000000000005005006666666630412403 .white true true true true (none)
theorem c06 : third p06 = true := by decide
#print axioms c06
def p07 : Position := packed 0x90a78a09cccccccc00b00b000000000000000000005000056666666630412403 .white true true true true (none)
theorem c07 : third p07 = true := by decide
#print axioms c07
def p08 : Position := packed 0x90a78a09cccccccc00b00b000000000000000000605000000666666630412453 .white true true true true (none)
theorem c08 : third p08 = true := by decide
#print axioms c08
def p09 : Position := packed 0x90a78a09cccccccc00b00b000000000000000000065000006066666630412453 .white true true true true (none)
theorem c09 : third p09 = true := by decide
#print axioms c09
def p10 : Position := packed 0x90a78a09cccccccc00b00b000000000000000000005600006660666630412453 .white true true true true (none)
theorem c10 : third p10 = true := by decide
#print axioms c10
def p11 : Position := packed 0x90a78a09cccccccc00b00b000000000000000000005060006666066630412453 .white true true true true (none)
theorem c11 : third p11 = true := by decide
#print axioms c11
def p12 : Position := packed 0x90a78a09cccccccc00b00b000000000000000000005006006666606630412453 .white true true true true (none)
theorem c12 : third p12 = true := by decide
#print axioms c12
def p13 : Position := packed 0x90a78a09cccccccc00b00b000000000000000000005000606666660630412453 .white true true true true (none)
theorem c13 : third p13 = true := by decide
#print axioms c13
def p14 : Position := packed 0x90a78a09cccccccc00b00b000000000000000000005000066666666030412453 .white true true true true (none)
theorem c14 : third p14 = true := by decide
#print axioms c14
def p15 : Position := packed 0x90a78a09cccccccc00b00b000000000060000000005000000666666630412453 .white true true true true (none)
theorem c15 : third p15 = true := by decide
#print axioms c15
def p16 : Position := packed 0x90a78a09cccccccc00b00b000000000006000000005000006066666630412453 .white true true true true (none)
theorem c16 : third p16 = true := by decide
#print axioms c16
def p17 : Position := packed 0x90a78a09cccccccc00b00b000000000000060000005000006660666630412453 .white true true true true (none)
theorem c17 : third p17 = true := by decide
#print axioms c17
def p18 : Position := packed 0x90a78a09cccccccc00b00b000000000000006000005000006666066630412453 .white true true true true (none)
theorem c18 : third p18 = true := by decide
#print axioms c18
def p19 : Position := packed 0x90a78a09cccccccc00b00b000000000000000600005000006666606630412453 .white true true true true (none)
theorem c19 : third p19 = true := by decide
#print axioms c19
def p20 : Position := packed 0x90a78a09cccccccc00b00b000000000000000060005000006666660630412453 .white true true true true (none)
theorem c20 : third p20 = true := by decide
#print axioms c20
def p21 : Position := packed 0x90a78a09cccccccc00b00b000000000000000006005000006666666030412453 .white true true true true (none)
theorem c21 : third p21 = true := by decide
#print axioms c21
end ChessDefenseAdvance18
