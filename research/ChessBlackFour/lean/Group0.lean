import Screen

namespace BlackFour
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
theorem file0 : group 0 := by decide +kernel
#print axioms file0
end BlackFour
