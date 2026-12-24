import Screen

namespace BlackFour
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
theorem file1 : group 1 := by decide +kernel
#print axioms file1
end BlackFour
