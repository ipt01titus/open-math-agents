import Screen

namespace BlackFour
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
theorem file4 : group 4 := by decide +kernel
#print axioms file4
end BlackFour
