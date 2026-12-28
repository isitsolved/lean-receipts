import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked32 : good (H 32) 15 = true := by decide +kernel
#print axioms checked32

theorem checked33 : good (H 33) 15 = true := by decide +kernel
#print axioms checked33

end Pack
