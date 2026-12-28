import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked50 : good (H 50) 16 = true := by decide +kernel
#print axioms checked50

end Pack
