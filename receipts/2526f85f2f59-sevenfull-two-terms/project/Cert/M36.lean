import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked36 : good (H 36) 15 = true := by decide +kernel
#print axioms checked36

end Pack
