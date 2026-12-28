import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked42 : good (H 42) 16 = true := by decide +kernel
#print axioms checked42

end Pack
