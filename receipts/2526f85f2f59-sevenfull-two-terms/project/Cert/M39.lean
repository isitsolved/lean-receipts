import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked39 : good (H 39) 16 = true := by decide +kernel
#print axioms checked39

end Pack
