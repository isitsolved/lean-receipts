import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked45 : good (H 45) 16 = true := by decide +kernel
#print axioms checked45

end Pack
