import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked30 : good (H 30) 15 = true := by decide +kernel
#print axioms checked30

theorem checked31 : good (H 31) 15 = true := by decide +kernel
#print axioms checked31

end Pack
