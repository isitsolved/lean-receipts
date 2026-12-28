import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked35 : good (H 35) 15 = true := by decide +kernel
#print axioms checked35

end Pack
