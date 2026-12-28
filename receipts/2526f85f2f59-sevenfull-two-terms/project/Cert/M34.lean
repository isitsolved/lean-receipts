import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked34 : good (H 34) 15 = true := by decide +kernel
#print axioms checked34

end Pack
