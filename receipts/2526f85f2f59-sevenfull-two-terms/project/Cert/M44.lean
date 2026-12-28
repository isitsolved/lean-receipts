import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked44 : good (H 44) 16 = true := by decide +kernel
#print axioms checked44

end Pack
