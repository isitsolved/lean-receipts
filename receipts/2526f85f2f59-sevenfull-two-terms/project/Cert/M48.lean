import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked48 : good (H 48) 16 = true := by decide +kernel
#print axioms checked48

end Pack
