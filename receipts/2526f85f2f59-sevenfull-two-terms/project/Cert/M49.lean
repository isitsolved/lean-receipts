import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked49 : good (H 49) 16 = true := by decide +kernel
#print axioms checked49

end Pack
