import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked38 : good (H 38) 16 = true := by decide +kernel
#print axioms checked38

end Pack
