import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked40 : good (H 40) 16 = true := by decide +kernel
#print axioms checked40

end Pack
