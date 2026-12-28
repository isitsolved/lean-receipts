import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked41 : good (H 41) 16 = true := by decide +kernel
#print axioms checked41

end Pack
