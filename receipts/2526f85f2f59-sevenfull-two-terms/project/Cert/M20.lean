import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked20 : good (H 20) 14 = true := by decide +kernel
#print axioms checked20

theorem checked21 : good (H 21) 14 = true := by decide +kernel
#print axioms checked21

theorem checked22 : good (H 22) 14 = true := by decide +kernel
#print axioms checked22

end Pack
