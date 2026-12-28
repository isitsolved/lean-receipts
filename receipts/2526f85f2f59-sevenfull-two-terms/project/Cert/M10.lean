import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked10 : good (H 10) 12 = true := by decide +kernel
#print axioms checked10

theorem checked11 : good (H 11) 12 = true := by decide +kernel
#print axioms checked11

theorem checked12 : good (H 12) 12 = true := by decide +kernel
#print axioms checked12

theorem checked13 : good (H 13) 12 = true := by decide +kernel
#print axioms checked13

theorem checked14 : good (H 14) 13 = true := by decide +kernel
#print axioms checked14

theorem checked15 : good (H 15) 13 = true := by decide +kernel
#print axioms checked15

end Pack
