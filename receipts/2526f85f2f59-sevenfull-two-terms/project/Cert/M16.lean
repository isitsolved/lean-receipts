import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked16 : good (H 16) 13 = true := by decide +kernel
#print axioms checked16

theorem checked17 : good (H 17) 13 = true := by decide +kernel
#print axioms checked17

theorem checked18 : good (H 18) 13 = true := by decide +kernel
#print axioms checked18

theorem checked19 : good (H 19) 13 = true := by decide +kernel
#print axioms checked19

end Pack
