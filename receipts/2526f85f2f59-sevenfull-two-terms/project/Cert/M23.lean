import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked23 : good (H 23) 14 = true := by decide +kernel
#print axioms checked23

theorem checked24 : good (H 24) 14 = true := by decide +kernel
#print axioms checked24

theorem checked25 : good (H 25) 14 = true := by decide +kernel
#print axioms checked25

end Pack
