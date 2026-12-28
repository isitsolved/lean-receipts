import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked28 : good (H 28) 15 = true := by decide +kernel
#print axioms checked28

theorem checked29 : good (H 29) 15 = true := by decide +kernel
#print axioms checked29

end Pack
