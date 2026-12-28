import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked26 : good (H 26) 14 = true := by decide +kernel
#print axioms checked26

theorem checked27 : good (H 27) 14 = true := by decide +kernel
#print axioms checked27

end Pack
