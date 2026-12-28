import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked43 : good (H 43) 16 = true := by decide +kernel
#print axioms checked43

end Pack
