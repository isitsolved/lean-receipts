import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked47 : good (H 47) 16 = true := by decide +kernel
#print axioms checked47

end Pack
