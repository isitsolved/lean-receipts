import Pack

namespace Pack
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked2 : good (H 2) 8 = true := by decide +kernel
#print axioms checked2

theorem checked3 : good (H 3) 8 = true := by decide +kernel
#print axioms checked3

theorem checked4 : good (H 4) 9 = true := by decide +kernel
#print axioms checked4

theorem checked5 : good (H 5) 10 = true := by decide +kernel
#print axioms checked5

theorem checked6 : good (H 6) 10 = true := by decide +kernel
#print axioms checked6

theorem checked7 : good (H 7) 11 = true := by decide +kernel
#print axioms checked7

theorem checked8 : good (H 8) 11 = true := by decide +kernel
#print axioms checked8

theorem checked9 : good (H 9) 11 = true := by decide +kernel
#print axioms checked9

end Pack
