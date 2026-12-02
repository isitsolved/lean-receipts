import MenageBasic
namespace Menage
set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
theorem exceptional_values : T 6 1 = 80 ∧ T 6 2 = 82 ∧ T 6 3 = 80 := by decide
end Menage
