import ParityProof.Masks35L
import ParityProof.Masks35R
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
def row35 (l : (Nat × List (Nat × Nat))) : Bool := complete35R.all fun r => (l.1 &&& r.1 != 0) || l.2.all (fun a => r.2.all fun b => a.1 &&& b.2 != 0 || a.2 &&& b.1 != 0)
end ParityPalettes
