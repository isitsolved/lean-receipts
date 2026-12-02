import ParityProof.Masks37L
import ParityProof.Masks37R
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
def row37 (l : Nat) : Bool := complete37R.all fun r => l &&& r != 0
end ParityPalettes
