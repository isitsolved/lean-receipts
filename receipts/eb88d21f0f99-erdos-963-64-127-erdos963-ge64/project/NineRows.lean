import HighProfiles
import TripleLift
open Finset
namespace H17Proof

def nineClass : Fin 9 → Class := ![0,1,2,3,19,20,21,22,23]
def nineCount (b : Fin 8 → Bool) (i : Fin 8) : ℕ := if b i then 2 else 1
def nineAnchor (b : Fin 8 → Bool) : ℕ := 17 - ∑ i, nineCount b i
def nineRow (b : Fin 8 → Bool) : Profile :=
  (1,nineAnchor b) :: List.ofFn (fun i => (representative (nineClass i.succ),nineCount b i))

set_option maxHeartbeats 0 in
theorem nineRows : ∀ b : Fin 8 → Bool, 3 ≤ nineAnchor b →
    nineRow b ∈ highTable.drop 636 := by
  decide +kernel

def nineOtherWitness : Fin 8 → (Fin 9 × Fin 9 × Fin 9) :=
  ![(2,3,4),(0,1,4),(0,1,4),(0,1,2),(0,3,6),(1,3,5),(0,2,8),(0,1,2)]

theorem nineOtherOK : ∀ i : Fin 8, let (j,k,l) := nineOtherWitness i
    pass3111 (classNumber (nineClass i.succ)) (classNumber (nineClass j))
      (classNumber (nineClass k)) (classNumber (nineClass l)) = true := by
  decide +kernel
#print axioms nineRows
end H17Proof
