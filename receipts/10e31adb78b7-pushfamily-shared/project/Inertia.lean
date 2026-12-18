import Std

namespace PushInertia

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

-- Exponents normalized by the label of the split member of the pair.
def chosen (mask : Nat) : List Nat :=
  [2,3,4,5,6].filter (fun j => mask / 2^(j-2) % 2 == 1)

def classify (mask : Nat) : Option Nat :=
  let u := chosen mask
  let a := u.sum % 7
  let b := (20 - u.sum) % 7
  if a == 0 || b == 0 || a == b then none
  else if u.length == 1 then some 0
  else if u.length == 2 then some ((a+7-b)%7)
  else none

def fixedTypes := (List.range 32).filterMap classify
def histogram := (List.range 7).map (fun n => fixedTypes.count n)

theorem commuting : fixedTypes.length = 9 ∧ histogram = [3,0,1,2,1,2,0] := by
  decide +kernel

-- One coefficient per element in the identity, unipotent, three split
-- and all four individually constant nonsplit conjugacy classes.
structure Mass where
  id : Nat
  u : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  ns : Nat
  deriving DecidableEq, Repr

def delta : Mass := ⟨1,0,0,0,0,0⟩

def row (v : Mass) (j : Nat) :=
  match min (j%7) (7-j%7) with
  | 0 => v.u
  | 1 => v.s1
  | 2 => v.s2
  | _ => v.s3

def step (v : Mass) (t : Nat) : Mass :=
  let S := v.u+v.s1+v.s2+v.s3+4*v.ns
  let entry := fun j =>
    7*S + 8*row v (t+j) +
      (if j == t then v.id + 7*v.u else 8*row v (7+t-j))
  ⟨72*row v t, 8*(S+row v t), entry 1, entry 2, entry 3, 9*S⟩

def rest := [1,2,2,3,3].foldl step delta

theorem convolution :
    rest = ⟨3836088,3837952,3841815,3841815,3837719,3838185⟩ := by
  decide +kernel

def validSigns :=
  (List.range 64).filter fun m =>
    let plus := [1,2,3,4,5,6].filter (fun j => m / 2^(j-1) % 2 == 1)
    (2*plus.sum)%7 == 0

def reducible := 9 * validSigns.length * 7 * 8^5
def size := 34512896
def idx := 27846236

theorem returns :
    validSigns.length = 10 ∧ reducible = 20643840 ∧
    72*7*rest.u = 504*2*1918976 ∧
    72*7*rest.ns = 504*3*1279395 ∧
    72*7*(2*rest.s1+rest.s2+rest.s3) =
       504*(7*2188885+fixedTypes.length) + reducible ∧
    72*21*rest.ns = 504*9*1279395 ∧
    size = 9+2*1918976+3*1279395+7*2188885+9*1279395 ∧
    size = idx+9+1918976+1279395+2188885+1279395 := by
  decide +kernel

theorem genera :
    73 = 10 + 7*9 ∧ 73 = 10 + 9 + 54 ∧
    2*49025813 + 2*size = 2+6*idx ∧
    2*3578885249 = 2+73*(2*49025813-2)+6*6*54 ∧
    2*3578885249 + 2*73*size = 2+6*(73*idx+6*54) := by
  decide +kernel

#print axioms commuting
#print axioms convolution
#print axioms returns
#print axioms genera

end PushInertia
