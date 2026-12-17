import Bounds
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 8192
namespace Refined73
open Height73

theorem smith (w x y z : Nat) (dim : w+x+y+z=72) (det : x+2*y+3*z=108) :
    (w=21 → z=21 → x=15 ∧ y=15) ∧
    (w=20 → z=21 → x=17 ∧ y=14) ∧
    (w=27 → z=27 → x=9 ∧ y=9) := by omega

def v (u : Row) : Nat :=
  if u.r = 2 ∧ u.m > 0 then (if u.h=0 then 21 else 20) else 27
def envelope (R : Row → Nat) (b : Nat) (u : Row) :=
  let s := u.a + 2*(count u.points-1+R u)
  decide (9541^72*73*2^s*157^32 < (1000*b)^72)

theorem balanced :
    rows.all (envelope v 1315) = true ∧
    check 1315 97 [(32,2),(8,1),(1,1)] = true ∧
    check 2630 119 [(64,1),(4,2),(1,1)] = true := by decide +kernel

theorem unscaled :
    rows.all (envelope (fun _ => 0) 895) = true ∧
    check 895 85 [(32,2),(8,1),(1,1)] = true ∧
    check 7160 152 [(64,1),(4,2),(1,1)] = true := by decide +kernel

def slots (j : Nat) := if j = 64 then 3 else
  if j = 65 ∨ j = 66 ∨ j = 68 ∨ j = 70 then 2 else 1

def lower (j : Nat) :=
  let d := need [(32,2),(8,1),(1,1)] j
  if j = 62 ∨ j = 63 then 3 else if j = 67 ∨ j = 69 then 4 else d

def listBound (j : Nat) :=
  let m := slots j * 2^(lower j) * 3^84
  decide (4 * 895^j * 73^(73-j) < m^2 * j^j * (73-j)^(73-j))

theorem decoding :
    ((List.range 72).map (fun i => i+2)).all listBound = true ∧
    (((List.range 72).map (fun i => slots (i+2))).prod = 48) ∧
    (968:Nat)^73 < 73^73*(8*3^84)^2 := by decide +kernel
#print axioms smith
#print axioms balanced
#print axioms unscaled
#print axioms decoding
end Refined73
