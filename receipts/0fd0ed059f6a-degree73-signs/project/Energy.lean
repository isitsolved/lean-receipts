import ProjectedBudget
set_option autoImplicit false
set_option maxHeartbeats 96000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 200000

namespace Joint73
open Search73
/- Inputs are upper bounds for the three square means in units 1/(256*10^12).
   At each step we pack a histogram into digits in radix 2^128.
   The entire unrestricted product within each band is below the radix. -/
def base : Nat := 2^128
def truncateAt : Nat := 2^(128*1025)

def histogram (n p q : Nat) : Nat :=
  ((List.range n).map fun i =>
    let w := p*i*i/q
    if w ≤ 1024 then (1:Nat) <<< (128*w) else 0).sum

def factor (k u j m n : Nat) : Nat :=
  let p := 1024*m^2*k^j*(73-k)^(73-j)*1000^j*256000000000000
  let q := 4*73^(73-j)*745383^j*u
  histogram n p q

def walk (k u lo hi j m : Nat) : List Step → Nat × Nat
  | [] => (1,1)
  | (ps,l)::xs =>
    let m' := m * (ps.map Prod.fst).prod
    if hi < j then (1,1)
    else
      let r := walk k u lo hi (j+1) m' xs
      if j < lo then r
      else (l*r.1, (factor k u j m' l * r.2) % truncateAt)

def band (k u lo hi : Nat) : Nat × Nat :=
  let r := walk k u lo hi 2 40192 steps226
  (r.1, r.2 % (base-1))

def first := band 14 72361830070077 2 27
def second := band 39 63645707587001 28 47
def third := band 55 68854904640298 48 73
def raw := first.1*second.1*third.1
def joint := first.2*second.2*third.2
theorem capacity : first.1 < base-1 ∧ second.1 < base-1 ∧ third.1 < base-1 := by decide +kernel
theorem unrestricted : raw = (steps226.map Prod.snd).prod := by decide +kernel
theorem bandCount : joint = 11665197101825745636475773506229042573841476770224272033085622593831501034668800 := by decide +kernel
theorem saving : 52*joint < raw := by decide +kernel
theorem finalBound :
    52*(cost156 + 16*refined190 + 32*refined222) + 96*refined226 < 52*3^3374 := by decide +kernel
#print axioms capacity
#print axioms unrestricted
#print axioms bandCount
#print axioms saving
#print axioms finalBound
end Joint73
