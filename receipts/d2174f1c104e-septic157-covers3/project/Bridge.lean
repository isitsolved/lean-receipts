import Sextic
import Match
namespace Joint
open LocalMatch
open Sextic
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem computed :
    X3.map (quartic 3) = T3 ∧ X5.map (quartic 5) = T5 := by
  rw [sums3, sums5]
  exact ⟨rfl,rfl⟩

theorem both :
    (orientations.map fun k =>
      (selectAt (hits (X3.map (quartic 3)) target3) k,
       selectAt (hits (X5.map (quartic 5)) target5) k)) =
    [([(13,3)],[(8,7)]), ([(18,3)],[(34,7)]), ([(12,3)],[(104,7)]),
     ([(5,3)],[(32,7)]), ([(23,3)],[(46,7)]), ([(7,3)],[(101,7)])] := by
  rw [computed.1,computed.2]
  exact simultaneous

def small (p i j k : Nat) : Nat :=
  norm p (i*(256+256^6) + j*(256^2+256^5) + k*(256^4+256^3))
def omega7 (p : Nat) := norm p (1+2*(256+256^2+256^4))
def decomp (p x u v : Nat) := norm p (u + v*omega7 p) == x
def ratio (p x y q : Nat) :=
  let a := frob p (frob p (frob p x))
  let b := frob p (frob p (frob p y))
  let l := norm p (sub p x a * sub p y b)
  let r := norm p (sub p x y * sub p a b)
  norm p (l*q + 2*r) == 0
def rotate (p x : Nat) := power p x 12 (if p=3 then 3^2 else 5^4)
-- 3^2=2 and 5^4=2 modulo seven.
theorem coordinates :
    let a := X3[13]!
    let b := X5[8]!
    decomp 3 a (small 3 0 2 1) (small 3 1 2 0) = true ∧
    decomp 5 b (small 5 0 4 3) (small 5 0 0 2) = true ∧
    ratio 3 a (rotate 3 a) (small 3 1 0 2) = true ∧
    ratio 5 b (rotate 5 b) (small 5 1 3 3) = true := by decide +kernel

abbrev Triple := Int × Int × Int
def det (x y z : Triple) : Int :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1)
  + x.2.1*(y.2.2*z.1-y.1*z.2.2)
  + x.2.2*(y.1*z.2.1-y.2.1*z.1)
def fieldNorm (x : Triple) :=
  let a := x.1
  let b := x.2.1
  let c := x.2.2
  a^3+b^3+c^3+3*(a*a*b+b*b*c+c*c*a)-4*(a*b*b+b*c*c+c*a*a)-a*b*c
def signOK (p : Int) (z u v : Triple) :=
  (14*fieldNorm v*2 + det z u (-1,-1,-1)) % p == 0 && fieldNorm v % p != 0
def squareOK (p u v z : Nat) := norm p (u*u+7*(norm p (v*v))) == z
theorem sign :
    signOK 3 (1,0,1) (0,2,1) (1,2,0) = true ∧
    signOK 5 (0,3,0) (0,4,3) (0,0,2) = true ∧
    squareOK 3 (small 3 0 2 1) (small 3 1 2 0) (small 3 1 0 1) = true ∧
    squareOK 5 (small 5 0 4 3) (small 5 0 0 2) (small 5 0 3 0) = true := by decide +kernel

theorem congruences (a b c w : Int) :
    ((2*a-w)%3=0 ∧ (2*b)%3=0 ∧ (2*c-2*w)%3=0 ∧
     (2*a-w)%5=0 ∧ (2*b-3*w)%5=0 ∧ (2*c-3*w)%5=0) ↔
    ((a-8*w)%15=0 ∧ (b-9*w)%15=0 ∧ (c-4*w)%15=0) := by
  omega

theorem extraPrime :
    (3^6 : Nat)%49 = (5^6 : Nat)%49 ∧ (3 : Nat) ≠ 7 ∧
    LocalMatch.pow 2 3 = 3 ∧ LocalMatch.pow 2 5 = 7 := by decide +kernel

#print axioms computed
#print axioms both
#print axioms coordinates
#print axioms sign
#print axioms congruences
#print axioms extraPrime
end Joint
