import Std
namespace Divisors
set_option maxHeartbeats 1800000
abbrev F := Fin 11
abbrev P := List F
def trim (a : P) := (a.reverse.dropWhile (· == 0)).reverse
def diff : P → P → P
| [],v => v.map (fun x => -x)
| u,[] => u
| x::xs,y::ys => (x-y)::diff xs ys
def check : Nat → P → P → Bool
| 0,_,_ => false
| n+1,a,b =>
  if b.isEmpty then a.length == 1
  else if a.length < b.length then check n b a
  else
    let x := a.getLast!
    let y := b.getLast!
    let v := List.replicate (a.length-b.length) 0 ++ b.map (· * x)
    check n (trim (diff (a.map (· * y)) v)) b

def s : P := [529739,2196376,1552614,-11533816,-34735757,-28994084,17562286,
              47388292,38754982,22801856,12355252,4160492,529739]
def deriv (p : P) := trim ((p.zipIdx.map (fun (x,i) => x*Fin.ofNat 11 i)).drop 1)
def r : P := [1,4,9,8,4,2,1]
def adj : P := [3,5,9,4,6,4,3,5,6,10,2,1]
theorem residues : s.getLast! ≠ 0 ∧ check 60 s (deriv s) ∧ check 60 s r ∧ check 60 s adj := by
  decide +kernel

theorem order (v : Int) (lo : -4 ≤ v) (hi : v < 0) (ev : v%2=0)
    (n : ¬(-2 ≤ v)) : v = -4 := by omega
theorem dims : 2*6=12 ∧ 4*6-12+1=13 ∧ 1+6*2=13 ∧ 7*6-3*6=24 := by decide
theorem parity (x y : Nat) (h : x%2=0) (k : (x+y)%2=0) : y%2=0 := by omega
theorem denom (i : Fin 7) (h : i ≠ 0) :
    let js := ([1,2,3,4,5,6] : List Nat)
    (js.filter (fun j => i.val*j%7 ≥ 3)).length = 4 ∧
    (js.filter (fun j => i.val*j%7 ≥ 5)).length = 2 := by
  revert h i
  decide +kernel
#print axioms residues
#print axioms order
#print axioms dims
#print axioms parity
#print axioms denom
end Divisors
