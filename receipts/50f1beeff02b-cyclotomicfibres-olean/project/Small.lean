import Std
namespace SmallPrime
set_option maxHeartbeats 1500000
theorem five (r d : Nat) (low : 6+5*r ≤ 2*d) (hi : d ≤ 4+2*r)
    (ev : d%2=0) :
    (r=0 ∧ d=4) ∨ (r=1 ∧ d=6) ∨ (r=2 ∧ d=8) := by omega

theorem squareExample {R : Type} [Lean.Grind.CommRing R] (x : R) :
    64*x^3*(x-1)+8*x+1=(8*x^2-4*x-1)^2 := by grind

theorem elimination {R : Type} [Lean.Grind.CommRing R] (x s : R)
    (h : x^3-10*x+16-s*(x^2-4*x+5)=0)
    (h' : 3*x^2-10-s*(2*x-4)=0) :
    (x-1)*(x^3-7*x^2+18*x-14)=0 := by
  have eq : (x-1)*(x^3-7*x^2+18*x-14) =
      (3*x^2-10-s*(2*x-4))*(x^2-4*x+5) -
      (x^3-10*x+16-s*(x^2-4*x+5))*(2*x-4) := by clear h h'; grind
  rw [eq,h,h']
  grind

theorem cubic : ∀ i ∈ ([-14,-7,-2,-1,1,2,7,14] : List Int),
    i^3-7*i^2+18*i-14 ≠ 0 := by decide +kernel

theorem geometric (i a b c d : Int) (lo : 0 ≤ i) (hi : i < 5)
    (ha : 0 ≤ 5*a+i) (hb : 0 ≤ 5*b+3*i)
    (hc : 2 ≤ 5*c-i) (hd : -4 ≤ 5*d-3*i) :
    0 < a+b+c+d := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases h with h|h|h|h|h <;> omega

-- Powers of 8 on a primitive 73rd root and its dual.
theorem distinctOrbits :
    (([1,8,64,72,65,9] : List Nat).Nodup ∧ 8^3%73=1 ∧
     2^9%73=1 ∧ ∀ j ∈ [1,2,3,4,5,6,7,8], 2^j%73 ≠ 1) := by decide +kernel

theorem multiplier : ∀ i ∈ [2,3,4,5,6],
    i=2 ∨ i^2%7=2 ∨ i^3%7=6 ∨ i=6 := by decide +kernel

theorem cluster : 1+3+4 = 2+6 ∧ 2*8-5+8/2 > 2*8-2 := by decide
#print axioms five
#print axioms squareExample
#print axioms elimination
#print axioms cubic
#print axioms geometric
#print axioms distinctOrbits
#print axioms multiplier
#print axioms cluster
end SmallPrime
