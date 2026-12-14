import Std

/-!
Exact finite certificate for the logarithmic obstruction in the gcd-two case.
All checks use kernel reduction. No code generator or numerical oracle is invoked.
-/
namespace Posed5837

/-- The scaled coefficient 8^n times [X^n](1-X)^(-1-j/4). -/
def scaled (j : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (scaled j n * (2 * (4 * (n+1) + j))) / (n+1)

/-- Give C_j(e) a common denominator 8^(J*e-1). -/
def term (J e j : Nat) : Nat :=
  scaled j (j*e-1) * 8^((J-j)*e)

/-- Neither of the two choices of the square root of -2 passes modulo 3^7. -/
def test3 (e : Nat) : Bool :=
  let a := 70 * term 9 e 1 + 210 * term 9 e 3 + 51030 * term 9 e 9
  let b := 1134 * term 9 e 5 + 7290 * term 9 e 7
  let c := 3780 * e * 8^(9*e-1)
  (508*a % 2187 != (508*b+c) % 2187) &&
  (508*b % 2187 != (508*a+c) % 2187)

/-- At q=27, h=3. Multiples of 3 are excluded by coprimality. -/
def test27 (e : Nat) : Bool :=
  e%3 == 0 || scaled 1 (e-1) % 81 != 0

/-- At p >= 7, the terms j=1 and j=3 suffice. -/
def testPrime (p e : Nat) : Bool :=
  let a := 3 * term 3 e 1
  let b := p^2 * term 3 e 3
  if p%8 == 7 then a % (p^3) != b % (p^3)
  else (a+b) % (p^3) != 0

def passed (e : Nat) : Bool :=
  test3 e && test27 e && testPrime 7 e && testPrime 11 e &&
  testPrime 19 e && testPrime 23 e

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

/-- The 63 values 2,4,...,126 account for all even e strictly below 128. -/
theorem allChecks : ((List.range 63).all fun i => passed (2*(i+1))) = true := by
  decide +kernel

theorem smallExponent (e : Nat) (he : 0 < e) (hu : e < 128)
    (heven : e % 2 = 0) : passed e = true := by
  have hi : e / 2 - 1 ∈ List.range 63 := List.mem_range.mpr (by omega)
  have ha := List.all_eq_true.mp allChecks (e/2-1) hi
  change passed (2 * (e/2 - 1 + 1)) = true at ha
  rw [show 2 * (e/2 - 1 + 1) = e by omega] at ha
  exact ha

#print axioms smallExponent
end Posed5837
