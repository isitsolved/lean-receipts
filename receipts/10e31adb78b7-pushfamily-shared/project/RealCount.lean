import Std
namespace RealCount
set_option autoImplicit false
set_option maxHeartbeats 1500000

-- Trace labels of split elements, with zero representing trace zero.
def label (x : Nat) := min (x%7) ((7-x%7)%7)
def row (x y z : Nat) : Nat :=
  if z = label (x + y) ∨ z = label (x + 7 - y) then 15 else 7

-- Product of classes 1 and 2, per individual element.
def pair (z : Nat) : Nat := (72 * row 1 2 z) / (if z = 0 then 63 else 72)
def nonsplit : Nat := 72*7/56

-- The zero-trace contribution loses one identity when x=3.
def triple (x : Nat) : Nat :=
  (row x 3 0 - (if x = 3 then 1 else 0)) * pair 0 +
  row x 3 1 * pair 1 + row x 3 2 * pair 2 + row x 3 3 * pair 3 +
  4 * 7 * nonsplit

theorem pairTable :
    pair 0 = 8 ∧ pair 1 = 15 ∧ pair 2 = 7 ∧ pair 3 = 15 ∧ nonsplit = 9 := by
  decide +kernel

theorem tripleTable (x : Nat) (hx : 1 ≤ x) (hi : x ≤ 3) : triple x = 743 := by
  have v : x=1 ∨ x=2 ∨ x=3 := by omega
  rcases v with rfl|rfl|rfl <;> decide +kernel

def signedProducts : List Nat :=
  [1,6].flatMap (fun x => [2,5].flatMap (fun y =>
    [3,4].map (fun z => (x+y+z)%7)))

theorem affine :
    (signedProducts.filter (fun t => t != 0)).length = 6 := by decide +kernel

def inner : Nat :=
  (16*(triple 1 + triple 2 + triple 3) -
    (signedProducts.filter (fun t => t != 0)).length * 8^3) / 8

theorem realPoints :
    16*(triple 1 + triple 2 + triple 3) = 35664 ∧
    35664 = 6*8^3 + 8*4074 ∧ inner = 4074 := by decide +kernel

-- K is the parabolic hyperplane, B the coboundary space.
-- For N = 1 + conjugation, the last equality is dim N(K) =
-- dim (N(K) ∩ B) + rank on K/B.
theorem quotientRank (fixedK rankK intersection rankW : Nat)
    (fixedBound : fixedK ≤ 3) (rankNull : fixedK + rankK = 5)
    (nilpotent : rankK ≤ fixedK) (fixedB : intersection ≤ 1)
    (induced : rankK = intersection + rankW) (squareZero : 2*rankW ≤ 3) :
    rankW = 1 := by omega

theorem lineCounts :
    (8^3-1)/7 = 73 ∧ (8^2-1)/7 = 9 ∧ 73 = 9+2*32 ∧ inner*9 = 36666 := by
  decide +kernel

#print axioms pairTable
#print axioms tripleTable
#print axioms affine
#print axioms realPoints
#print axioms quotientRank
#print axioms lineCounts
end RealCount
