import Std
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace SepticSix

/-- Each of the six places is labelled by a *signed* local exponent. -/
def branch (w : Int) : Prop := -3 ≤ w ∧ w ≤ 3 ∧ w ≠ 0

/-- Local orders of U=(T-b₁)(T-b₃), and of R with y'=Ry².
    These are orders upstairs. -/
def u (w : Int) : Int := if w = -1 ∨ w = -3 then 7 else 0
def r (w : Int) : Int := if w ≤ -2 then 7 else if 2 ≤ w then -7 else 0
def conjugate (w : Int) : Int := 2*w + r w

/-- The signed exponent of the conjugate Kummer coordinate is the
    representative of twice the original exponent, and its U has
    zeros at just the two indicated positive positions. -/
theorem signed_conjugate (w : Int) (hw : branch w) :
    branch (conjugate w) ∧ (conjugate w - 2*w) % 7 = 0 ∧
    u (conjugate w) = (if w = 2 ∨ w = 3 then 7 else 0) := by
  unfold branch at hw ⊢
  have cases : w = -3 ∨ w = -2 ∨ w = -1 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def single (w : Int) := u w + min w 0
def triple (w : Int) := u w + 3 * min w 0
def mixed (w : Int) := single w + single (conjugate w)

theorem parity (w : Int) (hw : branch w) : single w % 2 = 0 := by
  unfold branch at hw
  have cases : w = -3 ∨ w = -2 ∨ w = -1 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- Necessary lower bounds for the six downstairs orders of h_j if the
    j-th term h_j y^j survives in the square root.  B bounds the sum
    of the six orders by accounting for poles above infinity. -/
def fits (v : Int → Int) (B j a b c d e f : Int) : Prop :=
  a+b+c+d+e+f ≤ B ∧
  v 1 ≤ 2*(7*a+j) ∧ v 2 ≤ 2*(7*b+2*j) ∧ v 3 ≤ 2*(7*c+3*j) ∧
  v (-1) ≤ 2*(7*d-j) ∧ v (-2) ≤ 2*(7*e-2*j) ∧ v (-3) ≤ 2*(7*f-3*j)

theorem triple_support (j a b c d e f : Int) (hj : 0 ≤ j) (hj' : j < 7)
    (h : fits triple 1 j a b c d e f) : j = 0 ∨ j = 5 := by
  simp [fits, triple, u] at h
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem mixed_impossible (j a b c d e f : Int) (hj : 0 ≤ j) (hj' : j < 7)
    (h : fits mixed 2 j a b c d e f) : False := by
  simp [fits, mixed, single, u, conjugate, r] at h
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem square_support (i j : Int)
    (hi : i = 0 ∨ i = 5) (hj : j = 0 ∨ j = 5) :
    (i+j) % 7 ≠ 1 ∧ (i+j) % 7 ≠ 2 := by omega

theorem triple_distinct (i j : Int) (hi : 0 ≤ i) (hi' : i < 7)
    (hj : 0 ≤ j) (hj' : j < 7) (h : i ≠ j) : 3*i % 7 ≠ 3*j % 7 := by omega

/-- On the two lines write a commuting operator as two powers of the
    deck operator. If its cube acts diagonally, so does the operator. -/
theorem descent (i j : Int) (hi : 0 ≤ i) (hi' : i < 7)
    (hj : 0 ≤ j) (hj' : j < 7) (h : 3*i % 7 = 3*j % 7) : i = j := by
  apply Classical.byContradiction
  intro hne
  exact triple_distinct i j hi hi' hj hj' hne h

#print axioms signed_conjugate
#print axioms parity
#print axioms triple_support
#print axioms mixed_impossible
#print axioms square_support
#print axioms triple_distinct
#print axioms descent
end SepticSix
