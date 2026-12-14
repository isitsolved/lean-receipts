import Packing
set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 18000
open GF
namespace Trip.Result.A485
def p : P := [1, 2, 1, 1, 0, -1]
def q : P := [1, 0, -2, 0, -1, 0, 1]
def a : P := [8, 14, 15, 3, 4, 11]
def b : P := [10, 4, 3, 4, 11]
def c : P := [1, 2, 2, 3, 2, 1]
def initQ : P := [1, 0, -2, 0, -1, 0]
theorem bezout : Bez p q a b c := packedBez p q a b c (by decide +kernel) (by decide +kernel)
theorem minimalIf (f : S) (h : act q f = cf p) : Minimal f 6 := by
  have g := byCert p q a b c initQ (1) (by decide) (by decide +kernel) bezout f h
  exact g
theorem sizes : p.length = 6 ∧ q.length = 7 ∧
    cf p 5 = -1 ∧ cf q 6 = 1 ∧ cf q 0 = 1 := by decide +kernel
#print axioms minimalIf
end Trip.Result.A485
namespace Trip.Result.Nar
def p : P := [1, 1, 1]
def q : P := [1, -1, 0, -1]
def a : P := [0, 0, 1]
def b : P := [1, 1]
def c : P := []
def initQ : P := [1, -1, 0]
theorem bezout : Bez p q a b c := packedBez p q a b c (by decide +kernel) (by decide +kernel)
theorem minimalIf (f : S) (h : act q f = cf p) : Minimal f 3 := by
  have g := byCert p q a b c initQ (-1) (by decide) (by decide +kernel) bezout f h
  exact g
theorem sizes : p.length = 3 ∧ q.length = 4 ∧
    cf p 2 = 1 ∧ cf q 3 = -1 ∧ cf q 0 = 1 := by decide +kernel
#print axioms minimalIf
end Trip.Result.Nar
namespace Trip.Result.A487
def p : P := [1, 2, 3, 2, 2, 2, 1, 1, 1, 1]
def q : P := [1, 0, 0, -2, 0, 0, -2, 0, 0, -1]
def a : P := [5, 11, 5, 13, 4, 0, 6, 10, 2]
def b : P := [13, 13, 9, 11, 0, 14, 1, 12, 2]
def c : P := [1, 2, 3, 3, 3, 5, 2, 4, 3, 3, 2, 1, 2, 0, 0, 1]
def initQ : P := [1, 0, 0, -2, 0, 0, -2, 0, 0]
theorem bezout : Bez p q a b c := packedBez p q a b c (by decide +kernel) (by decide +kernel)
theorem minimalIf (f : S) (h : act q f = cf p) : Minimal f 9 := by
  have g := byCert p q a b c initQ (-1) (by decide) (by decide +kernel) bezout f h
  exact g
theorem sizes : p.length = 10 ∧ q.length = 10 ∧
    cf p 9 = 1 ∧ cf q 9 = -1 ∧ cf q 0 = 1 := by decide +kernel
#print axioms minimalIf
end Trip.Result.A487
namespace Trip.Result.A488
def p : P := [1, 2, 3, 4, 1, 0, -1, -1, 1, -2, -3, -4, -5, -8, -11, -15, -4, 0, 4, 6, -4, 8, 12, 37, 5, 2, -1, 1, 1, 0, -1, -11, 1, -2, -3, -17, -1, 0, 1, -11, 0, 0, 0, 7, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, -1]
def q : P := [1, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, -15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, -1]
def a : P := [3, 7, 3, 13, 7, 9, 9, 6, 11, 13, 14, 4, 16, 3, 13, 10, 6, 3, 15, 10, 7, 12, 12, 1, 10, 4, 5, 3, 7, 7, 9, 6, 11, 7, 14, 4, 11, 3, 8, 11]
def b : P := [15, 4, 8, 16, 4, 3, 0, 16, 15, 14, 2, 2, 3, 2, 12, 10, 6, 8, 8, 2, 10, 6, 7, 3, 15, 14, 3, 3, 0, 7, 3, 14, 4, 1, 9, 1, 5, 13, 14, 1, 6, 1, 6, 11, 14, 12, 2, 12, 7, 12, 2, 6, 14, 9, 6]
def c : P := [1, 1, 2, 4, 1, 4, 4, 2, 5, 5, 4, 1, -1, -4, -6, -11, -4, -14, -18, -9, -17, -18, -13, 1, -2, 4, 12, -4, 10, 6, 20, 20, 12, 17, 1, 14, 3, 25, -2, -6, 0, 14, -6, -8, -13, -15, -23, -12, -32, -48, -9, -9, 11, 1, 12, 14, 18, 28, 15, 26, 18, 20, 13, -2, -10, -5, -12, -21, -12, -25, -9, -25, -10, -21, -10, -6, -9, -6, -9, 9, 6, 9, 6, 5, 2, 5, 2, 2, 3, 2, 3, -1, -1, -1, -1]
def initQ : P := [1, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, -15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0]
theorem bezout : Bez p q a b c := packedBez p q a b c (by decide +kernel) (by decide +kernel)
theorem minimalIf (f : S) (h : act q f = cf p) : Minimal f 40 := by
  have g := byCert p q a b c initQ (-1) (by decide) (by decide +kernel) bezout f h
  exact g
theorem sizes : p.length = 56 ∧ q.length = 41 ∧
    cf p 55 = -1 ∧ cf q 40 = -1 ∧ cf q 0 = 1 := by decide +kernel
#print axioms minimalIf
end Trip.Result.A488
namespace Trip.Result.Pad
def p : P := [1, 2, 1]
def q : P := [1, 0, -1, -1]
def a : P := [16, 1, 1]
def b : P := [2, 1]
def c : P := [1, 2, 1]
def initQ : P := [1, 0, -1]
theorem bezout : Bez p q a b c := packedBez p q a b c (by decide +kernel) (by decide +kernel)
theorem minimalIf (f : S) (h : act q f = cf p) : Minimal f 3 := by
  have g := byCert p q a b c initQ (-1) (by decide) (by decide +kernel) bezout f h
  exact g
theorem sizes : p.length = 3 ∧ q.length = 4 ∧
    cf p 2 = 1 ∧ cf q 3 = -1 ∧ cf q 0 = 1 := by decide +kernel
#print axioms minimalIf
end Trip.Result.Pad
namespace Trip.Result.Fib
def p : P := [1, 1]
def q : P := [1, -1, -1]
def a : P := [0, 1]
def b : P := [1]
def c : P := []
def initQ : P := [1, -1]
theorem bezout : Bez p q a b c := packedBez p q a b c (by decide +kernel) (by decide +kernel)
theorem minimalIf (f : S) (h : act q f = cf p) : Minimal f 2 := by
  have g := byCert p q a b c initQ (-1) (by decide) (by decide +kernel) bezout f h
  exact g
theorem sizes : p.length = 2 ∧ q.length = 3 ∧
    cf p 1 = 1 ∧ cf q 2 = -1 ∧ cf q 0 = 1 := by decide +kernel
#print axioms minimalIf
end Trip.Result.Fib
namespace Trip.Result.A489
def p : P := [1, 2, 3, 2, 1, 1, 1, 1, 1, 0, 1, 0, 0, -1]
def q : P := [1, 0, 0, -2, 0, 0, -1, 0, 0, -1]
def a : P := [7, 10, 14, 15, 16, 2, 8, 8]
def b : P := [11, 10, 13, 3, 7, 4, 15, 1, 0, 15, 9, 9]
def c : P := [1, 2, 4, 4, 6, 6, 7, 5, 5, 4, 4, 3, 0, 0, 0, -2, -1, -1, -1, -1, -1]
def initQ : P := [1, 0, 0, -2, 0, 0, -1, 0, 0]
theorem bezout : Bez p q a b c := packedBez p q a b c (by decide +kernel) (by decide +kernel)
theorem minimalIf (f : S) (h : act q f = cf p) : Minimal f 9 := by
  have g := byCert p q a b c initQ (-1) (by decide) (by decide +kernel) bezout f h
  exact g
theorem sizes : p.length = 14 ∧ q.length = 10 ∧
    cf p 13 = -1 ∧ cf q 9 = -1 ∧ cf q 0 = 1 := by decide +kernel
#print axioms minimalIf
end Trip.Result.A489
