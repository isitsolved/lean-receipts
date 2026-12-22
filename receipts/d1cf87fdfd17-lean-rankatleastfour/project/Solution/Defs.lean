import Mathlib

/-!
# Definitions for the main claim (Lee–Inam Question 6.1)

Source: S. Lee, I. Inam, arXiv:2612.27414, Theorem 1.1, Section 5 ("The Weierstrass model")
and Question 6.1.
-/

namespace Solution.Defs

/-- The function field `ℚ(m)` of the base `ℙ¹` (genus 0). -/
abbrev Qm := RatFunc ℚ

/-- Equality in `ℚ(m)` is decided classically (needed by Mathlib's group law). -/
noncomputable instance : DecidableEq Qm := Classical.decEq _

/-- The coordinate `m ∈ ℚ(m)`. -/
noncomputable abbrev m : Qm := RatFunc.X

/-- The triple `{a, b, c} = {9k + 3, 25k + 5, 64k + 16}` of Lee–Inam. -/
def a {F : Type*} [Field F] (k : F) : F := 9 * k + 3
def b {F : Type*} [Field F] (k : F) : F := 25 * k + 5
def c {F : Type*} [Field F] (k : F) : F := 64 * k + 16

/-- The source's curve `E_{4,k} : y² = (ax + 1)(bx + 1)(cx + 1)`, as an equation. -/
def OnE4k {F : Type*} [Field F] (k x y : F) : Prop :=
  y ^ 2 = (a k * x + 1) * (b k * x + 1) * (c k * x + 1)

/-- The source's Weierstrass model of `E_{4,k}` (Section 5: `X = abc x`, `Y = abc y`):
`Y² = (X - e₁)(X - e₂)(X - e₃)`, `e₁ = -bc`, `e₂ = -ac`, `e₃ = -ab`. Its affine points with
`abc ≠ 0` are the images of the affine points of `E_{4,k}`, and its point at infinity is the
point at infinity of `E_{4,k}`; the group law of `E_{4,k}` is Mathlib's group law here. -/
def E4k {F : Type*} [Field F] (k : F) : WeierstrassCurve F where
  a₁ := 0
  a₂ := b k * c k + a k * c k + a k * b k
  a₃ := 0
  a₄ := (b k * c k) * (a k * c k) + (b k * c k) * (a k * b k) + (a k * c k) * (a k * b k)
  a₆ := (b k * c k) * (a k * c k) * (a k * b k)

/-- The subfamily: `k(m) = -(m² + 21)/(m² + 119) ∈ ℚ(m)`. -/
noncomputable def kSub : Qm := -(m ^ 2 + 21) / (m ^ 2 + 119)

/-- `E_{4,k(m)}(ℚ(m))`, the group of `ℚ(m)`-points (with `O`). -/
abbrev Points := (E4k kSub).toAffine.Point

end Solution.Defs
