import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Scalar identities for the shifted binary product with multiplier 1 + 2X + cX². -/
namespace BinaryHan

/-- The moment sequence of xG. -/
structure Moments (c : ℝ) (f : ℕ → ℝ) : Prop where
  zero : f 0 = 0
  one : f 1 = 1
  even : ∀ n, f (2*n) = 2 * f n
  odd : ∀ n, f (2*n+1) = f (n+1) + c * f n

/-- Local identities used to double the three-term recurrence. -/
structure Laws (c : ℝ) (w b : ℕ → ℝ) : Prop where
  b1 : b 1 = (6-c)/4
  pos : ∀ n, 2 ≤ n → 0 < w n
  firstV : (2-w 2) * ((b 1)^2 + (c-1)) = -1
  firstU : w 2 * (1-b 2) = c + (-1-b 1) - (2-w 2)*(1+b 1)
  evenU : ∀ n, 2 ≤ n →
    w (2*n) * (1-b (2*n)) = c + (w n - 1 - b n) - (2-w (2*n)) * (1 + b (2*n-1))
  evenV : ∀ n, 2 ≤ n →
    (2-w (2*n))*w (2*n-1)*((b (2*n-1))^2 + (c-1)) = -(w n * (2-w n))
  oddU : ∀ n, 1 ≤ n →
    w (2*n+1)*(1-b (2*n+1)) = c + (1 + b n - w (n+1)) - (2-w (2*n+1))*(1 + b (2*n))
  oddV : ∀ n, 1 ≤ n →
    (2-w (2*n+1))*w (2*n)*((b (2*n))^2 + (c-1)) = (b n)^2 + (c-1)
end BinaryHan
