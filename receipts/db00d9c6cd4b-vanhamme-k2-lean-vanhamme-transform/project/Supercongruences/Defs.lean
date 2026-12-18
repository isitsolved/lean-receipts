import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic

/-!
# Definitions shared by both notes

All objects are defined by plain structural recursion over `ℕ` with values in `ℚ`, so that
`decide +kernel` can evaluate them exactly. `Bridge.lean` proves that each one agrees with the
standard Mathlib object or with the finite-sum formula of the papers.
-/

namespace Supercongruences

/-- `a ≡ b (mod p^M)` in `ℤ_(p)`: the difference `a - b` lies in `p^M ℤ_(p)`, that is,
its reduced denominator is prime to `p` and `p^M` divides its reduced numerator. -/
def PCong (p M : ℕ) (a b : ℚ) : Prop :=
  ¬ p ∣ (a - b).den ∧ ((p : ℤ) ^ M) ∣ (a - b).num

instance (p M : ℕ) (a b : ℚ) : Decidable (PCong p M a b) := by
  unfold PCong; infer_instance

/-- Rising factorial `(a)_k = a (a+1) ⋯ (a+k-1)`. -/
def poch (a : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => poch a k * (a + k)

/-- Van Hamme's (K.2) summand `A(k) = (42k+5) (1/2)_k^3 / (64^k k!^3)`. -/
def A (k : ℕ) : ℚ :=
  (42 * k + 5) * poch (1 / 2) k ^ 3 / (64 ^ k * (k.factorial : ℚ) ^ 3)

/-- Full sum `S(n) = ∑_{k=0}^{n-1} A(k)` (Li–Wang, Conjectures 5.1, 5.3). -/
def S : ℕ → ℚ
  | 0 => 0
  | n + 1 => S n + A n

/-- Euler numbers, `sech t = ∑ E_n t^n / n!`: `E_0 = 1` and, for `n ≥ 1`,
`∑_{k ≤ n, n - k even} C(n,k) E_k = 0` (the coefficient identity of `cosh t · sech t = 1`). -/
def eulerList : ℕ → List ℚ
  | 0 => [1]
  | n + 1 =>
    let l := eulerList n
    let s := ((List.range (n + 1)).map fun k =>
      if (n + 1 - k) % 2 = 0 then ((n + 1).choose k : ℚ) * l.getD k 0 else 0).sum
    l ++ [-s]

/-- The Euler number `E_n`. -/
def euler (n : ℕ) : ℚ := (eulerList n).getD n 0

/-- `ε = (-1)^((p-1)/2)`. -/
def sgn (n : ℕ) : ℚ := (-1) ^ ((n - 1) / 2)

end Supercongruences
