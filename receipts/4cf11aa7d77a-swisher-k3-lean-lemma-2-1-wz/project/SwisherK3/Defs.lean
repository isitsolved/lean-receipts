import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Bernoulli

/-!
# Definitions, in the notation of the note "A proof of Swisher's (K.3) supercongruence"

* `A k = (42k+5) (1/2)_k^3 / (64^k k!^3)`, with Mathlib's rising factorial `ascPochhammer`.
* `F n = ∑_{k=0}^{(n-1)/2} A k` (used for odd `n`).
* `eps p = (-1)^((p-1)/2)`.
* `PCong p M a b`: `a ≡ b (mod p^M)` in `ℤ_(p)`, i.e. `a - b ∈ p^M ℤ_(p)`.
* Bernoulli numbers are Mathlib's `bernoulli` (`t/(e^t-1) = ∑ B_j t^j/j!`, so `B_1 = -1/2`).
-/

namespace SwisherK3

open Finset

/-- `a ≡ b (mod p^M)` in `ℤ_(p)`: the reduced denominator of `a - b` is prime to `p` and
`p^M` divides its reduced numerator. -/
def PCong (p M : ℕ) (a b : ℚ) : Prop :=
  ¬ p ∣ (a - b).den ∧ ((p : ℤ) ^ M) ∣ (a - b).num

instance (p M : ℕ) (a b : ℚ) : Decidable (PCong p M a b) := by
  unfold PCong; infer_instance

/-- `A(k) = (42k+5) (1/2)_k^3 / (64^k k!^3)`. -/
noncomputable def A (k : ℕ) : ℚ :=
  (42 * k + 5) * ((ascPochhammer ℚ k).eval (1 / 2 : ℚ)) ^ 3 / (64 ^ k * (k.factorial : ℚ) ^ 3)

/-- `F(n) = ∑_{k=0}^{(n-1)/2} A(k)`. -/
noncomputable def F (n : ℕ) : ℚ := ∑ k ∈ range ((n - 1) / 2 + 1), A k

/-- `ε = (-1)^((p-1)/2)`. -/
def eps (p : ℕ) : ℚ := (-1) ^ ((p - 1) / 2)

end SwisherK3
