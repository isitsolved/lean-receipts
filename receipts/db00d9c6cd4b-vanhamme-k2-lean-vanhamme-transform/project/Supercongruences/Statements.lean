import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.BigOperators.Intervals
import Supercongruences.Defs

/-!
# The statements, in the notation of the papers

`Ksum n = ∑_{k=0}^{n-1} (42k+5) (1/2)_k^3 / (64^k k!^3)`, with Mathlib's rising factorial
`ascPochhammer` and `Finset.range`. Congruences are `PCong p M a b`: `a - b ∈ p^M ℤ_(p)`.

* `VanHamme51 p r`: Conjecture 5.1 of Li–Wang (arXiv 2612.20892) at the prime `p` and level `r`.
* `VanHamme53 p r`: Conjecture 5.3 of the same paper.

`E_{p-3}` is `Supercongruences.euler (p-3)` (Mathlib has no Euler numbers; see `Defs.lean`).
-/

namespace Supercongruences

open Finset

/-- `(42k+5) (1/2)_k^3 / (64^k k!^3)`, with Mathlib's `ascPochhammer`. -/
noncomputable def term (k : ℕ) : ℚ :=
  (42 * k + 5) * ((ascPochhammer ℚ k).eval (1 / 2 : ℚ)) ^ 3 / (64 ^ k * (k.factorial : ℚ) ^ 3)

/-- `∑_{k=0}^{n-1} term k`. -/
noncomputable def Ksum (n : ℕ) : ℚ := ∑ k ∈ range n, term k

/-- Li–Wang Conjecture 5.1: `∑_{k=0}^{p^r-1} ≡ (-1)^{(p^r-1)/2} 5 p^r
 - (-1)^{(p^{r-1}-1)/2} p^{r+2} E_{p-3} (mod p^{r+3})`. -/
def VanHamme51 (p r : ℕ) : Prop :=
  PCong p (r + 3) (Ksum (p ^ r))
    ((-1) ^ ((p ^ r - 1) / 2) * 5 * (p : ℚ) ^ r
      - (-1) ^ ((p ^ (r - 1) - 1) / 2) * (p : ℚ) ^ (r + 2) * euler (p - 3))

/-- Li–Wang Conjecture 5.3: `∑_{k=0}^{p^r-1} ≡ (-1)^{(p-1)/2} p ∑_{k=0}^{p^{r-1}-1}
 - p^{3r} E_{p-3} (mod p^{3r+1})`. -/
def VanHamme53 (p r : ℕ) : Prop :=
  PCong p (3 * r + 1) (Ksum (p ^ r))
    ((-1) ^ ((p - 1) / 2) * p * Ksum (p ^ (r - 1)) - (p : ℚ) ^ (3 * r) * euler (p - 3))

end Supercongruences
