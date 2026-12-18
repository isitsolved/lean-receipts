import SwisherK3.Defs

/-!
# The numbered statements of the note, as propositions in `p` and `r`
-/

namespace SwisherK3

/-- Conjecture 1 (Swisher (K.3); Li–Wang, Conjecture 5.2), stated there for primes `p > 5`:
`F(p^r) ≡ ε p F(p^{r-1}) (mod p^{4r})`. -/
def Conjecture1 (p r : ℕ) : Prop :=
  PCong p (4 * r) (F (p ^ r)) (eps p * p * F (p ^ (r - 1)))

/-- Theorem 1, for one prime `p ≥ 5` and one `r ≥ 1`:
`F(p^r) - ε p F(p^{r-1}) ≡ ε^r (p^{4r}/4) B_{p-3} (mod p^{4r+1})`. -/
def Theorem1 (p r : ℕ) : Prop :=
  PCong p (4 * r + 1) (F (p ^ r) - eps p * p * F (p ^ (r - 1)))
    (eps p ^ r * ((p : ℚ) ^ (4 * r) / 4) * bernoulli (p - 3))

/-- Corollary 2, second sentence, case `p ∤ B_{p-3}`: `v_p(F(p^r) - ε p F(p^{r-1})) = 4r`,
i.e. the difference is `≡ 0 (mod p^{4r})` and `≢ 0 (mod p^{4r+1})`. -/
def Corollary2Exact (p r : ℕ) : Prop :=
  PCong p (4 * r) (F (p ^ r) - eps p * p * F (p ^ (r - 1))) 0 ∧
    ¬ PCong p (4 * r + 1) (F (p ^ r) - eps p * p * F (p ^ (r - 1))) 0

end SwisherK3
