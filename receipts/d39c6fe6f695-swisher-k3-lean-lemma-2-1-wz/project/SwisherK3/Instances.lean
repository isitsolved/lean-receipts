import SwisherK3.Statements
import SwisherK3.Compute

/-!
# Theorem 1, Conjecture 1 and Corollary 2 at explicit primes and levels

Each theorem below is the statement at one `(p, r)`, proved by exact rational arithmetic in the
kernel (`decide +kernel`, checked by the kernel; no compiled evaluation). The cases are those of the note's Section 6:
`p = 5` with `r ≤ 4`, `p = 7, 11, 13` with `r ≤ 3`, and every prime `17 ≤ p ≤ 43` with `r ≤ 2`.
These are instances, not the theorem for all `p` and `r`.
-/

namespace SwisherK3

set_option maxRecDepth 100000

theorem theorem1_5_1 : Theorem1 5 1 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_5_2 : Theorem1 5 2 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_5_3 : Theorem1 5 3 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_5_4 : Theorem1 5 4 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_7_1 : Theorem1 7 1 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_7_2 : Theorem1 7 2 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_7_3 : Theorem1 7 3 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_11_1 : Theorem1 11 1 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_11_2 : Theorem1 11 2 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_11_3 : Theorem1 11 3 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_13_1 : Theorem1 13 1 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_13_2 : Theorem1 13 2 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_13_3 : Theorem1 13 3 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_17_1 : Theorem1 17 1 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_17_2 : Theorem1 17 2 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_19_1 : Theorem1 19 1 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_19_2 : Theorem1 19 2 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_23_1 : Theorem1 23 1 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_23_2 : Theorem1 23 2 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_29_1 : Theorem1 29 1 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_29_2 : Theorem1 29 2 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_31_1 : Theorem1 31 1 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_31_2 : Theorem1 31 2 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_37_1 : Theorem1 37 1 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_37_2 : Theorem1 37 2 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_41_1 : Theorem1 41 1 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_41_2 : Theorem1 41 2 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_43_1 : Theorem1 43 1 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem theorem1_43_2 : Theorem1 43 2 := by
  simp only [Theorem1, eps, F_eq_Sc, ← bern_eq_bernoulli]; decide +kernel

theorem conjecture1_7_1 : Conjecture1 7 1 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_7_2 : Conjecture1 7 2 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_7_3 : Conjecture1 7 3 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_11_1 : Conjecture1 11 1 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_11_2 : Conjecture1 11 2 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_11_3 : Conjecture1 11 3 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_13_1 : Conjecture1 13 1 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_13_2 : Conjecture1 13 2 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_13_3 : Conjecture1 13 3 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_17_1 : Conjecture1 17 1 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_17_2 : Conjecture1 17 2 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_19_1 : Conjecture1 19 1 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_19_2 : Conjecture1 19 2 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_23_1 : Conjecture1 23 1 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_23_2 : Conjecture1 23 2 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_29_1 : Conjecture1 29 1 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_29_2 : Conjecture1 29 2 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_31_1 : Conjecture1 31 1 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_31_2 : Conjecture1 31 2 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_37_1 : Conjecture1 37 1 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_37_2 : Conjecture1 37 2 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_41_1 : Conjecture1 41 1 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_41_2 : Conjecture1 41 2 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_43_1 : Conjecture1 43 1 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_43_2 : Conjecture1 43 2 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

/-- Also `p = 5`, which Swisher excludes and Corollary 2 includes. -/
theorem conjecture1_5_1 : Conjecture1 5 1 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_5_2 : Conjecture1 5 2 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_5_3 : Conjecture1 5 3 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem conjecture1_5_4 : Conjecture1 5 4 := by
  simp only [Conjecture1, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_5_1 : Corollary2Exact 5 1 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_5_2 : Corollary2Exact 5 2 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_5_3 : Corollary2Exact 5 3 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_5_4 : Corollary2Exact 5 4 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_7_1 : Corollary2Exact 7 1 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_7_2 : Corollary2Exact 7 2 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_7_3 : Corollary2Exact 7 3 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_11_1 : Corollary2Exact 11 1 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_11_2 : Corollary2Exact 11 2 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_11_3 : Corollary2Exact 11 3 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_13_1 : Corollary2Exact 13 1 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_13_2 : Corollary2Exact 13 2 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_13_3 : Corollary2Exact 13 3 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_17_1 : Corollary2Exact 17 1 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_17_2 : Corollary2Exact 17 2 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_19_1 : Corollary2Exact 19 1 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_19_2 : Corollary2Exact 19 2 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_23_1 : Corollary2Exact 23 1 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_23_2 : Corollary2Exact 23 2 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_29_1 : Corollary2Exact 29 1 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_29_2 : Corollary2Exact 29 2 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_31_1 : Corollary2Exact 31 1 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_31_2 : Corollary2Exact 31 2 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_37_1 : Corollary2Exact 37 1 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_37_2 : Corollary2Exact 37 2 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_41_1 : Corollary2Exact 41 1 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_41_2 : Corollary2Exact 41 2 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_43_1 : Corollary2Exact 43 1 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

theorem corollary2Exact_43_2 : Corollary2Exact 43 2 := by
  simp only [Corollary2Exact, eps, F_eq_Sc]; decide +kernel

end SwisherK3
