# Irreducibility of x(x²+1)^m + p^k — partial formalization for posed-5837

Lean and Mathlib are pinned to v4.33.1. The manifest records the exact commits.
Use the archive root as the working directory. On a fresh installation, run
`lake exe cache get` and then `lake build`. No additional Lean files are required.

## What the main statements say

For a prime p congruent to 3 modulo 4 and positive integers m,k, let g = gcd(m,k).

* `Posed5837.irreducible_from_gcd` proves irreducibility over ℚ if g = 2 and p^(k/2) ≥ 31,
  or if p does not divide g and p^(k/g) ≥ (2g)^5.
* `Posed5837.irreducible_large_reduced_power` and
  `Posed5837.irreducible_gcd_two_large` give the two parameterized forms with m = bE,
  k = bH, gcd(E,H) = 1. There is no upper bound on b in the first theorem.
* `Posed5837.trace_obstruction` and `Posed5837.reduced_prime_power_bound`
  give necessary conditions for reducibility when g ≥ 2 and p does not divide g.
* `Posed5837.irreducible_of_coprime` and `Posed5837.irreducible_of_two_pow_lt`
  cover the coprime and large-constant cases.

The dependency chain for the new results runs through the trinomial transformation,
the unramified local construction, Weierstrass preparation, a Frobenius-stable
subproduct, an integer trace congruence and bounds on the two complementary traces.
The root file imports all twelve modules. The five new statements are checked with
`#print axioms` in `Posed5837/MainTheorems.lean`.

## Scope

The attached research note makes broader mathematical claims than the Lean results.
The wild ramification argument, all steps needed for the small reduced prime powers,
the full density estimate and the unrestricted conjecture are outside the end-to-end
formal proofs. The analytic estimates in Section7_11 and Section10_11_Bridge have
explicit hypotheses. The finiteness lemma there bounds a set defined by inequalities.

The independent integer check for Section 8 runs with
`python support/verify5837.py` (standard library). It is not a Lean dependency.
The separate Lean certificate `Posed5837.smallExponent` verifies a finite Boolean
condition. Its interpretation as a factorization obstruction still uses a written
argument.
