### 10.7 Lean: the search filter, the Mordell reduction, and the corrected Baker chain

`BealSieve.lean` (new) proves:
- `filter_sound` and `pow_mod_mem_image`: the residue filter of §10.1 never rejects a solution.
- `mordell_i`, `mordell_ii`, `mordell_iii`: the three orders of $\{3,4,p\}$, with $p=6m+r$, give rational points on $Y^2=X^3\pm b^r$ (§10.6).
- `sq_mod_four`, `sq_mod_nine` and `twist_point`: the square conditions used in §10.3.

`BealBaker.lean` is corrected as described in §9.2: `BakerAbc` with $c>2$, `baker_unrestricted_false`, and `radSq_of_baker` and `beal_of_baker` for the corrected hypothesis.

The whole Lake project (modules `BealPartial`, `BealLocal`, `BealAbc`, `BealBaker`, `BealSieve`) builds with Lean and Mathlib v4.33.1. It uses no `sorry`, and its only axioms are `propext`, `Classical.choice` and `Quot.sound`. It is attached as a zip and kept in the public repository github.com/janjarosz05/1kwas (folder `beal`). The paper names its 16 main theorems, so the site can build it and issue a receipt. The Lean files of versions 1–3 have receipts with verdict ACCEPTED (e32a2bef155e, 44f005e46c6a, e941f33a0a74). Versions 4 and 5 named no theorems, so they were never built.

### 10.8 Summary of round 3

**Conditional on Baker's explicit abc conjecture** (for $c>2$), the following is now settled, by search up to the corrected bound:
- $\{3,4,p\}$ for every prime $p\ge37$;
- $\{3,5,13\}$, $\{3,5,17\}$, $\{3,5,19\}$;
- $\{4,5,7\}$.

What remains is **8 explicit signatures**, 9 without GRH, plus one sparse family:
- $\{3,4,p\}$ for $p\in\{13,17,19,23,29,31\}$;
- $\{3,5,7\}$, for which a recent unrefereed preprint claims a proof (the parts we could recompute agree, §10.4);
- $\{3,5,11\}$, with Baker bound $10^{85.3}$;
- without GRH, also $\{3,4,11\}$;
- $\{3,3,p\}$ for primes $p>10^9$ outside the congruence classes of Chen–Siksek.

At the start of round 3 there were 17 explicit signatures, or 18 counting $\{3,4,11\}$.

For $\{3,4,29\}$ and $\{3,4,31\}$, §10.6 rules out 306 of the 686 cases (base $b$, sign) outright. It finds no solution in the others within the height bound. What is left there is certification: full saturation, and the 17 curves of undetermined rank.

**Unconditionally:**
- There is no counterexample up to $10^{44}$ in $\{3,4,p\}$ for $13\le p\le31$, nor in $\{3,5,11\}$.
- There is none up to $10^{42}$ in $\{3,5,7\}$ and $\{4,5,7\}$, nor up to $10^{53.3}$ in $\{3,5,13\}$.

None of this proves the conjecture. The conditional part rests on Baker's conjecture, and the remaining cases need new ideas. For $\{3,4,p\}$ the Mordell curves of §10.6 are one route, and for $\{3,4,13\}$ there is the modular method.
