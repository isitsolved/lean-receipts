## 13. Research round 6 (version 9): {3,4,23} past the halfway mark, with an explicit height bound instead of a point search

Round 6 returns to $\{3,4,23\}$ under Baker's conjecture, the signature closest to being settled (§11.2, §12.3). It uses two theorems from the literature in place of computation: Kolyvagin's theorem for the curves whose rank 2-descent leaves open, and the explicit lower bound of Voutier and Yabuta for the canonical height on Mordell curves. Everything ran as one low-priority process.

### 13.1 D14: the 2,817 curves of rank 0 or 2 have rank 0

For $p=23$, 2,817 of the 26,880 curves $Y^2=X^3\pm b^5$ ($b\le13\,441$) had 2-descent bounds $0\le r\le2$, all with root number $+1$. PARI's `ellL1` gives $L(E,1)\ne0$ for **every one of them**; the smallest value is $0.0147$, far above the numerical precision. By Kolyvagin's theorem each has rank 0, so its only rational points are torsion, and none of them comes from a solution (Lemma 12.3). As in §11.1, this step relies on PARI's numerical evaluation of $L(E,1)$.

### 13.2 D13: an explicit height bound replaces `ellratpoints`

The certificate of §11.1 needed a search for all points of naive height up to Silverman's constant, about $10^8$ for large $b$; that is where D11 stopped. A lower bound for the canonical height of non-torsion points removes that search.

**Theorem 13.1 (Voutier–Yabuta, Acta Arith. 173 (2016), Thm. 1.2).** Let $k'$ be a sixth-power-free integer and $P$ a non-torsion point of $Y^2=X^3+k'$. In Silverman's normalization, $\hat h(P)$ exceeds the smallest of four explicit bounds, one for each pattern of Tamagawa numbers at primes $p>3$ (all of which divide 12 here). With $L=\log|k'|$ the weakest is $\frac1{36}L-0.2247$ for $k'<0$ and $\frac1{36}L-0.2262$ for $k'>0$; the others are $\frac16L$, $\frac1{24}L$, $\frac1{18}L$ minus constants below $1.3$.

PARI's canonical height is twice Silverman's, so with $h_{\min}(k)=2\min(\dots)$ every non-torsion point satisfies $\hat h_{\rm PARI}(P)>h_{\min}(k)$, where $k'$ is the sixth-power-free part of $k$ (the curves are isomorphic and $\hat h$ is unchanged).

**Lemma 13.2 (index bound).** Let $V$ be $r$ independent points of $E(\mathbb Q)$, $r=\operatorname{rank}E(\mathbb Q)\in\{1,2\}$, with regulator $R(V)$, and let $n=[E(\mathbb Q):\langle V\rangle]$ modulo torsion. Then
$$n^2\le R(V)/h_{\min}\ (r=1),\qquad n^2\le\gamma_2^2R(V)/h_{\min}^2\ (r=2),\quad\gamma_2=2/\sqrt3.$$

*Proof.* The regulator of $E(\mathbb Q)$ is $R(V)/n^2$. For $r=1$ it equals $\hat h$ of a generator, which exceeds $h_{\min}$. For $r=2$, Hermite's inequality gives $h_{\min}<\lambda_1\le\gamma_2\sqrt{R(V)/n^2}$. $\square$

So `ellsaturation(E, V, n_max)` with $n_{\max}=\lfloor$bound$\rfloor$ proves that $V$ is a basis, with no search for small points. The complete lattice search of §10.6 (`qfminim` up to $H_{\max}$) then finishes the curve.

**Sanity check.** For every curve $Y^2=X^3\pm b^5$ with $b\le300$ and positive rank, the smallest saturated generator found by `ellrank` has height at least $7.6\,h_{\min}$.

**Result 13.1.** Among the curves with $3697<b\le13\,441$, **645** have generators stored by the 2-descent of §11.2 (601 of rank 1, 44 of rank 2). For all of them the index bound gives $n_{\max}\le39$ (median 5), saturation proves a basis, and the complete lattice search finds **no solution**. For 26 curves whose sixth-power-free part is small, the bound is not positive and they are left open.

**Where $\{3,4,23\}$ stands** (26,880 curves, $b\le13\,441$, both signs):

| ruled out by | curves |
|---|---|
| rank 0 by 2-descent (§11.2) | 10,458 |
| $L(E,1)\ne0$, Kolyvagin (§13.1) | 2,817 |
| certified basis + complete search, $b\le3697$ (§11.2) | 730 |
| certified basis via Theorem 13.1 + complete search, $b>3697$ (§13.2) | 645 |
| **total ruled out** | **14,650** |
| **open** (positive rank, no generator known, or bound not positive) | **12,230** |

Almost all open curves have rank 1 and no generator found by 2-descent. A Heegner point would give one, but for conductors near $10^{10}$ PARI's `ellheegner` needs more than 1.4 GB, more than we allow on this machine. **$\{3,4,23\}$ stays open under Baker's conjecture.** Theorem 13.1 removes the step that was the bottleneck in round 4; what remains is finding generators.

### 13.3 D15: what a Lean-checked Baker bound gives for {3,4,23}

The method of §11.3 replaces $(\log N)^\omega/\omega!$ by $3^{3\omega}N^{1/3}$ (after cubing). For $(3,4,23)$ ($xyz=276$, $xy+yz+zx=173$) this gives $c^{136}<(6/5)^{828}3^{828\omega}$. With the primorial as lower bound for the radical, $\omega\le50$ and so $C^{23}<10^{145.7}$, far above the bound $10^{94.95}$ of the robust computation. The loss is the factor $3^{3\omega}$; a useful Lean bound needs interval arithmetic for $(\log N)^\omega/\omega!$. We did not formalize it.

**Lean (new, core Lean only).** `BealTorsion.lean` proves the arithmetic step of Lemma 12.3: `pow_not_dvd : Nat.gcd a b = 1 → 2 ≤ b → 1 ≤ m → ¬ b ^ (2 * m) ∣ a`, so the X-coordinate $a/b^{2m}$ of the point attached to a solution is not an integer. `#print axioms` gives `propext` and `Quot.sound`.

### 13.4 O16: which residue classes would a counterexample prefer?

For each order and each variable we computed the local density of solutions per residue class, $\delta_\ell(c)=N_\ell(c)/\ell$ normalized to mean 1, for all primes $\ell\le60$ (`o16_classes.py`). The product of the maxima says how much more likely the best combination of classes (realizable by the Chinese remainder theorem) is than the average:
- the base of the $p$-th power in $\{3,4,p\}$: up to **24 times** the average, from $\ell=7,13,19,31,37,43$ (where both $X^3$ and $Y^4$ miss residues) and from parity at 2 and 3;
- the base of the cube in $\{3,4,13\}$ and $\{3,4,23\}$: 4.8 and 3.3 times;
- in $\{3,5,7\}$ and $\{3,5,11\}$: at most 3.2 times, mostly from $\ell=31$.

Every other variable stays within a factor 1.64, which comes from the coprimality conditions at 2 and 3. So the local structure can concentrate the expected number of solutions by at most a factor 24, which leaves the estimate of §12.5 (about $10^{-14}$ above the searched bounds) far below 1. Targeted searches could use these classes, but they do not change the picture.

### 13.5 Summary of round 6

- $\{3,4,23\}$ under Baker: 14,650 of 26,880 Mordell curves are ruled out (was 10,458), with 2,817 by $L(E,1)\ne0$ and 645 by a certificate that uses an explicit height bound instead of a point search. 12,230 curves remain, almost all needing a generator.
- No signature is newly settled. The list of §11.7 stands.
- Not done this round: O17 (two-power triples near the quality threshold) and O18 (calibrating the heuristic on Fermat–Catalan solutions).

None of this proves Beal's conjecture.
