
## 11. Research round 4 (version 7): {3,4,31} under Baker, a Lean bound for {3,5,19}, and GPU searches

### 11.1 D10: {3,4,31} is settled under Baker's conjecture

§10.6 reduced $\{3,4,31\}$ under Baker's conjecture to 210 Mordell curves $Y^2=X^3\pm b$, $2\le b\le106$, with a height-bounded lattice search on the 132 curves of positive rank. What was missing there was full saturation. We now certify it, using only explicit inequalities.

**Lemma 11.1 (saturation certificate).** Let $V$ be $r$ independent points of $E(\mathbb Q)$, with $r=\operatorname{rank}E(\mathbb Q)$, such that $[E(\mathbb Q):\langle V\rangle]$ has no prime factor below 100 (`ellsaturation`). Put
$$\lambda=R(V)/101^2\ (r=1),\qquad \lambda=\tfrac{2}{\sqrt3}\sqrt{R(V)}/101\ (r=2).$$
If $E(\mathbb Q)$ has no non-torsion point $P$ with $\hat h(P)\le\lambda$, then $\langle V\rangle=E(\mathbb Q)$ modulo torsion.

*Proof.* If the index were $n>1$, it would be at least 101. The lattice $E(\mathbb Q)/E_{\rm tors}$ would then have regulator $R(V)/n^2\le R(V)/101^2$, and by Hermite's bound ($\gamma_1=1$, $\gamma_2=2/\sqrt3$) its minimum would be at most $\lambda$. $\square$

**Checking the hypothesis.** By Silverman's bound (Math. Comp. 55, 1990, Thm. 1.1, with $j=0$ and $b_2=0$; PARI's $\hat h$ is twice Silverman's), every non-torsion point satisfies
$$\hat h(P)\ge h(x(P))-\tfrac16\log|\Delta|-1.946,\qquad\Delta=-432k^2.$$
So any point with $\hat h(P)\le\lambda$ has $h(x(P))\le\lambda+\tfrac16\log|\Delta|+1.946$; we add a margin of 0.5. `ellratpoints` lists all points up to that naive height, which is at most 160 here. For every one of the 132 curves, none of the listed non-torsion points has height $\le\lambda$. So the generators found by `ellrank` and `ellsaturation` are a basis. With a basis, enumerating all lattice points of height at most $H_{\max}$ (§10.6) is a complete search of the points that can come from a solution. It finds none.

**Result 11.1.** Assuming Baker's explicit abc conjecture, Beal's conjecture holds for $\{3,4,31\}$. This is computer-assisted, through the rank bounds of 2-descent, $p$-saturation for $p<100$, `ellratpoints`, `qfminim`, and Silverman's explicit bounds.

**Result 11.2.** The same method settles $\{3,4,29\}$ under Baker's conjecture. There are 476 curves $Y^2=X^3\pm b^5$ with $b\le239$:
- **228** have rank 0 by 2-descent;
- **17** have 2-descent bounds $0\le r\le2$ but $L(E,1)\neq0$ (`ellanalyticrank`; the values lie between 0.83 and 6.98), so they have rank 0 by Kolyvagin's theorem;
- **231** have positive rank, and every one has a certified basis and a complete search with no solution.

This part also relies on PARI's numerical evaluation of $L(E,1)$.

### 11.2 D11: {3,4,23}, about 27,000 curves

For $p=23$ ($r=5$), Baker's bound $10^{94.95}$ allows $b\le13441$, which gives **26,880** curves $Y^2=X^3\pm b^5$. Their 2-descent ranks:

| rank 0 | rank 1 | rank 2 | 0 or 2 | 1 or 3 |
|---|---|---|---|---|
| 10,458 | 13,326 | 186 | 2,817 | 93 |

The 10,458 curves of rank 0 have only torsion points, none of which gives a solution, so those cases are ruled out. For the others we ran the certification of §11.1 up to $b=3697$:
- **730** curves certified with a complete search, no solution;
- **3,261** curves of rank 1 where `ellrank` found no generator;
- **718** curves of undetermined rank.

Beyond $b\approx4000$ the certificate becomes expensive. Silverman's constant grows like $\frac16\log|\Delta|$, so `ellratpoints` would have to search to height $\approx10^8$. To finish $\{3,4,23\}$ one needs sharper height bounds (Cremona–Prickett–Siksek) and Heegner points for about 12,000 rank-1 curves. **$\{3,4,23\}$ stays open under Baker's conjecture.**

### 11.3 D12: a Lean-checked Baker bound for {3,5,19}

`BealBakerBound.lean` proves `baker_bound_3_5_19`, with standard axioms only:
> If `BakerAbc` holds, $\gcd(A,B,C)=1$, $x,y,z\ge3$, $xyz=285$ and $xy+yz+zx=167$ (that is, $\{x,y,z\}=\{3,5,19\}$ in some order), and $A^x+B^y=C^z$, then $C^z<10^{56}$.

**Proof outline (all steps in Lean).**
1. Put $N=\operatorname{rad}(abc)$. Then $N^{285}<c^{167}$, from `abc_sharp` and $\operatorname{rad}\le ABC$.
2. The $n$ distinct primes dividing a number have product at least $g(n)=2\cdot3\cdot5\cdots(2n-1)$, because all of them except possibly 2 are odd (`g_le_prod`, `g_le_rad`).
3. Since $(L/3)^\omega/\omega!\le e^{L/3}$, we get $(L^\omega/\omega!)^3\le3^{3\omega}e^L$ (`pow_div_factorial_cube_le`).
4. Baker gives $c^3<(6/5)^3\,3^{3\omega}N^4$. Raising to the 285th power and using step 1 gives $c^{187}<(6/5)^{855}\,3^{855\omega}$.
5. If $\omega\le25$, this forces $c<10^{56}$. The check $6^{855}3^{855\cdot25}\le5^{855}10^{56\cdot187}$ is done by the kernel.
6. If $\omega\ge26$, it contradicts $N\ge g(\omega)$: $6^{501}3^{501\omega}\le5^{501}g(\omega)^{187}$, by induction from $\omega=26$.

The GPU search (§11.4) found no coprime solution of $\{3,5,19\}$ in any order up to $10^{56}$. So under Baker's conjecture $\{3,5,19\}$ is settled with a Lean-checked bound; only the search is outside Lean. The same method gives Lean bounds for any signature where $\frac{\log(6/5)+3\omega\log3}{\dots}$ stays small. Signatures with $s$ close to $7/12$, such as $\{3,4,p\}$ for small $p$, need the primorial instead of $g$.

### 11.4 O10: the sieve on a GPU

`r4/o10_gpu.cu` is a CUDA version of the bit-parallel wheel (§10.1), with one thread per wheel class and block of words. On an RTX 3060 Ti it covers about $1.6\cdot10^{13}$ pairs per second, about 20 times the six-core CPU. For $\{3,4,13\}$ at $10^{44}$ it returns exactly the same candidate pairs as the CPU program in all three orders.

| signature | searched to | pairs | solutions | coprime |
|---|---|---|---|---|
| $\{3,4,13\}$ | $10^{48}$ | $9.7\cdot10^{15}$ | 309 | **0** |
| $\{3,4,13\}$ | $10^{50}$ | $4.4\cdot10^{16}$ | 381 | **0** |
| $\{3,4,17\}$ | $10^{48}$ | $1.3\cdot10^{15}$ | 6 | **0** |
| $\{3,4,19\}$ | $10^{48}$ | $6.7\cdot10^{14}$ | 4 | **0** |
| $\{3,4,23\}$ | $10^{48}$ | $2.4\cdot10^{14}$ | 1 | **0** |
| $\{3,4,29\}$ | $10^{48}$ | $9.0\cdot10^{13}$ | 3 | **0** |
| $\{3,4,31\}$ | $10^{48}$ | $7.1\cdot10^{13}$ | 1 | **0** |
| $\{3,5,19\}$ | $10^{56}$ | $2.8\cdot10^{14}$ | 4 | **0** |

### 11.5 O11: near misses inside the open signatures behave randomly

In §8.4, near misses among *all* perfect powers were hundreds of times more frequent than a random model predicts, because of families with difference $\pm1$. We repeated the count inside the open signatures, with all three orders each.
- For every coprime pair we take the distance $d$ from the third term to the nearest $e$-th power and write $d=V^\theta$.
- The random model expects $\min(1,\,2V^{\theta-1+1/e}/e)$ such pairs for each $V$.
- Pairs in which one term is itself an $e$-th power are excluded, because they are trivially close (for example $C$ a cube in $C^{13}-B^4$).

| signature | up to | coprime pairs | $\theta\le0.40$ obs./exp. | $\theta\le0.45$ | $\theta\le0.50$ | $\theta\le0.55$ |
|---|---|---|---|---|---|---|
| $\{3,4,13\}$ | $10^{28}$ | $1.6\cdot10^{9}$ | 219 / 192 | 2840 / 2792 | 49545 / 48561 | 942577 / 928364 |
| $\{3,4,17\}$ | $10^{29}$ | $1.0\cdot10^{9}$ | 79 / 77 | 1234 / 1145 | 22327 / 21339 | 457303 / 446687 |
| $\{3,4,23\}$ | $10^{30}$ | $6.9\cdot10^{8}$ | 39 / 33 | 494 / 510 | 10864 / 10264 | 243736 / 236798 |
| $\{3,5,7\}$ | $10^{26}$ | $9.8\cdot10^{8}$ | 371 / 344 | 4206 / 4218 | 60076 / 60040 | 926759 / 927111 |
| $\{3,5,11\}$ | $10^{31}$ | $1.2\cdot10^{9}$ | 39 / 40 | 624 / 616 | 13286 / 13278 | 335722 / 335486 |

**Result 11.3.** In all five signatures, the observed counts agree with the random model to within a few percent for $\theta\ge0.40$, and within Poisson error below. There is no excess and no family approaching difference zero, unlike the $\pm1$ families among general powers. Near misses therefore give no hint of a counterexample in the open signatures.

### 11.6 O12: {3,5,11} to 10^50

All three orders of $\{3,5,11\}$ were searched to $10^{50}$ ($6.9\cdot10^{14}$ pairs), with 7 non-coprime solutions and **no coprime one**. The Baker bound for this signature is $10^{85.3}$.

### 11.7 Summary of round 4

**Conditional on Baker's explicit abc conjecture** (for $c>2$), round 4 settles $\{3,4,31\}$ and $\{3,4,29\}$ (§11.1, computer-assisted with certified saturation). It also gives $\{3,5,19\}$ a Lean-checked bound (§11.3). What remains is **6 explicit signatures**, 7 without GRH, plus one sparse family:
- $\{3,4,p\}$ for $p\in\{13,17,19,23\}$; for $p=23$, 10,458 of 26,880 Mordell cases are ruled out;
- $\{3,5,7\}$, for which a recent unrefereed preprint claims a proof;
- $\{3,5,11\}$;
- without GRH, also $\{3,4,11\}$;
- $\{3,3,p\}$ for primes $p>10^9$ outside the congruence classes of Chen–Siksek.

**Unconditionally:**
- There is no counterexample up to $10^{48}$ in $\{3,4,p\}$ for $13\le p\le31$, nor up to $10^{50}$ in $\{3,4,13\}$ and $\{3,5,11\}$, nor up to $10^{56}$ in $\{3,5,19\}$.
- Near misses inside the open signatures follow the random model.

None of this proves Beal's conjecture.
