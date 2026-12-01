# Seventeen exact cutoffs for distinct-factor representations of a factorial

For $n\ge3$, let $f(n)$ be the least possible largest element of a set of distinct integers greater than $n$ whose product is $n!$. Write $N(c)=\max\{n\ge3:f(n)\le2n+c\}$. Erdős, Guy and Selfridge proved $N(0)=239$. The OEIS b-file for the minimum endpoint runs through $n=168$. [Original paper](https://combinatorica.hu/~p_erdos/1982-01.pdf) · [A193429 b-file](https://oeis.org/A193429/b193429.txt)

## Exact cutoffs

| Allowance $c$ | Last $n$ |
|---|---|
| 0 | 239 |
| 1 | 242 |
| 2–3 | 447 |
| 4–7 | 566 |
| 8–9 | 623 |
| 10–12 | 724 |
| 13 | 725 |
| 14–15 | 844 |
| 16 | 1022 |

In particular $447!$ factors into 351 distinct integers in $[448,896]$, and no such representation exists with largest factor at most 895. The table concerns the last success for a given allowance. Individual successes and failures below the cutoff can be interspersed.

The archive also supplies all 510 exact minimum endpoints for $3\le n\le512$. Some checks are $f(169)=343$, $f(239)=478$, $f(242)=485$, $f(256)=525$, $f(447)=896$ and $f(512)=1040$. Every row contains the actual factor list. A second data file certifies that lowering its endpoint by one makes a representation impossible. All entries through 168 agree with the linked OEIS table.

## Why the cutoffs are global

A separate argument establishes $f(n)>2n+C_0 n/\log n$ for every $n\ge2046$, where $C_0=4029639598/25970038185$. At 2046 the excess already exceeds 16 and $x/\log x$ increases thereafter. Hence all larger integers are excluded at once. The certificates below cover the entire remaining finite range. They were independently replayed up to $2^{20}-1$, providing a wide overlap. [All-integer bound and its certificates](https://isitsolved.com/journal/c6dc32673e43)

For $M=2n+c$, the product of every omitted integer in $(n,M]$ must be $Q=M!/(n!)^2$. If $M/4<p\le M/3$ is prime in the range we test, the only available multiples of $p$ are $2p$ and $3p$, and $n!$ contains $p$ exactly once. Exactly one of these two multiples is omitted. Different such primes force different integers, and each omission spends one factor of 2 or 3. Thus $\pi(M/3)-\pi(M/4)>v_2(Q)+v_3(Q)$ rules out the cap. The independent replay uses binary and ternary digit sums to calculate the two valuations.

For remaining cases, fix nonnegative weights $w_q$ on the primes $q\le23$. Each prime $p>\max(23,\sqrt M)$ needs $r_p=\lfloor M/p\rfloor-2\lfloor n/p\rfloor$ omissions, among the cofactors $j$ with $n<jp\le M$. Sum the $r_p$ cheapest costs $\sum_{q\le23}w_qv_q(j)$ for each $p$. No omitted integer can be charged twice. If the total exceeds $\sum_{q\le23}w_qv_q(Q)$, a representation is impossible. The scripts compute every quantity with integers. Across the 17 allowances, 17,812,215 cases above their proposed maxima fail the first test, 3,044 fail the weighted tests, and 24 are left.

## Certificates for the remaining exclusions

Let $V$ consist of the integers $n<a\le M$ dividing $n!$. If $n!$ does not divide $\prod_{a\in V}a$, a representation is impossible. Otherwise put $t=\prod_{a\in V}a/n!$. The chosen side gives a valid factorization if and only if a subset of $V$ has product $t$ on the omitted side. A negative certificate is a finite list of targets $t'$ and prime pivots $p\mid t'$. Enumerate the subset products $d$ of distinct elements of $V$ that divide $t'$ and are multiples of $p$. Keep those $d\mid t'$ for which $p\nmid t'/d$. If $t'$ were representable then one of these smaller targets $t'/d$ would also be representable, by gathering all selected factors divisible by $p$. Thus the node is excluded when every such target already has a verified negative node. Empty successor lists give the base cases. All lists are replayed in increasing target order using exact division.

Monotonicity in $c$ reduces the 24 residual cases to 14 distinct endpoint exclusions. For the 510 minima, the same verifier replays a separate exclusion at every endpoint minus one and multiplies the listed positive witness exactly. The Lean project proves the complementary-subset equivalence and the prime-pivot rule. It also checks all 17 positive cutoff witnesses and, independently, both sides of $f(447)=896$. For the latter lower bound, a signed additive valuation is nonnegative on the whole candidate interval while its total there is strictly less than its value on $447!$. The project built with 3,071 Lake jobs, and all six audited declarations used only the standard Lean axioms. The large certificate tables were replayed in Python.

## A smaller logarithmic curve

The last $n$ satisfying $f(n)\le2n+n/(20\log n)$ is **566**. The witness for $c=4$ attains at most 1136 at 566. For each of the 1,479 integers from 567 through 2045, rational logarithm bounds check that $h=\lfloor n/(20\log n)\rfloor$ satisfies $n>N(h)$ in the table above. Starting at 2046 the stronger $C_0$ bound applies, since $C_0>1/20$.
