# The divisor ordering of generalized ménage numbers

For $1\le k<n$, let $T(n,k)$ count the permutations of the residues modulo $n$ with $\sigma(i)\ne i$ and $\sigma(i)\ne i+k$ for every $i$. **If $\gcd(n,j)<\gcd(n,k)$ and $(n,k)\ne(6,3)$, then $T(n,j)<T(n,k)$.** At the exceptional row, $T(6,1)=80$, $T(6,2)=82$, and $T(6,3)=80$. Consequently $T(n,1)$ always attains the row minimum, and the inequality above $T(n,1)$ is strict whenever $\gcd(n,k)>1$, with the stated exception. These are the three conjectures in A354408. [OEIS A354408](https://oeis.org/A354408) · [Original discussion](https://math.stackexchange.com/questions/4458625)

## Counting by cycle type

Put $d=\gcd(n,k)$ and $m=n/d$. The shift by $k$ has $d$ cycles, each of length $m\ge2$. Write $U_s=T(s,1)$ for $s\ge2$ and $U_0=1$. Touchard's formula for permutations discordant with two given permutations, in Shevelev's binomial form, gives

$$
T(n,k)=F(d,m)=\sum_{r=0}^{\lfloor d/2\rfloor}\binom dr U_{(d-2r)m}.
$$

Indeed, choosing negative signs on $r$ of the $d$ cycle lengths gives the signed sum $(d-2r)m$. Pair opposite sign choices. When $2r=d$, Touchard's central value $2$ and the factor $1/2$ give the displayed contribution $\binom dr U_0$. Touchard announced the formula in 1934 and published the general result in *Scripta Mathematica* 19 (1953), 109–119. Shevelev gives the binomial version in §2, equation (2.5) and Lemma 1. [Shevelev, pp. 96–97](https://www.mathnet.ru/links/87d5f2a44e678c9a2ec8c1be0fa73b0f/dm720.pdf)

The values $U_2=0$ and $U_3=1$ follow by enumeration. For $s\ge2$, inject the permutations counted by $U_s$ into those counted by $U_{s+1}$. Label the new positions $0,1,\ldots,s$. Put $\tau(0)=\sigma(0)+1$, $\tau(1)=0$, and $\tau(i+1)=\sigma(i)+1$ for $1\le i<s$. The images form a permutation. At row zero the image exceeds one. Row one can use zero, and every later row avoids its own index and its cyclic successor by the original restrictions and the positive image there. Deleting the new position recovers $\sigma$. Thus $U_s$ is nondecreasing from $s=2$ onward, and positive from $s=3$.

## Comparing two divisors

Suppose $n=dm=e\ell$ with $1\le d<e$ and $m,\ell\ge2$. Then $m>\ell$. For $2r\le d$, the binomial coefficients satisfy $\binom dr\le\binom er$. The corresponding ménage indices are

$$
a=n-2rm,\qquad b=n-2r\ell\ge a.
$$

If $a\ge2$, monotonicity gives $U_a\le U_b$. Otherwise $a=(d-2r)m=0$, so $d=2r$ and $b=(e-d)\ell\ge2$. For $b\ge3$, positivity gives $U_b\ge U_0$. The remaining possibility $b=2$ forces $e=d+1$ and $\ell=2$. Hence $d(m-2)=2$. Since $d=2r$ is positive and even, $d=2,e=3,n=6$. Outside this case every shared summand is nondecreasing and all additional summands are nonnegative.

For strictness take $r=1$ on the larger side. Its index is $b=(e-2)\ell$. This index is zero when $e=2$, and is at least three unless $e=3,\ell=2$. Thus $U_b>0$ outside $(n,e)=(6,3)$. If $d=1$, this gives a positive additional term. If $d\ge2$, the coefficient increases from $d$ to $e$, so the term increases strictly. Finally, for $0<k<6$, the condition $\gcd(6,k)=3$ forces $k=3$. Direct enumeration gives the three exceptional-row values above. Equal gcd values give equal counts by the same cycle formula, proving both assertions about the first entry.

## Scope and verification

Henderson found the minimum permanent among matrices with at most two zeros in every line. McKay and Wanless characterized the extremizing two-row Latin rectangles and gave the Chebyshev product identity for merging two cycles. André gave a direct rook-polynomial comparison for the offsets $\{-1,1\}$, which compares the cycle counts one and two. The comparison above applies to every pair of distinct proper divisors, including pairs where neither divides the other. [Henderson, 1975](https://doi.org/10.4153/CMB-1975-064-6) · [McKay and Wanless, 1998, §3](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v5i1r11) · [André, 2026, §6](https://arxiv.org/abs/2610.23958)

The Lean proof starts from the permutation cardinality and derives the cycle formula by rook inclusion–exclusion and a three-state transfer matrix. A separate subset dynamic program checks the original permutation counts through $n=20$, comparing all 190 entries against the formula and checking all 510 strict comparisons in that range.
