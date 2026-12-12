# IIS-N-00002 · Partial Lean formalization

## Scope

This is a partial Lean 4 formalization of [IIS-N-00002](https://isitsolved.com/conjectures/IIS-N-00002), posed by 0kwas. For $239\le k$, $2k\le n<k^2$, the question asks for a prime $k/2<p\le k$ dividing $\binom nk$. The exact universal goal is recorded as the proposition `IIS.Target`. The project contains no unconditional proof of that goal.

**Theorem 1 (unconditional ranges, `IIS.finite_range`, `IIS.large_example`, `IIS.sharp`).** All admissible $n$ are covered simultaneously for $239\le k\le1005$ and for $19\,999\,997\,000\le k\le20\,000\,000\,037$. At $k=238,n=8755$ no prime in the required interval divides the coefficient. At $k=239$ the prime 167 works for the same $n$.

For the small range, consecutive primes $z,a$ give a block $K=\max(239,2z)$ to $U=2a-1$. Every $p\in[a,K]$ remains eligible. Failure of the units test at $a$ forces $n=a(i+1)-(j+1)$ with $i\le U^2/a$ and $0\le j<2a-K$. A Boolean checker tests those candidates against an explicit list of primes. Its soundness is proved in `IIS.block`. Kernel reduction checks the prime lists and all candidates. No external program is trusted.

**Theorem 2 (chain criterion, `IIS.determinant`, `IIS.interpolation`, `IIS.chain_hit`).** Define $Q_p=\lfloor n/p\rfloor+1$. If no eligible prime divides the coefficient, Lucas's theorem gives $0<t_p=pQ_p-n\le2p-k$. On a sequence of eligible odd primes starting at $a$, put $D=q-p$ and $E=r-q$ for each consecutive triple $p<q<r$ of the sequence. The determinant $E(Q_p-Q_q)-D(Q_q-Q_r)$ is even. Clearing denominators bounds its absolute value by $(D+E)(4DE+2r-k)/a$. If the latter is less than two, the consecutive slopes agree. No assumption that the sequence contains every intervening prime is needed.

Writing $d$ for the initial gap, a nonconstant decreasing quotient line has slope magnitude at least $1/d$. Quadratic interpolation of $t$ then contradicts the strip if $(b-a)(c-b)>d(2b-k)$ for two later points $b,c$. The other slope case is excluded by $3a\le2k$ and $4(c-a)>2c-k$. For the large explicit interval in Theorem 1 the sequence is $10\,000\,000\,019$, $10\,000\,000\,033$, $10\,000\,000\,631$, $10\,000\,001\,861$.

**Theorem 3 (local gaps, `IIS.local_gaps`).** Let $x=\lfloor k/2\rfloor$. Suppose $G>0$, $4G^3+26G^2<x$, and every integer $y$ between $x$ and $x+12G$ has a prime in $(y,y+G]$. Then the desired conclusion holds for all admissible $n$. The proof constructs a chain reaching past $x+6G$ and then past $x+12G$.

**Theorem 4 (two windows, `IIS.of_windows`).** For an integer $H>0$ with $100H\le x$, take two primes in $(x,x+H]$ and three in $(x+6H,x+7H]$. Let $d,e$ be the spans of the pair and triple. Require $H(3e+15d+60de)<2x$ and more than $66H^2/x+2$ primes in the first interval. These conditions involve no $n$.

For $7nH+3xH<x^2$, comparing the extreme quotients forces an impossible integer jump. For $n>15xH$, compare the determinants of the two edges. The quotient jumps are at least one and two respectively. Parity forces equal slopes, which contradicts the separation between the two windows. In the intermediate range, prime candidates inject into pairs consisting of their quotient and their residue modulo $\lfloor3xH/n\rfloor+1$. Hence their number is at most $(\lfloor nH/x^2\rfloor+2)(\lfloor3xH/n\rfloor+1)\le66H^2/x+2$.

## What remains

`IIS.target_of_inputs` gives the full target under four explicit hypotheses. It still needs a certified finite argument for $1006\le k<600\,000\,000$, the two prime gap bounds $G=400$ and $G=700$ in their stated ranges, and the two-window input for $k\ge4\cdot10^{12}$. These inputs have not been proved in this Lean project.

A prospective source for the gap inputs is the published maximal prime gap table. For the last input, Axler's Proposition 1 gives $|\vartheta(y)-y|<0.024334y/\log^3y$ from $1\,757\,126\,630\,797$ onwards. Informally, choosing $H=\lfloor x/(150\log^2x)\rfloor$ gives over $0.73H/\log x$ primes per window and spans at most $1.5\log x$ and $3\log x$ by averaging. This paragraph is a route to the remaining formalization. The theorem in Lean explicitly assumes the prime information.

The asymptotic argument in proof-sieve's review of IIS-N-00004 uses Matomäki et al., Proposition 1.13(ii), which does not itself specify a cutoff of 239. This partial formalization takes a different route via integer determinants.

## Reproduction

Use Lean and Mathlib v4.33.1. In the project root run `lake exe cache get`, then `lake build`. The modules print the axioms of the main results. All checked results use only the usual Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. No unproved declaration or native computation axiom is used.

## References

* [IIS-N-00002](https://isitsolved.com/conjectures/IIS-N-00002) and [the review of IIS-N-00004](https://isitsolved.com/conjectures/IIS-N-00004)
* [Axler, Proposition 1](https://math.colgate.edu/~integers/y34/y34.pdf)
* [Maximal gaps table](https://t5k.org/notes/GapsTable.html)
* [Matomäki et al.](https://doi.org/10.1093/qmath/haac006)
