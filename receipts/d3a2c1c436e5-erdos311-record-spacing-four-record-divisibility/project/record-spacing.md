Let $L_n=\operatorname{lcm}(1,\ldots,n)$. For a real target $t$, write $d_t(n)$ for the least **nonzero** distance from $t$ to a reciprocal sum of a subset of $[n]=\{1,\ldots,n\}$. Erdős and Graham asked whether $-\log d_1(n)/n$ converges to a number in $(0,1)$.

**Theorem.** Put $C=625/766=0.81592689\ldots$. For every sufficiently large integer $X$ and every $t\in L_{\lfloor X/3\rfloor}^{-1}\mathbb Z$, there is an integer $n\in[X,8X]$ such that
$$d_t(n)>e^{-Cn}.$$
In particular this holds on every such interval for $t=1$, and eventually for each fixed rational $t$. The threshold for $X$ in the grid statement is independent of the numerator and denominator of $t$.

**Density consequence.** For every fixed rational $t$ and every $c>C$, the lower asymptotic density of the integers $n$ satisfying $d_t(n)>e^{-cn}$ is at least $(1-C/c)/8$. Indeed, apply the theorem with $X=\lfloor Y/8\rfloor$. For its witness $n$, every integer $m$ with $Cn/c<m\le n$ satisfies $d_t(m)\ge d_t(n)>e^{-cm}$. There are at least $(1-C/c)n-O(1)$ such integers at most $Y$.

Sawin's July 2026 comment on the problem proved an infinite subsequence for every exponent above $5/6$. His next comment gives a bound of about $0.69$ for the exponent **if** the proposed limit exists. Our result strengthens the unconditional subsequence statement and places witnesses in every sufficiently large multiplicative interval. Existence of the limit and the stronger suggested subexponential behavior of $d_1(n)$ remain open. The earlier finite table in iis:2612.00591 supplies examples and controls for the arithmetic inequalities below.

### Signed errors at record times

Fix $X$ and an allowed $t$. Call $r$ a record time if $d_t(r)<d_t(r-1)$, counting the initial level separately. At $r$ choose a signed error $x_r=\sum_{a\in A_r}1/a-t$ with $|x_r|=d_t(r)$. These errors are nonzero and have strictly decreasing magnitudes at successive records. The error stays at this magnitude up to the integer just before the next record.

Suppose, for a contradiction, that $d_t(n)\le e^{-Cn}$ throughout $[X,8X]$. If $r'$ is the record following $r$ and $r'-1$ belongs to this interval, then
$$|x_r|\le e^{-C(r'-1)}. \tag{1}$$
Include zero as an additional point. A difference of two of the points has magnitude at most twice the larger constituent error. All pair differences are nonzero.

Take two consecutive signed record errors ending at time $N$, with following record $V$. Scale the three points, including zero, by $L_N$. They are integers because $L_{\lfloor X/3\rfloor}\mid L_N$ for $N\ge X$. For each prime $N/2<p\le N$, a scaled error has at most two possible residues modulo $p$. Only the denominator $p$ contributes, and $L_Nt\equiv0\pmod p$. Indeed the allowed target has denominator supported on primes at most $X/3$, and $p$ divides $L_N$. Among three points with two labels some pair agrees. Hence the product of the three scaled differences is a nonzero integer divisible by every such $p$.

Write $P(u,v)=\prod_{u<p\le v}p$. Dividing out the scale, the product of the three absolute differences is at least $P(N/2,N)/L_N^3$. For two of the factors (1) gives a bound using $N-1$, and for one it gives a bound using $V-1$. The prime number theorem in the forms $\log L_N=N+o(N)$ and $\vartheta(y)=\sum_{p\le y}\log p=y+o(y)$ gives
$$C(V+2N)\le (5/2)N+o(N). \tag{2}$$
This holds whenever $N-1,V-1$ lie in the assumed interval and $N\ge X$. All errors here and below are uniform in $t$ and the chosen records. The constant $2$ in the bound for a difference and the shifts by one cost only $O(1)$ after taking logarithms.

### Four consecutive record errors

Let $H,M,N,V$ be consecutive record times, and use the errors at the record immediately preceding $H$, at $H$, at $M$, and at $N$. With zero there are five points and ten pair differences. Suppose $2N/3\le M<N$. Modulo a prime $p>N/3$, at most $p$ and $2p$ can contribute to the scaled sum. All older denominators are at most $M$, except in the single newest witness. The following counts are lower bounds on the number of equal-residue pairs.

| Prime range | Reason | Pairs |
|---|---|---:|
| $N/2<p\le N$ | Five entries in two classes. The minimum occurs in a $3+2$ split. | 4 |
| $M<p\le N$ | The four older entries, including zero, all have residue zero. | 6 |
| $N/3<p\le N/2$ | Five entries have at most four possible subset sums from $p,2p$. | 1 |
| $M/2<p\le N/2$ | The four older entries have at most two labels, yielding at least two equal pairs. | 2 |

The second and fourth rows strengthen the first and third on their respective subintervals. Consequently the nonzero integer product of the ten scaled differences is divisible by
$$P(N/2,N)^4 P(N/3,N/2) P(M,N)^2 P(M/2,N/2). \tag{3}$$
The improvement on the last row contributes a full factor $P(M/2,N/2)$. Divisibility follows prime by prime, with one power for each distinct equal-residue pair. No independence of the residue choices is needed.

After removing $L_N^{10}$, (3) gives a lower bound for the product of the ten absolute differences. Formula (1) bounds four factors using $H-1$, three using $M-1$, two using $N-1$, and one using $V-1$. The logarithm of the right side of (3) is
$$2N+N/6+2(N-M)+(N-M)/2+o(N).$$
It follows that
$$C(V+2N+3M+4H)\le (16/3)N+(5/2)M+o(N). \tag{4}$$
Uniformity in $2N/3\le M<N$ follows by bounding the absolute prime-number-theorem remainder at each of the four endpoints. Only $H-1,M-1,N-1,V-1$ must belong to the interval in (1). The record preceding $H$ can occur before $X$.

### Ten record times cannot fit

For sufficiently large $X$, replace each $o(N)$ on the right of (2) and (4) by $\varepsilon N$, where $\varepsilon=10^{-6}$. Suppose there are ten consecutive record times $a_0<\cdots<a_9$ in $(X,8X]$. Equation (2) applies to all nine consecutive ratios, using the previous record error for $a_0$ when necessary. It implies $a_{i+1}\le q_0 a_i$, where $q_0=1.06401$. In particular $a_{i+1}>2a_{i+2}/3$ for every available pair of indices. Thus (4) applies to all seven consecutive quadruples.

If $M\le qH$ and $N\le qM$ in (4), use $H\ge M/q$ and $M\ge N/q$. For the four $q$ below, $C(3+4/q)\ge5/2$, so both substitutions retain the inequality direction. They give
$$V/N\le F(q)=\frac{16/3+\varepsilon+(5/2)/q}{C}-2-3/q-4/q^2.$$
All the following numbers are exact terminating decimals.

| Input $q$ | Verified upper bound for $F(q)$ |
|---:|---:|
| $1.06401$ | $1.0636$ |
| $1.0636$ | $1.061$ |
| $1.061$ | $1.05$ |
| $1.05$ | $1$ |

After the first substitution the new bound holds for edges of index $i\ge2$ in $a_{i+1}/a_i$. The three remaining substitutions apply from indices $4,6,8$. The last gives $a_9\le a_8$, a contradiction. This argument uses a finite window, without any regularity assumption on record spacing.

### The interval contains ten drops under the contrary hypothesis

Set $b=123/100$ and $y_j=\lfloor b^jX\rfloor$ for $0\le j\le10$. We have $b^{10}<8$ and $Cb>1$. At $y_j$, the positive error is at least $1/L_{y_j}$ since $L_{y_j}t$ is integral. If there is no record in $(y_j,y_{j+1}]$, this same lower bound holds at $y_{j+1}$. But $\log L_{y_j}=y_j+o(y_j)<C y_{j+1}$, contradicting the assumed upper bound there. The ten disjoint subintervals therefore contain at least ten record times, hence ten consecutive ones in $(X,8X]$. This proves the theorem.

**Verification.** The attached Lean project checks the scaled reciprocal congruence, the prime-power divisor arising from equal residues, the multiplication of distinct prime powers, the finite collision counts, the exact constants the absolute-value product estimates, and the contradiction for ten abstract record times satisfying (2) and (4) with the stated tolerance. The conversion using the prime number theorem and the concluding density argument are given in the text. An independent Python checker evaluates the finite inequalities with rational arithmetic and tests (3) against the 52 applicable four-record windows in the previously published table through 142.
