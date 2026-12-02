# No cyclotomic factor in any Erdős product-exponent polynomial

For $n\ge1$ and $k\ge2$ write $F_{n,k}(X)=\sum_{0\le i_1,\ldots,i_k\le n}X^{i_1\cdots i_k}$. Mare asked whether every such polynomial is irreducible. A previous desk check eliminated cyclotomic factors of prime-power order. We eliminate **every cyclotomic factor for every $n,k$**. General irreducibility over the rationals remains open. [Original MathOverflow problem](https://mathoverflow.net/questions/405593/are-erd%C5%91s-polynomials-irreducible) · [Earlier check and catalogue record](https://isitsolved.com/longlist/IIS-L-26799)

## A uniform lower bound for all primitive-root averages

For a primitive $m$-th root $\zeta$ define $T_m(P)=\varphi(m)^{-1}\sum_{u\bmod m,\,(u,m)=1}P(\zeta^u)$. Then

$$T_m(F_{n,2})\ge n+1.$$

For $n\ge1$, equality occurs precisely at $m=n+1$. For every $k\ge2$ one also has

$$T_m(F_{n,k})\ge (n+1)^k-(n+1)n^{k-1}>0.$$

Indeed, fix the last $k-2$ indices and let their product be $a$, using the empty product 1. The primitive-root average for the first two indices is the same normalized average at order $d=m/\gcd(m,a)$, since reduction from units modulo $m$ onto units modulo $d$ has equal fibers. A zero outer index gives average $(n+1)^2$. Otherwise the lower bound is $n+1$. Counting the two possibilities proves the formula. Vanishing at any primitive root would force all its Galois conjugates to vanish, contradicting the positive average.

## Reduction to a shorter square

Write $T_m(n)=T_m(F_{n,2})$. The case $m=1$ is immediate. If $n=tm+r$, $0\le r<m$, complete rows and columns contribute $m(t^2+2t)$ in addition to $T_m(r)$. Also

$$T_m(r)-(r+1)=T_m(m-1-r)-(m-r).$$

To see this before taking the trace, subtract the upper rows and columns from the complete square of residues. Each deleted nonzero row or column sums to zero over a full set. The doubly deleted corner is restored and reflection of both indices preserves their product modulo $m$. The remaining zero row and column in the shorter square account for the difference. It suffices to prove the strict inequality for $1\le n\le(m-1)/2$. The endpoint $n=0$ gives 1 and hence $n=m-1$ gives $m$. Adding any positive number of complete periods gives strict inequality.

## Two complementary estimates

Let $g_m(t)=T_m(X^t)$. By the Chinese remainder theorem $g_m$ is multiplicative in the order. The elementary Ramanujan sum at $p^a$ equals $0,-1/(p-1),1$ when $v_p(t)$ is respectively below $a-1$, equal to $a-1$, or at least $a$. This follows by subtracting the sum over multiples of $p$ from the complete geometric sum.

Define two multiplicative functions of the modulus by

$$V(p^a)=\frac{1+2a(1-1/p)}{p^a},\qquad L(p^a)=2a+1+\frac{4a}{p-1}.$$

For every reduced square the following lower bounds hold:

$$T_m(n)\ge2n+1-n^2V(m),\qquad T_m(n)\ge2n-\frac{n^2}{m}+\frac34-\frac{L(m)}4.$$

For the first bound, the zero row and column contribute $2n+1$. On positive indices, $|g_{p^a}(ij)|$ is the nonnegative combination of the indicators of $p^{a-1}\mid ij$ and $p^a\mid ij$ with weights $1/(p-1)$ and $(p-2)/(p-1)$. For any $d$, the number of positive pairs $i,j\le n$ with $d\mid ij$ is at most

$$\frac nd\sum_{i\le n}\gcd(i,d)\ \le\ \frac{n^2}{d}\sum_{e\mid d}\frac{\varphi(e)}e.$$

The first inequality counts $j$ at fixed $i$. The second expands $\gcd(i,d)$ using the totient divisor identity. This upper bound after division by $n^2$ is multiplicative in $d$. Substituting it into the nonnegative indicator expansion gives exactly $V(m)$.

For the second bound write $g_m(ij)=\sum_{d,e\mid m}K_{de}\mathbf1_{d\mid i}\mathbf1_{e\mid j}$. The coefficient matrix is symmetric. At a prime power, the indicator of $v_p(i)+v_p(j)\ge b$ has coefficients $+1$ on the $b+1$ pairs of exponents summing to $b$ and $-1$ on the $b$ positive pairs summing to $b+1$. For $b=0$ the only coefficient is the constant 1. Combining the thresholds $a$ and $a-1$ with coefficients $p/(p-1)$ and $-1/(p-1)$ gives an absolute coefficient sum at most $L(p^a)$. Multiplication over primes yields $\sum_{d,e}|K_{de}|\le L(m)$.

Putting the second coordinate equal to zero gives $\sum_eK_{de}=\mathbf1_{d=1}$. Averaging that coordinate uniformly over all residues gives $\sum_eK_{de}/e=\mathbf1_{d=m}$ by geometric orthogonality. Both comparisons use uniqueness of divisor-indicator coefficients, equivalently triangular inversion on the divisor lattice. Let $\epsilon_d=1-\{n/d\}$, so that the count of multiples of $d$ in $[0,n]$ is $n/d+\epsilon_d$. The row identities and $n<m$ give

$$T_m(n)=2n-n^2/m+\epsilon^\intercal K\epsilon.$$

Writing $\epsilon=\tfrac12\mathbf1+\delta$, we have $|\delta_d|\le1/2$ and $\epsilon_1=1$. The row sums give $\epsilon^\intercal K\epsilon=3/4+\delta^\intercal K\delta\ge3/4-L(m)/4$, as required.

## Finite proof of the strict bound

The first estimate suffices when $nV(m)<1$. The second suffices when $4n(m-n)>m(L(m)+1)$. If $(L+1)V\le2$, these cover every reduced $n$: once $nV\ge1$ we have $2n\ge L+1$ and $m-n>m/2$. Consequently an exceptional modulus must satisfy $W=LV>3/2$, because $L\ge3$ for $m>1$.

Here are finite limits and details for reproducing the remaining check. The local factor is

$$W(p^a)=(1+2a+4a/(p-1))(1+2a-2a/p)/p^a.$$

The ratio of successive values is less than $(1+1/a)^2/p$. Thus its maximum for $p\ge5$ occurs at $a=1$, and only $a\le3$ need be examined for the maxima at 2 and 3. For $p\ge11$, already $W(p)<1$. The product of the four factors $\max(1,\max_a W(p^a))$ for $p=2,3,5,7$ is less than 113. Any $p\ge1100$ has $113W(p)<3/2$. For $a\ge21$, $113(1+6a)(1+2a)/2^a<3/2$ and this upper bound decreases. These estimates give an unconditional finite list of candidate prime powers.

`generate-strong.py` constructs all products recursively with exact fractions. It drops a branch only when the current product multiplied by all possible remaining factors exceeding 1 cannot reach $3/2$. It also uses the decreasing bound $3(3+4/(p-1))/p$ to stop the prime loop beyond 7, and the decreasing exponent ratio above. For each surviving modulus it finds the residual integer interval by binary search on $4n(m-n)$ for $n<m/2$. It includes the rounded-down lower endpoint conservatively. This gives **20,285 moduli and 67,793,218 pairs**. The largest modulus is 13,385,572,200 and the largest $n$ checked is 414,372.

Two exact replays cover all these pairs. The C++ replay evaluates each pair directly using the unnormalized integral trace. On adding row and column $n$ it adds twice their row sum and subtracts the common diagonal. The row at index $n$ has reduced order $d=m/\gcd(m,n)$, and its sums are computed from $c_d(j)=\sum_{s\mid(d,j)}s\mu(d/s)$. Each computed excess over $(n+1)\varphi(m)$ was positive.

The independent Python replay computes the trace at selected endpoints by grouping one coordinate according to its gcd with $m$. It certifies whole intervals by the following uniform first-difference bound. For $d>1$ the normalized primitive average of $\sum_{j=0}^n X^j$ has absolute value at most $(1+R(d))/2$, where $R(d)=\prod_{p\mid d}(p+1)/(p-1)$. Expand $c_d$ as above. The linear part cancels since $\sum_{s\mid d}\mu(d/s)=0$, and centering the remainders at $1/2$ gives the bound because $\sum_{s\mid d}s|\mu(d/s)|/\varphi(d)=R(d)$. While $0<n<m$ the reduced row order is greater than one. The diagonal has normalized absolute value at most one. Hence the normalized excess $T_m(n)-(n+1)$ changes by at most $R(m)+3$ per step. The certificate stores the exact positive excess at each sampled endpoint and the furthest integer it covers. The 193,529 sampled intervals cover every residual integer. A separate exact enumeration also reproduced all 20,285 modulus intervals. Both trace checks and both enumerations use integer or rational arithmetic throughout.

## Unequal sides and decreasing weights

The same strict trace argument extends to rectangles of different sizes. For $G_{a,b}(X)=\sum_{0\le i\le a,0\le j\le b}X^{ij}$ we obtain $T_m(G_{a,b})\ge\min(a,b)+1$. Consequently **every product-exponent box of every dimension $k\ge2$**, with independent nonnegative integer side lengths, is free from cyclotomic factors. Positive rational sums of such polynomials also have this property. In particular it holds for products of coordinate weights when each weight sequence is nonnegative, rational, decreasing and nonzero: write it as a nonnegative combination of initial-segment indicators using successive differences. The positive trace persists under these combinations.

For clarity, subtract $\min(a,b)+1$ from the rectangular trace. Removing complete periods only increases the available excess: if the lengths minus one are $qm+r,sm+t$, the extra trace is $m(qs+q+s)$ and the minimum increases by at most $m\max(q,s)$. Reflecting both residual sides simultaneously preserves the excess, by the doubly deleted corner argument. After interchanging coordinates we may take $a\le b$ and $a+b\le m-1$. The case $a=0$ is immediate. The two lower bounds from the divisor kernel become $a+b+1-abV$ and $a+b-ab/m+3/4-L/4$. Thus $aV<1$ or $4b(m-a)>m(L+1)$ proves strictness. Unless the equal-sided pair $(a,a)$ is already among the candidate intervals, one of these tests applies even at $b=a$ and covers the whole row. Otherwise the only additional $b$ are at most $m(L+1)/(4(m-a))$.

The finite rectangular check uses the same 20,285 moduli. It divides the residual region into rectangles, computes the exact trace at each center by grouping the first coordinate by its gcd, and covers the other points by a first-difference bound. Increasing either coordinate by one changes the normalized trace by at most $(R(m)+1)/2$ since only one row is added and the reduced order is greater than one. The change in the excess over the minimum is at most $(R(m)+3)/2$. The C++ recursion regards a box as covered only if the positive excess at its center strictly exceeds this bound times the largest Manhattan distance in the box, or if the divisor bound or the domain inequalities cover it. Exactly 979,138 center evaluations covered the residual rectangles. Fixing the last $k-2$ indices in a general box now gives the conclusion just as for equal sides.

## A direct two-index argument for rectangles

There is a shorter proof of cyclotomic exclusion for the rectangular polynomial $\sum_{0\le i\le A,\,0\le j\le B}X^{ij}$ with arbitrary nonnegative side lengths. Put $\theta=2\pi/m$ for $m\ge3$. Full periods contribute zero to the imaginary part. Replacing a side residue $t$ by $m-1-t$ also preserves the imaginary part, since complementation and the sign change of sine cancel. Reduce the two side residues independently in this way to $a,b\le(m-1)/2$. If both are positive, then $\sum_{i=1}^a\sum_{j=1}^b\sin(ij\theta)>0$.

More generally this positivity holds whenever $0<\theta<\pi$ and both $a\theta,b\theta\le\pi$. For $ab\theta\le\pi$ all summands are nonnegative and the first is positive. Otherwise $b\ge2$. The finite sine sum identity gives, with $C(x,t)=\cot(x/2)(1-\cos t)$,

$$4\sum_{i=1}^a\sum_{j=1}^b\sin(ij\theta)=2\sum_{i=1}^a C(i\theta,bi\theta)+C(b\theta,ab\theta)+\sin(ab\theta).$$

All $C$ terms are nonnegative. Let $i=\lceil\pi/(2b\theta)\rceil$. Then $1\le i\le a$ and $\pi/2\le ib\theta\le3\pi/2$. Also $i\theta\le\pi/2$: for $i=1$ use $b\ge2$, and otherwise use $i\le2(i-1)$ and $(i-1)b\theta<\pi/2$. Thus the indicated $C$ is at least one, whereas the final sine is at least $-1$. This proves strict positivity. Lean checks the full real-angle positivity theorem, both residue reflections and the boundary geometric sums.

If a reduced side vanishes, its original number of indices is a multiple of $m$ or one more than a multiple. Complete blocks give nonnegative real geometric sums, and the zero index on the opposite side gives a strictly positive contribution. A singleton residual zero row also contributes positively. This argument covers $m=2$, and $m=1$ follows by substitution. Since a cyclotomic factor vanishes at the canonical primitive root, this settles rectangles of every size as well.

The formal endpoint `ErdosPolynomial.no_cyclotomic_factor` is the unconditional assertion over $\mathbb Q$ that $\Phi_m$ does not divide the rectangular polynomial for any $a,b$ and any $m>0$. Its proof checks the actual polynomial evaluation, including orders 1 and 2. The general $k$ result uses the written primitive-average proof and the integer certificates in the attachment. All five audited Lean declarations use only `propext`, `Classical.choice` and `Quot.sound`.
