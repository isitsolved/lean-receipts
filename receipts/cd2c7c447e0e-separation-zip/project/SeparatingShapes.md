# A single row separates mixed signs, and two rows always suffice

Local addendum to [iis:2612.01492, Corollary 2](https://isitsolved.com/journal/2dc210bae5ca), 15 December 2026.

## Result

Let $N\ge1$, $0\le m\le N$, $j\in\{m,N-m\}$, $d=\gcd(N,m)$ and $T_a=\binom a2$. Use standard Young tableaux in English order with an arbitrary subset of negative labels. A position $i<N$ contributes $i$ to $M$ if the next label lies in a lower row and is positive, or if it does not lie in a lower row and $i$ is negative. Write $F_\lambda(m,r)$ for the number of such tableaux of shape $\lambda$ with $m$ negative labels and $M\equiv r\bmod N$. Set $R=r-T_m$, $S=s-T_j$.

**Theorem.** The following conditions are equivalent.

1. $\gcd(d,R)=\gcd(d,S)$.
2. $F_\lambda(m,r)=F_\lambda(j,s)$ for every shape of size $N$.
3. The same holds for all shapes having at most two rows.

For $0<m<N$ it suffices to test just $(N)$. If the keys differ, let $h$ be the least divisor of $d$ dividing exactly one of $R,S$. Put $\epsilon=1$ if $h\mid R$ and $-1$ otherwise. Then

* for mixed signs the sign of the difference on $(N)$ equals $\epsilon$,
* for $m=0,N$ and $h<N$, the difference on $(N-h,h)$ is exactly $\epsilon$,
* for $m=0,N$ and $h=N$ the difference on $(N)$ is exactly $\epsilon$.

Thus in the homogeneous case the row and the shapes indexed by proper prime powers $h\mid N$ suffice. For example $N=4,m=j=0,r=2,s=1$ gives two empty row fibers but a difference of one on $(2,2)$. The theorem compares whole profiles. Coincidences at a single prescribed non-row shape are allowed.

## 1. A strict order for subset counts

Let $B_t(U)$ count $t$-subsets of $\{0,\ldots,N-1\}$ with sum congruent to $U+T_t$. For the Ramanujan sum $c_v(U)=\sum_{w\mid\gcd(v,U)}w\mu(v/w)$ we have
$$
N B_t(U)=\sum_{v\mid\gcd(N,t)} c_v(U)\binom{N/v}{t/v}. \tag{1}
$$
Indeed, for a character $\zeta$ of order $v$ the generating product for subsets is $(1-(-z)^v)^{N/v}$. Its coefficient vanishes unless $v\mid t$, in which case it is $\zeta^{T_t}\binom{N/v}{t/v}$. This follows by checking odd and even $v$ separately. Fourier inversion gives (1), since summing primitive $v$th roots to power $-U$ gives $c_v(U)$ by Möbius inversion. See also [Dougherty-Bliss and Elizalde, §§4–5](https://arxiv.org/html/2603.15830v1).

Now fix $0<t<N$, write $d=\gcd(N,t)$ and suppose the two keys differ. For $v\mid d$, the difference $c_v(R)-c_v(S)$ is zero below $h$ and equals $\epsilon h$ at $h$ by the divisor formula. The integer $h$ must be a prime power, since otherwise its proper prime-power factors would already determine divisibility by $h$. At every $v$ the absolute difference is at most $v$. Indeed $c_v(U)=\mu(f)\varphi(v)/\varphi(f)$ for $f=v/\gcd(v,U)$, by prime-power factorization. For $v>1$ and least prime $p\mid v$ the range lies in $[-\varphi(v)/(p-1),\varphi(v)]$, of width at most $v$.

Put $a=t/d$, $b=(N-t)/d$, $X_i=\binom{(a+b)i}{ai}$ for positive $i$. We claim
$$
\sum_{i=1}^{L-1}\frac{X_i}{i}<\frac{X_L}{L} \qquad (L\ge1). \tag{2}
$$
First $X_{i+1}\ge3X_i$. Increasing either multiplicity never decreases a binomial count. Increasing both $x=ai,y=bi$ by one multiplies it by
$$
\frac{(x+y+2)(x+y+1)}{(x+1)(y+1)}\ge3
$$
because the cross-multiplied difference is $(x-y)^2+xy-1\ge0$. This gives (2) for $L=1,2$. From $L\ge2$ to $L+1$, the new sum is less than $2X_L/L\le3X_L/(L+1)\le X_{L+1}/(L+1)$.

Taking $L=d/h$ and reindexing $v=d/i$, all terms with $v>h$ in the difference of (1) together have absolute value at most
$$
d\sum_{i=1}^{L-1} X_i/i < h X_L.
$$
The term at $h$ has exactly that latter magnitude. This proves the claimed strict order for $B_t$. It gives exactly $\tau(d)$ distinct counts, ordered lexicographically by divisibility bits at increasing prime powers dividing $d$, with 1 higher than 0. For a row $M$ is the sum of the negative positions modulo $N$. Also $B_j(S)=B_m(S)$ by binomial symmetry in (1). This proves the mixed case of separation.

## 2. Homogeneous signs

Let $G_i(U)$ count ordinary standard tableaux of shape $(N-i,i)$ and major index $U\bmod N$, including the row for $i=0$. For $0\le t\le N/2$,
$$
\sum_{i=0}^t G_i(U)=B_t(U). \tag{3}
$$
To see this, take binary words with $t$ larger letters. Row insertion gives one semistandard insertion tableau of the given content for each such shape (the bottom row consists of larger letters and the top row is forced). The recording tableau carries the descents. By Foata's equidistribution the major index counts equal inversion counts at this content. The positions of the smaller letters, indexed from zero, have sum equal to the inversion number plus $T_{N-t}$. Now apply $B_{N-t}=B_t$. These are the ordinary specializations of the word correspondences in [the main paper, §§3–5](https://isitsolved.com/journal/2dc210bae5ca).

For all negatives $M=T_N-\mathrm{maj}$, and for all positives $M=\mathrm{maj}$. Formulae (1) and (3) give $G_i(-U)=G_i(U)$, so after shifting we compare $G_i(R)$ and $G_i(S)$ in either case. If $h<N$ then $2\le h\le N/2$. In (1) for $t=h$ the difference comes only from $v=h$, giving $\epsilon h\binom{N/h}{1}/N=\epsilon$. For $t=h-1$ it is zero since all relevant divisors are smaller. Subtraction in (3) proves the stated witness. If $h=N$, exactly one shifted residue vanishes modulo $N$, which the row detects. This finishes (3) ⇒ (1) in the theorem. The forward implication (1) ⇒ (2) there is the explicit bijection of Corollary 2 of the main paper, and (2) ⇒ (3) is immediate.

## 3. Scope and provenance

The original motivation is [Armon and Swanson, Problem 7.2](https://arxiv.org/html/2411.04302#S7.Thmthm2). The affine correspondence and sufficiency are already in iis:2612.01492. Equation (1), Fourier filtering, RSK and equidistribution are prior tools. Related work includes [Pfannerer's cyclic sieving construction](https://arxiv.org/abs/2603.16598). Searches on 15 December 2026 for signed tableau residue equality, order of fixed-size subset counts in cyclic groups, Ramanujan sums, gcd classes and necklace co-periods did not reveal the strict ordering or the separating-shape statement in this form. This is a limited search. No priority claim is required for the proof.

The Lean file checks the binomial growth estimate and the noncancellation argument for arbitrary signed coefficients subject to the given bounds. To apply its theorem separate, take $k=L-1$, set $c(i)=-\epsilon(c_{d/i}(R)-c_{d/i}(S))$ on divisors of $d$ and zero otherwise. The resulting partial sum is $-\epsilon N(B_t(R)-B_t(S))$. Fourier inversion, the coefficient bounds, the combinatorial correspondences and their specialization are proved in this text. The executable checks are independent of Lean.
