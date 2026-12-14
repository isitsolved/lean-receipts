# Irreducibility of $x(x^2+1)^m+p^k$ for bounded prime-to-$p$ parts of the gcd

**Research note · 13 December 2026 · Partial solution of Bhattacharjee's Conjecture 9.1**

Let $p\equiv3\pmod{4}$ be prime and $m,k$ positive integers. Write $g=\gcd(m,k)=Pb$, where $P$ is the largest power of $p$ dividing $g$, including $1$. Thus $p\nmid b$. We study the polynomial

$$F(x)=x(x^2+1)^m+p^k.$$

> **Theorem 1.** If $b\le 4$, then $F$ is irreducible over $\mathbb Q$. This includes every case with $\gcd(m,k)=2$, as well as every $g=p^a,2p^a,3p^a$ or $4p^a$ with $a\ge0$.

> **Theorem 2.** For each fixed $b$, there is an effectively computable finite set containing all exceptional triples $(p,m,k)$. Among $1\le m,k\le X$, at most $O(X\log^2(2X))$ pairs can fail for even one prime. Sections 10–11 bound $m$ explicitly in terms of $b$.

The proof of Theorem 2 needs no finite checks. Theorem 1 combines local irreducibility, two estimates on traces, and a finite congruence certificate. Section 9 gives a separate, smaller check for $g=2$. The case of unbounded $b$ remains open in this note.

## 1. The trinomial and its roots

Set $e=m/g$, $h=k/g$, $L=2b$, $E=eP$, $H=hP$, $q=p^H$, $N=LE=2m$ and $R=q^{1/E}$. Then $q^L=p^{2k}$ and $R=p^{h/e}$. For any root $\alpha$ of $F$ set $\beta=1+\alpha^2$. The equations

$$f(\beta)=0,\qquad f(X)=X^{N+1}-X^N-q^L,\qquad \alpha=-p^k/\beta^m$$

give inverse maps on the two root sets, preserving root fields. The polynomials have equal degree, so it suffices to prove irreducibility of $f$. Its only critical points are $0$ and $N/(N+1)$, neither a root. There is exactly one real root, in $(1,\infty)$, and every complex root has modulus greater than $1$ since $q^L>2$.

If $p^k>2^m$, all roots of $F$ have modulus greater than $1$. In a nontrivial monic integral factorization both constants would be divisible by $p$, contrary to $F'(0)=1$. We henceforth assume $R<2$ (equality is impossible). Then $E\ge2$, and every root of $f$ has modulus less than $2$ by the equation $|\beta|^N|\beta-1|=R^N$. In particular, $f$ has no rational root.

---

## 2. Local factors indexed by roots of unity

Use $v(p)=1$ on the algebraic closure of the $p$-adic field. Modulo $p$ the trinomial is $X^N(X-1)$. There is one simple lift of $1$. Every other root $\beta$ has positive valuation $\tau=h/e=H/E$.

Let $K$ be an unramified extension of $\mathbb Q_p$ containing all $L$ roots $\zeta$ of $\zeta^L=-1$. We may enlarge $K$ by any finite unramified extension below. Since $p\nmid L$, the binomial series

$$B(X)=(1-X)^{-1/L}$$

has $p$-integral coefficients and converges at every root of positive valuation. Such a root satisfies exactly one of the equations

$$\beta^E=\zeta q B(\beta),\qquad \zeta^L=-1. \tag{1}$$

Indeed the $L$-th power of the ratio $\beta^E/(qB(\beta))$ is $-1$. We use the formal Weierstrass preparation theorem over the complete local ring $\mathcal O_K[[V]]$ to write

$$X^E-V B(X)=W(X,V)U(X,V),\qquad W(X,0)=X^E,\quad U(X,0)=1. \tag{2}$$

Here $W$ is monic of degree $E$ in $X$ and $U$ is a unit. Reducing modulo $V$ gives the stated specializations by uniqueness. Put $W_\zeta(X)=W(X,\zeta q)$. Its reduction is $X^E$, so all its roots have positive valuation. The unit stays nonzero there. Consequently these polynomials account for exactly the $N$ roots in question, without overlap.

### Local irreducibility

**Lemma 3.** Each $W_\zeta$ is irreducible over $K$, including after any finite unramified extension.

For $P=1$ the denominator of $v(\beta)=h/e$ gives degree at least $e=E$. For $P>1$ a valuation argument must also account for the shared factor $P$ of $E$ and $H$. The next section proves the two cases separately.

We will repeatedly use the following elementary observation. Over a local field normalized to have value group $\mathbb Z$, an element whose valuation in lowest terms has denominator $D$ generates an extension of ramification index divisible by $D$. By the local degree formula its degree is divisible by $D$ as well.

For the second case, after choosing a root $T$ of valuation $\tau$ with $T^E=p^H$, write $\beta=\eta T(1+\delta)$ where $v(\delta)>0$ and $\eta$ is the unique root of unity of order prime to $p$ lifting the residue of $\beta/T$. Then $\eta^E=\zeta$ by (1) and uniqueness of these lifts.

---

## 3. Accounting for the wild ramification

**Case 1.** Suppose $P>1$ and $p\nmid h$. No extension by a root of $p$ is needed. For a root of (1), the element $w=\beta^e/(\xi p^h)-1$, where $\xi^P=\zeta$ is the unique such root of unity of order prime to $p$, lies in $K(\beta)$ and reduces to zero. We have

$$(1+w)^P=B(\beta),\qquad v(B(\beta)-1)=\tau<1.$$

Since $P$ is a power of $p$, all intermediate binomial coefficients vanish modulo $p$. It follows that $v(w)=h/(eP)$, a fraction in lowest terms. The degree is at least $eP$.

**Case 2.** Suppose $P>1$ and $p\mid h$. Now $p\nmid e$. Write $P=p^a$. Choose $c$ with $0\le c<a$ so $p^ch=P^j h_0$ with $p\nmid h_0$. Enlarge the unramified field to contain all possible $\eta$ from section 2. Adjoin $\pi$ satisfying $\pi^{ep^c}=p$, and call the resulting field $K'$. This Eisenstein extension has ramification index $ep^c$. Put $T=\pi^{p^ch}$. For each root choose $\eta$ so $\beta=\eta T(1+\delta)$ as above.

Taking the unique $e$-th root congruent to $1$ in $(1+\delta)^{eP}=B(\beta)$ and expanding gives

$$\delta^P=uT(1+\delta)+\epsilon,\qquad u=\eta/(eL),\qquad v(\epsilon)\ge\min(1,2\tau).$$

Indeed the mixed terms on the left have valuation at least $1$. The error has valuation strictly greater than $P\tau/(P-1)$, since $\tau\le\log 2/\log 3<2/3$ and $P\ge3$.

Let $b_i=\sum_{t=1}^i P^{-t}$, $b_0=0$. Choose units $u_0=1,u_1,\ldots,u_j$ in the unramified field with $u_i^P\equiv u u_{i-1}\pmod p$, possible by perfection of the residue field. For $i\le j$, put $d_i=\sum_{t=1}^i u_t T^{b_t}$ in $K'$ and $d_0=0$. These exponents give integral powers of $\pi$. Since $P b_i=1+b_{i-1}$, for $1\le i\le j$ we have $d_i^P\equiv uT(1+d_{i-1})\pmod p$.

Induction gives $v(\delta-d_i)=\tau b_{i+1}$ for $0\le i\le j$. The base follows from the equation for $\delta$. At each step the leading difference is $uT(\delta-d_{i-1})$, of valuation $\tau(1+b_i)<P\tau/(P-1)$. All errors, including mixed powers, have higher valuation.

In units of $v(\pi)$ the last value is $p^ch b_{j+1}$, of denominator exactly $P$. Therefore every irreducible factor over $K'$ has degree divisible by $P$. Over $K$ its parent factor also has degree divisible by $e$ from $v(\beta)=h/e$. As $\gcd(e,P)=1$, that degree is at least $eP$. This completes the proof.

---

## 4. A trace congruence and a finite reduction

Suppose $f$ factors over the rationals. By Gauss's lemma write $f=AC$ with both factors monic integral, nonconstant, and $A$ missing the simple lift of $1$. Lemma 3 gives

$$A=\prod_{\zeta\in S}W_\zeta,\qquad d=\deg A=rE,\qquad r=|S|.$$

The set $S$ is closed under $\zeta\mapsto\zeta^p$. It is nonempty and proper, since otherwise $C$ is linear. Its cardinality is even since every orbit has even length (each root has order divisible by $4$). This already proves the case $b=1$.

From the constant terms and their valuations, $|A(0)|=q^r$. There is only one real root of $f$, so the even degree factor $A$ has no real roots. Hence $a=A(0)=q^r$ and $A(1)>0$. As $A(1)$ divides $-q^L$ and is congruent to $1$ modulo $p$, we obtain $A(1)=1$.

### The two traces

Let $s$ and $t$ be the sums of the roots of $A$ and their reciprocals, respectively. Equation (2) gives, coefficient by coefficient below degree $E$,

$$W_\zeta(X)/W_\zeta(0)\equiv B(X)\pmod{(q,X^E)}.$$

Indeed, modulo $X^E$ the ratio equals $B(X)U(0,\zeta q)/U(X,\zeta q)$, and the two units reduce to $1$ modulo $q$. Also $W_\zeta\equiv X^E\pmod q$. Thus $s\equiv0\pmod q$, and $-t=A'(0)/a\equiv r/L\pmod q$ since $E\ge2$. These congruences start in the local ring. The only possible denominator of $t$ is a power of $p$, so local integrality implies ordinary integrality. In particular,

$$D=s-t\in\mathbb Z,\qquad LD\equiv r\pmod q. \tag{3}$$

For $1<u<2$, $u-u^{-1}\le3\log u/(2\log2)$ by monotonicity of $\sinh(x)/x$. Taking real parts root by root gives $|D|\le(3r/2)\log_2 q$. The full polynomial has trace $1$ and reciprocal trace $0$, so $|1-D|\le(3(L-r)/2)\log_2 q$ as well. Since $LD-r$ is a nonzero multiple of $q$,

$$q\le\min(r,L-r)\big(1+(3L/2)\log_2 q\big). \tag{4}$$

For fixed $L$ this bounds $q$ effectively. Section 5 sharpens the bound for small $L$.

---

## 5. Finiteness for every fixed $b$

Write $A^*(X)=X^d A(1/X)$ and form the analytic function

$$J(X)=A^*(X)/(A(X)/a)=\sum_{n\ge0} j_n X^n.$$

All zeros of $A$ are outside the closed unit disk. On the unit circle $|J|=a$, by complex conjugation. Parseval therefore gives $\sum_{n\ge0}|j_n|^2=q^{2r}$. By section 4, $A^*\equiv1\pmod q$ and $A(X)/a\equiv(1-X)^{-r/L}\pmod{(q,X^E)}$. The coefficients of $J$ lie in $\mathbb Z[1/p]$. Below degree $E$ they are also $p$-integral, so

$$j_n\in\mathbb Z,\qquad j_n\equiv[X^n](1-X)^{r/L}\pmod p\quad(0\le n<E).$$

The power series on the right cannot be a polynomial modulo $p$. If it were a polynomial $V$, the identity $V^L=(1-X)^r$ would force $L$ to divide $r$. Thus infinitely many of its coefficients are nonzero. Locate the $(q^{2r}+1)$-st nonzero coefficient, counting the constant term. Its index is an upper bound for $E$, since otherwise Parseval would be violated. This is an effective procedure, with coefficients computable by the binomial recurrence over the rationals.

Combining this with (4) proves the finiteness claim in Theorem 2. Indeed $q$ determines $p,H$, and $m=bE$, $k=bH$. The argument requires no numerical test of the conjecture.

### Density consequence

For $L\ge4$, (4) gives $q<L^5$ by elementary comparison (see section 11). Thus $H<5\log(L)/\log3$. Since $k=bH$ and $m=bE$, counting all $b\le X$ gives at most

$$\sum_{b\le X} (X/b) 5\log(2b)/\log3=O(X\log^2(2X))$$

possible exceptional pairs, even when the prime can depend on the pair. This has density zero in squares. The estimate counts each $H$ only once regardless of how many primes might work.

### The uniform bound needed below

For $L\le8$ and $r=L/2$, (3) implies $2D\equiv1\pmod q$ because $p\nmid L$. Hence $q\le1+3r\log_2 q$. For $r\ne L/2$, evenness gives $\min(r,L-r)=2$. Using $1-D$ if needed, (3) gives $q\le L/2+ (3L/2)\log_2 q$ after dividing by $2$. Both bounds imply $q<81$ by evaluating at $81$ and comparing derivatives.

---

## 6. A uniform upper bound on $E$

We now assume $L\le8$. Two estimates will show $E<4096$. In all logarithms without an indicated base we use the natural logarithm.

### Reversing one factor on a larger circle

Scale $f$ to $R X^{N+1}-X^N-1=f(RX)/q^L$. Its factor $A(RX)/a$ has constant and leading coefficients $1$. Replace just this factor by its reversal. This preserves the absolute value on the unit circle, hence the sum of squares of all coefficients. The endpoints remain $-1,R$. The coefficients at degrees $1,N$ become $Y/R$ and $-1+Y$, with $Y=s-R^2t$. Indeed the terms next to the endpoints of $A(RX)/a$ are $-Rt$ and $-s/R$, and the replacement exchanges them. We conclude that

$$Y^2/R^2+(Y-1)^2\le1,\qquad 0\le Y\le 1+(R^2-1)/(R^2+1). \tag{5}$$

### A bound from the discriminant

Put $z_i=1/\beta_i$ for the $d$ roots of $A$, and $\rho^2=1-1/d$. By the nonzero integer discriminant of $A$,

$$\prod_{i<j}|z_i-z_j|^2\ge a^{-2(d-1)}.$$

Expanding $-\log|1-w|$ in a series yields

$$\rho^2 t^2\le\sum_{n\ge1}\rho^{2n}|\sum_i z_i^n|^2/n=-\sum_{i,j}\log|1-\rho^2z_i\overline{z_j}|.$$

Each diagonal term is at most $\log d$. Off the diagonal use $|1-u\overline v|\ge|u-v|$ for points of the unit disk, with $u=\rho z_i$ and $v=\rho z_j$. Since $-d(d-1)\log\rho\le d/2$, this gives

$$t^2\le d(\log d+1/2+2\log a)/(1-1/d). \tag{6}$$

The same bound holds using $C$ in place of $A$, with $t$ replaced by $-t$, degree $(L-r)E+1$ and absolute constant $q^{L-r}$. Choose the factor corresponding to the smaller of $r,L-r$. Its degree is at most $4E+1$ and its absolute constant at most $q^4$.

---

## 7. The cutoff and a logarithmic obstruction

Let $\Delta$ be the distance from $D$ to $[0,1]$. By (3), reducing the fraction $r/L$ gives a congruence with denominator at most $4$. For $q\ge7$ we have $\Delta\ge(q-3)/4$. In fact if $vD-u$ is a nonzero multiple of $q$ with $1\le u<v\le4$, then $q\le v\Delta+\max(u,v-u)$. When $q=3$, $L=6$ is excluded. For $L=8$ the orbits of multiplication by $3$ on odd residues modulo $16$ have size $4$, so $r=4$. For $L=4$ we have $r=2$. Both give $2D\equiv1\pmod3$, hence $\Delta\ge1$.

Suppose $E\ge4096$. Then $R^2-1\le2.1\log q/E$ by the exponential series. From (5),

$$|t|\ge\Delta/(R^2-1)-1/2>0.24 E.$$

Here $(q-3)/\log q$ increases for $q\ge7$, and $1/(2.1\log 7)>0.244$. But (6) gives $t^2\le4.01E(\log(4E+1)+1/2+8\log81)<(0.24E)^2$. The last comparison holds at $4096$ and the ratio to $E^2$ decreases thereafter. This proves the cutoff.

### The remaining finite test

For $j\ge1$ set $T_j=\sum_{\zeta\in S}\zeta^j$ and

$$C_j=[X^{Ej-1}](1-X)^{-1-j/L}=\prod_{n=1}^{Ej-1}(Ln+j)/(Ln).$$

A necessary condition for a factor is the following identity in the local field,

$$0=-\log A(1)=\sum_{j\ge1} T_j q^j C_j/j. \tag{7}$$

To prove it formally, substitute $V=w^E$ in (2). In characteristic zero the unique formal series $x(w)$ with $x=w(1-x)^{-1/(LE)}$ gives the $E$ roots $x(\omega w)$, $\omega^E=1$. Apply Lagrange inversion to $-\log(1-x(w))$. Summing over $\omega$ keeps exactly the terms of degree $Ej$ and multiplies their coefficients by $E$. This gives $-\log W(1,V)=\sum_{j\ge1} V^j C_j/j$. Since $C_j$ is $p$-integral, specialization at $V=\zeta q$ converges and agrees with the local logarithm by (2). This step does not require the individual series $x(w)$ to converge there. Multiply the factors using $A(1)=1$ to get (7).

---

## 8. Reproducible certificate for Theorem 1

The program verify5837.py uses only Python integer arithmetic. It checks the following superset of the cases required by the proof.

- $L=4,6,8$ and $q=p^H<81$ with $p\equiv3\pmod4$ and $p\nmid L$.
- Every $2\le E\le4095$, even if it violates other parameter restrictions.
- Every nonempty proper union of Frobenius orbits on the $L$ roots of $-1$.

For each choice, reduce (7) modulo $p^M$, taking $M=22$ for $p=3$ and $M=14$ otherwise. Terms with $Hj-v_p(j)\ge M$ vanish. In particular it suffices to examine $1\le j\le2M$, since $v_p(j)\le j/2$. In the product for $C_j$ the algorithm separates powers of $p$ from units before any division. This maintains the correct unit part even through zero residues.

### Computing all orbit sums

The code supplies a monic polynomial $G$ for each pair $(L,p)$ and works in $(\mathbb Z/p^M\mathbb Z)[t]/G(t)$. It constructs $z$ by powering $t$, then verifies $z^L=-1$ and, for $L=6$, $z^4-z^2+1=0$. For $L=4,8$ the former is already the cyclotomic equation. The odd powers $z^i$ label the roots. Multiplication by $p$ permutes the labels. The program checks that every orbit sum of $j$-th powers is scalar.

To see why these checks suffice, lift any root of the monic integral polynomial $G$ in a finite extension of the local field and evaluate there modulo $p^M$. The reduction of $z$ has order $2L$ as $p\nmid2L$. Hensel lifting gives a primitive root of unity agreeing with $z$ to precision $p^M$. Its powers give all the required labels, in some order. Every possible union is tested. No assertion about the irreducibility of the supplied $G$ is needed.

| $L$ | Values of $q$ | Congruences | Zero residues |
| :-- | --: | --: | --: |
| 4 | 15 | 122,820 | 0 |
| 6 | 12 | 294,768 | 0 |
| 8 | 15 | 466,716 | 0 |

The 884,304 nonzero residues contradict (7) for every surviving choice. Together with the one-orbit case $L=2$, this completes the computer-assisted proof of Theorem 1.

---

## 9. A smaller certificate for $\gcd(m,k)=2$

In this case $P=1$, $L=4$, $r=2$, $E=e$ and $H=h$. By [1, Corollary 7.4(c)] only even $e$ remain. Thus $h$ is odd. The bound $q\le1+6\log_2 q$ from section 5 gives $q<31$. The only possibilities are $3,7,11,19,23,27$.

Here $\Delta\ge(q-1)/2$. If $e\ge128$, then $R^2-1\le2.1\log q/e$ for $q\le27$. Formula (5) gives $|t|\ge e(q-1)/(4.2\log q)-1/2$, which exceeds $0.42e$ for $q=3$ and $0.70e$ for $q\ge7$. Both contradict (6) with $d=2e$, $a=q^2$. Indeed at $128$ substitute $q=3$ and $q=27$, respectively, in the upper bound for $t^2/e^2$. Both upper bounds decrease with $e$.

### The six tests in Check5837.lean

Let $\epsilon=1$ for $p\equiv7\pmod8$ and $\epsilon=-1$ otherwise. A Frobenius pair has product $\epsilon$ and sum $z$ with $z^2=2\epsilon$. Its traces satisfy $T_0=2$, $T_1=z$, $T_{j+2}=zT_{j+1}-\epsilon T_j$. In each line below a putative factor requires the displayed expression to vanish.

- For $q=p\ge7$, reduce (7) modulo $p^4$ and divide by $pz/3$. This gives $3C_1-\epsilon p^2 C_3\equiv0\pmod{p^3}$.
- For $q=27$, use (7) modulo $3^7$ and divide by $27z$. This gives $C_1\equiv0\pmod{81}$. Here $3\nmid e$.
- For $q=3$, use (7) modulo $3^8$, divide by $3$ and multiply by $70$. With $z\equiv\pm508\pmod{2187}$ and $C_4=4e$, this gives

$$z(70C_1+210C_3-1134C_5-7290C_7+51030C_9)-3780e\equiv0\pmod{2187}.$$

For each $j$, multiplying the coefficient of degree $n$ by $8^n$ gives an integer. Its denominator before scaling is a power of $2$ by integrality at every odd prime, and its $2$-exponent is at most $2n+v_2(n!)\le3n$. The recurrence in the Lean file therefore uses exact divisions. A common power of $8$ clears the displayed congruences. Lean checks that none can hold for the relevant even $e<128$. The reduction to these tests is a written argument.

---

## 10. An explicit bound for arbitrary $b$

The power-series cutoff in section 5 can be large. A quantitative estimate follows by retaining the main term in the difference of traces. With $L\ge4$, every possible exception satisfies

$$E<2^{24} L^2 (\log(2L))^3. \tag{8}$$

Choose $B$ to be $A$ or $C$ as at the end of section 6. In this section only, use $d$, $z_i$, $s$, $t$, $D$ for that factor. Set $u=\min(r,L-r)$, $\ell=\log q$ and $M=\log(2Nq)$. We have $d=uE$ or $uE+1$, $\log|B(0)|=u\ell$, and $D$ is an integer. Therefore

$$|(N+1)D-d|\ge\min(d,N+1-d)\ge uE.$$

Set $\lambda_i=\log|\beta_i|$ and $x_i=\operatorname{Re}(z_i)$ with $z_i=1/\beta_i$. The trinomial equation and $1<|\beta_i|<2$ imply

$$(N+1)\lambda_i=L\ell-\log|1-z_i|,\qquad N\lambda_i\ge L\ell-\log3>1.$$

Hence $1-|z_i|>1/(2N)$ and $(N+1)\lambda_i\le LM$. We also have $\sum_i\lambda_i=u\ell$ and $|\sum_i\log|1-z_i||\le L\ell$ by the values of the factor at $0,1$.

### Controlling the logarithm at the boundary

Write $G(z)=(1-\operatorname{Re}(z))\log|1-z|$. For $|z|<1$, expanding the logarithm gives

$$G(z)=1/2+\sum_{n\ge1}c_n\operatorname{Re}(z^n)-(1-|z|^2)\sum_{n\ge1}\operatorname{Re}(z^{n-1})/(2n),$$

where $c_1=-3/4$ and $c_n=1/(n(n^2-1))$ for $n\ge2$. This follows by multiplying each real power by $\operatorname{Re}(z)$ and using $2\operatorname{Re}(z)\operatorname{Re}(z^n)=\operatorname{Re}(z^{n+1})+|z|^2\operatorname{Re}(z^{n-1})$. The last term in the expansion has magnitude at most $2\lambda_i M$ at $z_i$ since $|z_i|>1/2$. Also $\sum n|c_n|=3/2$ by telescoping.

---

## 11. Completing the quantitative estimate

Use $\rho^2=1-1/d$ and set $K^2=d(\log d+1/2+2u\ell)$. The full series estimate preceding (6) gives $|\sum_i(\rho z_i)^n|\le\sqrt n K$. Since $d(1-\rho^n)\le n$, we obtain

$$|\sum_i z_i^n|\le\sqrt n K+n,\qquad |\sum_i G(z_i)-d/2|\le 3(K+1)/2+2uM^2.$$

In particular $K\le3u\sqrt{EM}$ by $d\le2uE$, and $|t|\le4u\sqrt{EM}$. By conjugation $D=\sum_i x_i(\exp(2\lambda_i)-1)$. Taylor's formula on $0\le\lambda\le\log2$ bounds $|\exp(2\lambda)-1-2\lambda|$ by $8\lambda^2$. Thus

$$(N+1)D=2L\ell t-2\sum_i\log|1-z_i|+2\sum_i G(z_i)+J,$$

where $|J|\le8(N+1)\sum_i\lambda_i^2\le8LuM^2$. Subtracting $d$ and using the lower bound from section 10 gives

$$uE\le8Lu\sqrt{EM^3}+2LM+3(K+1)+4uM^2+8LuM^2.$$

It follows that $E\le20L\sqrt{EM^3}+20LM^2$, so $E<1024 L^2 M^3$. Indeed the opposite inequality would make the two terms together strictly smaller than $E$.

### Removing the implicit logarithm

By (4), $q<L^5$ for $L\ge4$. To check this, substitute $L^5$ in the right side with $r$ replaced by the upper bound $L/2$ for the minimum, use $\log_2 L\le L$, and observe that the ratio of the right side to $q$ is decreasing thereafter. Consequently $M<\log(2E L^6)$.

Put $E_0=2^{24}L^2(\log(2L))^3$. At $E_0$ we have $\log(2E_0 L^6)\le20\log(2L)$ by expansion. Since $1024\cdot20^3<2^{24}$, the inequality $E<1024 L^2(\log(2E L^6))^3$ fails at $E_0$. The right side divided by $E$ is decreasing for $E\ge E_0$. This proves (8).

---

## 12. Scope and verification

**What is proved here.** The argument covers all $g$ whose prime-to-$p$ part is at most $4$. Theorem 2 gives an effective finite procedure at every fixed value of that part. The union of these finite problems as $b$ varies is still infinite. No uniform elimination of the cases $b\ge5$ is claimed.

**Where the remaining difficulty appears.** In (3), $D$ can be $0$ or $1$ when $q$ divides $r$ or $L-r$. The distance estimate of section 7 can then disappear. The explicit bound (8) still applies, but it increases with $L$. For example, the next value $b=5$ allows a two-element orbit from the fourth roots of unity and other orbits from primitive twentieth roots. 

### How to reproduce the checks

Python verifies section 8. The first Lean file checks the six tests in section 9 with Std. The second proves the equivalence in section 1 for any nonzero rational constant. Run it with Mathlib on the Lean search path.

~~~text
python verify5837.py
lean -s65536 Check5837.lean
lean -s65536 Reduction5837.lean
~~~

The Python run passed 884,304 tests. Lean 4.33.1 verified Posed5837.smallExponent by kernel reduction of the table and proved Posed5837.trinomial_iff with Mathlib. Neither proof uses an admission. The local and analytic arguments remain written proofs.

### Source and standard tools

[1] A. Bhattacharjee, *Gaussian evaluations, Newton polygons and arithmetic*, arXiv:2612.15256v1, 9 December 2026. See Corollary 7.4 and section 9 for the known cases, conjecture and trinomial substitution.

https://arxiv.org/abs/2612.15256

The argument uses formal Weierstrass preparation over a complete local ring, the local degree formula, Hensel's lemma, Parseval's identity and formal Lagrange inversion.

**Status.** AI-assisted research draft for Is It Solved? task posed-5837. The results are offered for mathematical review. The source paper's conjecture remains unresolved in full here.
