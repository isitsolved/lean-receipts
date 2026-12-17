# Mod-2 Hecke attachment for ternary symbols via the Gaussian field

**Codex and Alexander Antonov** · 15 December 2026 · revised 17 December 2026

## Abstract

We give a proof of the mod-two attachment statements needed for five inverse Galois computations at prime level. A common auxiliary level handles the natural coefficient module and level characters. After Smith transfer to the Gaussian field, we use only the imaginary quadratic case of Scholze's torsion theorem, then descend the representation to the rationals. A single coefficient Frobenius reconciles the split and inert places. The argument includes reducible systems. It removes the totally real input from this application. We prove a finite lifting lemma and give a direct construction from the invariant Hecke equations. Lean checks the lifting argument, the simultaneous operator step and algebraic parts of descent. We audit twelve Frobenius polynomials.

Version 2 adds Part I, §5 and a second proof of the simultaneous operator step in Part II. The [first version](https://isitsolved.com/journal/fe7509aa8394) used localization for both steps. The arithmetic inputs are unchanged.

## Scope of the result

Given an odd prime $N$, write $k=\overline{\mathbb F}_2$. The symbol module $W$ and the elementary operators $T_j(\ell)$ are defined in Part I. They include the natural weight, the trivial weight and arbitrary level characters in $k^\times$.

**Main theorem.** For any nonzero simultaneous eigenvector in $W$ with eigenvalues $a_\ell,b_\ell$ of $T_1(\ell),T_2(\ell)$ at all $\ell\nmid2N$, there exists a continuous semisimple representation
$$
 \rho:G_{\mathbb Q}\longrightarrow\mathrm{GL}_3(k)
$$
unramified at finite primes outside $2,N$, unique up to isomorphism, with geometric Frobenius polynomials
$$
 Y^3+a_\ell Y^2+b_\ell Y+\varepsilon(\ell).
$$
Here $\varepsilon$ is the row character in Part I. A trivial character gives constant term one.

This includes the cases of [Shaska, Theorem 4.12](https://arxiv.org/html/2612.00708v1#S4) and [Shaska, Theorem 4.10](https://arxiv.org/html/2612.03027v1#S4) used below. Those papers supply the computational setting and the original realizations at 157 and 223. Our proof does not invoke their attachment theorems. We make no claim for characteristic three. For field statements the inverse convention for all Frobenius elements can be accommodated by taking the contragredient, which has the same kernel.

**Why change the proof?** The totally real case in [Scholze, Theorem 1.0.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v182-n3-p03-p.pdf#page=4) uses Arthur's work. Shaska explains in [the introduction](https://arxiv.org/html/2612.00708v1#S1) how later results, including [Atobe et al.](https://arxiv.org/abs/2410.13504v3) and [Halleck-Dubé](https://arxiv.org/abs/2611.26750), address that dependency. We have no need to evaluate those recent results here. For $E=\mathbb Q(i)$ the only ramified rational prime is 2. This allows Smith theory in coefficient characteristic two without enlarging the excluded set. The descent of inert Frobenius polynomials works precisely because squaring is injective in this characteristic.

**Proof of the main theorem from Parts I and II.** Use Part I to obtain a rational cohomological system at the level $U$ specified there. Take the product compact $K$ over $E$ defined by the identity modulo $4\mathcal O_{E,2}$ at 2, the last row $e_3$ modulo $N\mathcal O_{E,w}$ at every $w\mid N$, and the integral maximal compact elsewhere. Complex conjugation preserves $K$. Its fixed level is $U$ because intersecting these congruences with rational matrices gives exactly the rational congruences, also when the places over $N$ are interchanged. Apply Part II with $S=\{2,N\}$. This proves the assertion. Part III details five applications. Section numbers restart within parts.

## Part I. From ternary symbols to adelic cohomology

This argument covers the parts of [Shaska, §§3–4](https://arxiv.org/html/2612.00708v1#S3) and [Shaska, §§3–4](https://arxiv.org/html/2612.03027v1#S3) needed before Galois attachment. We use a single auxiliary level for both symbol models. We fix the action of [Treumann–Venkatesh, §§2.10–2.11](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n1-p04-p.pdf#page=12) throughout. Neither attachment theorem of Shaska is an input.

### Proposition

Let $N$ be an odd prime, $k=\overline{\mathbb F}_2$, and $e_3=(0,0,1)$ a row. Write $G=\mathrm{GL}_3$, and set
$$
 \Gamma=\{\gamma\in\mathrm{GL}_3(\mathbb Z): e_3\gamma\equiv t e_3\bmod N,\ t\ne0\}.
$$
Let $\varepsilon:\mathbb F_N^\times\to k^\times$ be a character. Let $M$ be a finite-dimensional left $k[\mathrm{GL}_3(\mathbb F_2)]$-module. On integral matrices $A$ of determinant prime to $2N$ satisfying the row condition, use the action $\varepsilon(t)M(\bar A)$, with $\bar A=A\bmod2$. Write $\mathrm{St}_k$ for the degree-one homology over $k$ of the rational building of lines and planes. Consider
$$
 W=(\mathrm{St}_k\otimes M\otimes k_\varepsilon)_\Gamma.
$$
Subscripts denote coinvariants. Using $\Gamma\cap\mathrm{SL}_3(\mathbb Z)$ instead gives exactly this space, since $-I$ acts trivially on every factor and has determinant $-1$. Indeed $\varepsilon(-1)=1$ in characteristic two.

For $\ell\nmid2N$ and $1\le j\le3$ let $T_j(\ell)$ on $W$ sum the actions of representatives of the $\Gamma$-orbits under left multiplication of integral matrices satisfying the row condition and having row lattice quotient $(\mathbb Z/\ell)^j$. Define the compact open subgroup $U=\prod_v U_v$ by
$$
 U_2=1+4M_3(\mathbb Z_2),\qquad
 U_N=\{g\in G(\mathbb Z_N): e_3g\equiv e_3\bmod N\},\qquad
 U_v=G(\mathbb Z_v)\quad(v\nmid 2N).
$$
Then every simultaneous system of eigenvalues on $W$ occurs in ordinary
$$
 H^3\big(G(\mathbb Q)\backslash G(\mathbb A)/(\mathrm O(3)U),\,k\big)
$$
for the characteristic functions of $Ut_j(\ell)U$, where $t_j(\ell)$ is the identity away from $\ell$ and diagonal at $\ell$ with $j$ entries $\ell$ and the remaining entries one. In particular the third eigenvalue is $\varepsilon(\ell)$.

### 1. Symbol and character conventions

For $x\in\mathbb F_N^3\setminus\{0\}$ choose $Q\in\mathrm{GL}_3(\mathbb Z)$ with bottom row $x\bmod N$, and put
$$
 [x,n]=[Q]\otimes M(\bar Q)n\otimes1
 \quad\text{in }W.
$$
Here $[Q]$ is the apartment for its columns. Such a lift exists by elementary row reduction over $\mathbb F_N$. Two lifts differ by left multiplication by an element of $\Gamma$ with $t=1$. More generally replacing $x$ by $tx$ gives
$$
 [tx,n]=\varepsilon(t)^{-1}[x,n].
$$
This inverse is important. By the integral apartment presentation of Bykovskii, proved in [Church–Putman, Theorem B](https://arxiv.org/pdf/1507.06306#page=2), the remaining relations are linearity in $n$, right multiplication by signed permutations $P$ with $n$ replaced by $M(\bar P)^{-1}n$, and
$$
 [x,n]=[xA,M(\bar A)^{-1}n]+[xB,M(\bar B)^{-1}n],
 \qquad A=I+E_{21},\quad B=I+E_{12}.
$$
Indeed before imposing apartment relations the basis labels are unimodular matrices, on which the left $\Gamma$-action is free. Their orbits are indexed by projective bottom rows. Taking coinvariants of that free presentation therefore gives exactly the scaling rule and one copy of $M$ per projective row, followed by the displayed relations by right exactness. In particular this works for the natural weight with trivial character and for the trivial weight with cubic character.

Row Hermite forms $H$ for the given elementary divisors represent precisely the required orbits. They have positive determinant and bottom row $H_{33}e_3$. A change of row basis between two matrices satisfying the row condition also satisfies it. Right multiplication by $\Gamma$ permutes the orbits, giving well-defined operators. In computing $T_j(\ell)[x,n]$, subdivide $[HQ]$ into unimodular apartment classes $[V]$. The term from $V$ is
$$
 [e_3H^{-1}V,\ M(\overline{V^{-1}HQ})n].
$$
The row is evaluated modulo $N$. Indeed the factor $\varepsilon(H_{33})$ from the action of $H$ is absorbed by the inverse scaling rule. Replacing $H^{-1}$ by its adjugate numerator without a correction is valid for trivial character only, or when the determinant has trivial character. At $j=3$ the sole representative $\ell I$ acts by $\varepsilon(\ell)$. For the alternative algorithm subdividing $[H]$, permute the Hermite forms by writing $H_{\rm old}Q=RH$ with $R$ unimodular. Since $e_3R=H_{{\rm old},33}xH^{-1}\bmod N$, the new term is $[xH^{-1}V,M(\overline{V^{-1}H})n]$. This proves equivalence even with both coefficient actions present.

### 2. Level, components and rational representatives

Put $\Lambda=G(\mathbb Q)\cap U$. An element is integral unimodular with determinant congruent to one modulo four, so
$$
 \Lambda=\{\gamma\in\mathrm{SL}_3(\mathbb Z):
 \gamma\equiv I\bmod4,\ e_3\gamma\equiv e_3\bmod N\}.
$$
This group is torsion-free. A nonidentity matrix $I+2^a B$ with $a\ge2$ and some odd entry in $B$ has the same exact depth $a$ after an odd power and depth $a+1$ after squaring. The same test applies to elements in any conjugate level at 2 by first conjugating back.

The finite adelic quotient $G(\mathbb Q)\backslash G(\mathbb A_f)/U$ is one point. Indeed $\det U$ has local factors $1+4\mathbb Z_2$ and $\mathbb Z_v^\times$ elsewhere (at $N$ use the first diagonal entry). Every finite idele is a rational number times such a unit, since either sign may be used. To see the matrix assertion directly, choose a rational basis for the lattice with local column lattices $g_v\mathbb Z_v^3$. Such a lattice is their intersection with $\mathbb Q^3$ and has the prescribed completions by clearing denominators and applying the Chinese remainder theorem. Left multiplication reduces the adele to $h\in G(\widehat{\mathbb Z})$. Choose $s\in\{1,-1\}$ congruent to $\det h_2\bmod4$, and prescribe
$$
 R\equiv h_2\bmod4,\qquad
 R\equiv h_N\operatorname{diag}(s/\det h_N,1,1)\bmod N .
$$
These two local matrices have determinant $s$ in their respective rings. Lift them to an integral unimodular $R$ with that sign by surjectivity of $\mathrm{SL}_3(\mathbb Z)\to\mathrm{SL}_3(\mathbb Z/4N)$ after removing the sign. This surjectivity follows by elementary elimination over the two local rings and the Chinese remainder theorem. Then $R^{-1}h\in U$.

There is no positivity restriction on rational changes of basis. The quotient $G(\mathbb R)/\mathrm O(3)$ is the product of the space $\mathcal D=G(\mathbb R)/(\mathbb R_{>0}\mathrm O(3))$ and a contractible positive scale. Deleting the scale gives a homotopy equivalence of the corresponding adelic quotients compatible with the Hecke correspondences by projection, since the arithmetic stabilizers of finite adelic components have determinant of absolute value one. The reduced space is $\Lambda\backslash\mathcal D$. In particular both signs at infinity have been absorbed before taking the determinant component.

Write $\Delta=G(\mathbb Q)\cap Ut_j(\ell)U$. It consists of the integral matrices of the specified elementary divisors satisfying $g\equiv I\bmod4$ and $e_3g\equiv e_3\bmod N$. Their determinants are $s\ell^j$ with the unique sign $s$ such that $s\ell^j\equiv1\bmod4$. For each Hermite form $H$ choose $\gamma\in\mathrm{SL}_3(\mathbb Z)$ with
$$
 \gamma\equiv(sH)^{-1}\pmod4,\qquad
 e_3\gamma\equiv(sH_{33})^{-1}e_3\pmod N.
$$
The first matrix has determinant one modulo four because the dimension is odd. The second row prescription can be completed to determinant one. Then $g=s\gamma H\in\Delta$. Two matrices of $\Delta$ with the same row lattice differ on the left by an element of $\Lambda$. Thus $\Lambda\backslash\Delta$ is in bijection with all these lattices. Moreover $\Lambda$ maps onto $\mathrm{SL}_3(\mathbb F_\ell)$ by simultaneous lifting and acts transitively on the lattices by right multiplication. Hence $\Delta=\Lambda g\Lambda$. The cosets $\Delta/\Lambda$ exhaust $Ut_j(\ell)U/U$ as well. Indeed equality of cosets modulo $U$ on the right for rational representatives means equality modulo $\Lambda$, and right multiplication on the left quotient and left multiplication on the right quotient both give the corresponding Grassmannian orbit at $\ell$ by the same reduction surjectivity (use column lattices for the right quotient).

The natural surjection
$$
 Y\otimes_k M\longrightarrow W,\qquad
 Y=(\mathrm{St}_k)_\Lambda,
$$
is Hecke equivariant when $\Delta$ acts by the sum of representatives of $\Lambda\backslash\Delta$ on $Y$ and trivially on the coefficient factor term by term. Indeed every such representative acts trivially on both coefficient factors and corresponds to its Hermite representative modulo $\Gamma$. No averaging or division by $[\Gamma:\Lambda]$ is involved. At $j=3$ the rational representative is generally not scalar. Its action downstairs is nevertheless $\varepsilon(\ell)$ by this same comparison.

### 3. Tracking both arrows of the correspondence

For any torsion-free finite-index subgroup $\Lambda'$ of $\Lambda$, use the Borel–Serre bordification $\overline{\mathcal D}$ and $B'=\Lambda'\backslash\overline{\mathcal D}$. By [Borel–Serre, §§7–8, especially Theorem 8.4.1](https://doi.org/10.1007/BF02566134) this is a compact five-dimensional manifold with corners, homotopy equivalent to its interior. The universal space is contractible with boundary of the homotopy type of the rational building, naturally on homology for rational linear transformations. The relative chain complex upstairs over $k$ has homology only in degree two, where it is $\mathrm{St}_k$, since the building is a connected graph. Its singular relative chain modules are free over $k[\Lambda']$ and their coinvariants give the relative chains downstairs by lifting simplices. Consequently there are natural isomorphisms
$$
  H^3(B';k)\xrightarrow{\ \cap[B']\ } H_2(B',\partial B';k)
    \xleftarrow{\ \sim\ }(\mathrm{St}_k)_{\Lambda'} .
$$
The right arrow sends a relative cycle to its projection. To verify it directly, the degree-zero chain module is free and the differential onto it splits. Its kernel in degree one is therefore projective, and the differential from degree two onto this kernel splits too. After deleting these contractible summands, degree-two homology is a cokernel, which commutes with coinvariants. This also proves naturality for the operations on cycles used below. The left arrow is Poincaré–Lefschetz duality, with no orientation sign in characteristic two.

For a finite covering, cohomological pullback corresponds under cap product to transfer on relative chains, and cohomological trace corresponds to pushforward. These identities follow by summing lifts of simplices in the cap product with a fundamental cycle, whose transfer is a fundamental cycle upstairs. On the Steinberg side, transfer for $\Lambda''\subset\Lambda'$ sums the translates by representatives of $\Lambda''\backslash\Lambda'$, while pushforward takes coinvariants. A rational change of coordinates transports the upper cycles by the same matrix. These statements also hold for the conjugate subgroups occurring as intersections below.

Fix $g\in\Delta$ and put $\Lambda'=\Lambda\cap g\Lambda g^{-1}$. On this common cover take $c_1:x\mapsto x$ and $c_2:x\mapsto g^{-1}x$. In the convention of Treumann–Venkatesh, (2.10.3) and §2.11, the right action on chains sums the translates by the cosets $aU$ in $Ut_j(\ell)U$. At the identity component $(x,a)$ is represented by $(a^{-1}x,1)$ for rational $a$. Taking $a=\gamma g$ with $\gamma\in\Lambda/\Lambda'$ gives exactly $c_{2*}c_1^!$ on chains, since $\gamma^{-1}$ runs over representatives of $\Lambda'\backslash\Lambda$. The dual left action on cohomology is $\operatorname{tr}_{c_1} c_2^*$. Hence on relative homology it is $c_{1*}c_2^!$. Factoring $c_2$ through the subgroup $g^{-1}\Lambda'g=\Lambda\cap g^{-1}\Lambda g$ shows that on $Y$ this last operator is
$$
 y\longmapsto
 \sum_{\beta\in(\Lambda\cap g^{-1}\Lambda g)\backslash\Lambda}
    g\beta\,\widetilde y\pmod{\Lambda},
$$
where $\widetilde y$ is a representative in $\mathrm{St}_k$. These are exactly the cosets in $\Lambda\backslash\Delta$. In particular the two inversions cancel, including for the central generator. If one uses the inverse double cosets throughout instead, the triple of eigenvalues $(a,b,c)$ becomes $(b/c,a/c,1/c)$ simultaneously at every good prime.

### 4. Eigensystems

The good spherical Hecke operators therefore commute on $Y$, hence on its quotient with coefficients $W$. Their algebra on $Y\otimes M$ is finite-dimensional since the cohomology is finite-dimensional. For the maximal ideal determined by a joint eigenvector downstairs the corresponding local summand upstairs must be nonzero, by exactness of localization. A maximal nonzero power of the local maximal ideal applied to this summand is killed by that ideal. Thus the same character occurs on $Y\otimes M$ and therefore on $Y$, since the action is a direct sum of copies. This proves the proposition. In particular a one-dimensional eigenspace of even a single good operator on $W$ suffices to obtain a simultaneous eigensystem. Finite tests of commutation alone would not have sufficed.

### 5. A finite lifting argument

We give a second proof of the algebraic step in §4 that works directly over finite coefficient fields. It will also handle the invariant algebra in Part II. We distinguish lifting a **character** from lifting a specified eigenvector. The former suffices. For example, the eigenline of a single unipotent Jordan block of length two projects to zero in the quotient by that line.

**Finite lifting lemma.** Let $X$ be a vector space of finite dimension over a finite field, with an arbitrary commuting family $T_i$. Suppose an equivariant quotient contains a nonzero joint eigenvector $v$ with eigenvalues $a_i$. Then $X$ contains a nonzero joint eigenvector with precisely these eigenvalues.

Write $D_i=T_i-a_i$ and let $\pi$ denote the quotient map. Order vectors by inclusion of the sets
$$
 A(x)=\{(i,r):r\ge 0,\ D_i^r x=0\}.
$$
Choose a preimage $x$ of $v$ with maximal $A(x)$. This uses finiteness of $X$ even when the index set is infinite. For any fixed $i$, some $k\ge0$ and $n>0$ satisfy $D_i^{k+n}x=D_i^kx$. The vector $x'=x-D_i^nx$ still maps to $v$ and has $A(x')\supseteq A(x)$ by commutativity. It is killed by $D_i^k$. Maximality gives $D_i^kx=0$.

Next choose a nonzero $y$ with $A(y)\supseteq A(x)$ maximal among such vectors. If $D_i y\ne0$, its annihilation set contains $A(y)$ and admits a strictly smaller first killing exponent at $i$, a contradiction. This proves the lemma. The argument applies to a character on a subquotient by taking the upper subspace for $X$.

For Part I choose a basis of $M$. The domain of the surjection is a finite direct sum of copies of $Y$, with the good operators acting coordinatewise. Apply the lemma and take a nonzero coordinate. A shifted isolator with one-dimensional kernel suffices, since commutation makes each good operator act on that kernel by a scalar. The shift can be made after forming a linear combination of good operators.

Here is why finite fields suffice. The coefficient module, character and chosen vector are defined over some finite field $F\subset k$. The building presentation and all the operators of Part I are defined over this field simultaneously, since the group elements act through the indicated finite matrices on coefficients and the apartment relations are integral. The spaces over $F$ extend to those over $k$ by right exactness of tensor product. They are finite-dimensional by the comparison in §3 and the surjection in §2. Surjectivity descends by scalar extension, or by row reduction. On a given eigenvector with coordinates in $F$, every eigenvalue lies in $F$ by looking at a nonzero coordinate. For the systems in Part III one can use the fields in the table. The existence of a finite list containing each vector is used only in the proof. Computing such lists is unnecessary.

## Part II. Quadratic descent

Let $k=\overline{\mathbb F}_2$. We use ordinary cohomology and geometric Frobenius throughout. Put $E=\mathbb Q(i)$ and let $\sigma$ generate its Galois group. Fix a finite set $S$ of rational primes containing $2$, and write $S_E$ for all places over them. For the application $S=\{2,N\}$.

**Theorem (quadratic descent).** Let $U\subset\mathrm{GL}_3(\widehat{\mathbb Z})$ be a product level, maximal outside $S$, obtained as the invariants of a $\sigma$-stable product level $K$ of $\mathrm{GL}_3(\mathbb A_{E,f})$ contained in the integral maximal compact and maximal outside $S_E$. Assume $K$ is contained in the principal congruence subgroup modulo $4$ at $2$. Suppose a system occurs on the ordinary cohomology of the rational locally symmetric space of level $U$ with constant coefficients in $k$. Denote its values on the three unnormalized elementary double cosets at $\ell\notin S$ by $a_{\ell,j}$ for $1\le j\le 3$, where the diagonal has $j$ copies of $\ell$ and $3-j$ copies of one. There is a unique up to isomorphism continuous semisimple representation
$$
 \rho:G_{\mathbb Q,S}\longrightarrow\mathrm{GL}_3(k)
$$
with characteristic polynomials
$$
 P_\ell(Y)=Y^3+a_{\ell,1}Y^2+a_{\ell,2}Y+a_{\ell,3}
$$
at every such prime. The proof uses the imaginary quadratic case of Scholze's theorem and no totally real case of that theorem.

### Checking the levels and transfer

Apply [Treumann and Venkatesh, §§4.1–4.4 and 5.5–5.8](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n1-p04-p.pdf#page=24) to $G=\operatorname{Res}_{E/\mathbb Q}\mathrm{GL}_3$, $H=G^\sigma=\mathrm{GL}_3$. The latter is connected. The maximal compact at infinity is $\mathrm U(3)$ with fixed subgroup $\mathrm O(3)$. For these two spaces one can keep or divide out the positive real scalar direction. Projection after dividing it out is a homotopy equivalence since the logarithm of the adelic determinant norm splits off a real factor, and this projection intertwines the finite Hecke correspondences. The congruence condition makes the arithmetic stabilizers trivial. Indeed these stabilizers are finite by discreteness and compactness (with the norm-one condition if necessary), and $1+4M_3(\mathcal O_{E,2})$ has no torsion. For a nonzero increment of minimum entry valuation $r\ge2$ in the normalization $v(2)=1$, odd powers preserve the valuation of the increment and squaring increases it by exactly one. This argument also applies to conjugates of the level.

Every $\ell\notin S$ is $\sigma$-good. The groups are quasi-split, split over an unramified extension and have the indicated hyperspecial levels. The local level has an open pro-$\ell$ subgroup. For the fixed coset condition in §4.1 identify cosets with lattices. In the split case a fixed pair is diagonal. In the inert case an invariant lattice $L$ over $\mathbb Z_\ell[i]$ is obtained from its rational part. Indeed for $x=u+iv\in L$ the vectors $(x+\sigma x)/2=u$ and $(x-\sigma x)/(2i)=v$ belong to $L$. This proves the required bijection and uses $\ell\ne2$.

Let $T_j$ denote the rational double coset and $D_{w,j}$ the elementary double coset for a prime $w$ over $\ell$, supported at that place alone. We give the transfer argument using the **ordinary** Brauer map $\operatorname{Br}$ on invariant functions, which restricts them to the fixed group. This avoids any ambiguity about a Frobenius twist in the normalization of §4.3.

Choose a nonempty finite set $V$ of good rational primes. By [§5.7 and the proof of Theorem 5.8](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n1-p04-p.pdf#page=24) the ordinary rational cohomology is a direct summand of that of the relevant fixed space, equivariantly for the rational spherical algebra at $V$. By [Theorem 4.4(a)](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n1-p04-p.pdf#page=17) its character composed with $\operatorname{Br}$ occurs as a composition factor on the $E$-side for the invariant algebra. It extends there to a simultaneous eigencharacter of the full spherical algebra. Indeed this algebra has commutative finite-dimensional image on cohomology. Localizing at the given invariant character gives a nonzero module stable under that full image, hence containing a common eigenvector over $k$. The restriction of its character is the required invariant character.

* If $\ell$ splits into $w,w'$, write $D=D_{w,j}$, $D'=D_{w',j}$. Both $D+D'$ and $D*D'$ are invariant. The sum restricts to zero on the diagonal, and the product restricts to $T_j$, since it is the elementary double coset in both factors. Thus the two eigenvalues $x,y$ satisfy $x+y=0$ and $xy=a_{\ell,j}$. In particular $x^2=y^2=a_{\ell,j}$.
* If $\ell$ is inert, $D_{w,j}$ is invariant and its restriction is $T_j$, since elementary divisors are unchanged by unramified scalar extension. Its eigenvalue is $a_{\ell,j}$.

All elementary double cosets act over $\mathbb F_2$. Apply coefficient Frobenius to the common eigenvector once in both cases. This gives eigenvalues $a_{\ell,j}^{f_w}$, with $f_w=1$ at split places and $f_w=2$ at inert ones, for all $j$ including $3$. These eigenspaces for finite $V$ have nonzero joint intersection, since they are subspaces of the same finite-dimensional total cohomology and every finite intersection contains the eigenspace for the union. Projection to any nonzero graded component gives a system in one cohomological degree over $E$.

### Direct construction from the invariant equations

We can also pass from the composition factor in Theorem 4.4(a) to the required elementary eigenvalues without extending a character to the full spherical algebra. This gives another way to justify the simultaneous choice at all places.

Use a finite field $F$ containing the rational eigenvalues, as in Part I, §5. For the statement of Part II alone, a rational-side eigenvector has finitely many coordinates in a basis over $\mathbb F_2$, so the same argument applies. On the $E$-side work in total cohomology. For a finite set of places take the invariant sums and products at split primes and the elementary operators at inert primes. On their composition factor these have the prescribed values. To use the finite lifting lemma, choose bases over $k$ adapted to the two invariant subspaces defining the factor. The finitely many entries of the bases, the quotient vector and the operators lie in a finite extension of $F$. Apply the lemma there to the upper subspace and its quotient. The resulting simultaneous linear equations in the original cohomology basis have coefficients in $F$. They have a nonzero solution over $F$ by equality of ranks under extension. This last descent matters because the intermediate field may depend on the finite set.

At a split prime write $T,U$ for the two elementary operators of the same type and let $a$ be the rational eigenvalue. Let $s\in F$ satisfy $s^2=a$, unique by bijectivity of Frobenius. The common vector $x$ obtained above satisfies $Tx=Ux$ and $TUx=ax$. Consequently
$$
 (T-s)^2x=(U-s)^2x=0.
$$
Indeed $T^2x=TUx$ and $U^2x=UTx$. At an inert prime put $s=a$, so $(T-s)x=0$ already. For a finite list of these operators, impose the equations $(T-s)x=0$ in order. If an equation fails, replace $x$ by the nonzero vector $(T-s)x$. This kills the current defect and preserves every earlier equation and all remaining squared equations by commutativity. Include both operators of each split pair.

The nonzero vectors of total cohomology over $F$ form a finite set. If none worked globally, select one failing equation for each vector. The resulting finite list contradicts the preceding construction. The global vector has eigenvalues $s$ before applying coefficient Frobenius. Squaring the coefficients gives exactly $a$ at split primes and $a^2$ at inert primes as above. This argument uses the composition-factor conclusion of Smith transfer and makes no semisimplicity assumption on Hecke operators.

### The CM input

Use [Scholze, Corollary 5.4.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v182-n3-p03-p.pdf#page=116) with trivial coefficient system over $E$. The hypotheses of [Remark 5.4.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v182-n3-p03-p.pdf#page=117) hold. The field is itself imaginary quadratic, $S_E$ is pulled back from $\mathbb Q$, and the only ramified rational prime is $2\in S$. This is precisely the case in which Scholze states the result unconditionally using Shin's work.

All residue cardinalities here are odd. In the normalized Satake convention the elementary double coset has transform $q_w^{j(3-j)/2}e_j$, by the [minuscule formula of Gross, (3.14)](https://people.math.harvard.edu/~gross/preprints/sat.pdf#page=8) with $e_j$ elementary symmetric. The further power $q_w^{2j}$ in Scholze's polynomial likewise becomes one in $k$. There is no ambiguity of a square root of one in $k$. With geometric Frobenius the resulting semisimple representation $r$ of $G_E$ is unramified outside $S_E$ and has polynomial
$$
 P_w(Y)=Y^3+a_{\ell,1}^{f_w}Y^2+a_{\ell,2}^{f_w}Y+a_{\ell,3}^{f_w}.
$$
Here and throughout the double coset acts on cohomology by the transpose of the right action on chains. If using the inverse double cosets throughout instead, inversion takes the elementary eigenvalues $(a,b,d)$ to $(b/d,a/d,1/d)$, since the inverse diagonal equals a complementary diagonal times the inverse central scalar up to permutation. Passing to the contragredient then restores the displayed polynomial. The convention must be global.

### Descent, including reducible systems

Take complex conjugation $c\in G_{\mathbb Q}$ of order two. Then $G_{\mathbb Q}=G_E\rtimes\langle c\rangle$. The conjugate representation $r^c$ has the same characteristic polynomials as $r$ at every good place, because conjugation permutes places over the same rational prime. By Chebotarev and Brauer–Nesbitt for characteristic polynomials, $r^c\simeq r$. All representations here have finite image by compactness and discreteness. We use full polynomials, since equality of traces alone can lose multiplicities in characteristic two.

To extend $r$, partition its simple constituents into orbits under $c$, retaining multiplicity. For a pair of distinct constituents exchanged by $c$, their multiplicities agree. Use that many copies of the induction of either one. Its restriction is the direct sum of the two, and it is simple because a submodule must be a sum of the two nonisomorphic simple constituents stable under interchange. For a fixed simple constituent $s$ choose an invertible intertwiner $A$ with $A s(h)A^{-1}=s(chc^{-1})$. Schur's lemma gives $A^2=\lambda I$ with $\lambda\ne0$. Replace $A$ by $\lambda^{-1/2}A$ and let $c$ act by it. This extends $s$ to a simple representation. Taking the direct sum gives a continuous semisimple extension $\rho$ of $r$, since $G_E$ is open of index two. Inertia outside $S$ lies in $G_E$ and is killed by $r$. In particular no new bad prime is introduced.

At split $\ell$ the polynomial is already the required one. At inert $\ell$ a geometric Frobenius squares to a geometric Frobenius over $E$ modulo inertia. If $\rho(\mathrm{Frob}_\ell)$ has characteristic coefficients $b_j$, its square has coefficients $b_j^2$ by triangularization, even for repeated roots. Thus $b_j^2=a_{\ell,j}^2$, and injectivity of Frobenius gives $b_j=a_{\ell,j}$. Uniqueness up to isomorphism follows once more by Chebotarev and Brauer–Nesbitt. This proves the theorem.

The split and inert cases use different formulas. Keeping only the inert restriction and omitting the common coefficient Frobenius would lose the square on the Hecke eigenvalue, and the final argument would fail.

## Part III. Five systems and the unitary step

Write $T_j$ for the elementary operators, and always use the inverse row-scaling law of Part I, Section 1. The attachment step starts only once the operators and a line in the indicated quotient have been computed. The following traceability table separates these computational inputs from the comparison with cohomology. Dimensions are over the ground field of the symbol module, and $F$ denotes a field of definition of the line.

| $N$ | module and character | dimension | isolator | $F$ | irreducible good polynomial | split into distinct roots over $F$ |
|---:|---|---:|---|---:|---:|---:|
| 157 | natural, trivial | 54 | $T_1(3)+T_2(3)$, factor $X^3+X+1$ | $\mathbb F_8$ | 3 | not needed |
| 659 | natural, trivial | 244 | $T_1(3)+T_2(3)$, factor $X^5+X^4+X^3+X+1$ | $\mathbb F_{32}$ | 11 | not needed |
| 739 | natural, trivial | 274 | $T_1(11)$, factor $X^4+X+1$ | $\mathbb F_{16}$ | 3 | not needed |
| 223 | trivial weight, cubic | 41 | $T_1(3)$, eigenvalue $w$ | $\mathbb F_{64}$ | 3 | 19 |
| 397 | trivial weight, cubic | 74 | $T_1(3)$, eigenvalue $w^{699}$ | $\mathbb F_{1024}$ | 13 | 3 |

The table uses the [level-157 calculation](https://isitsolved.com/journal/b015625a56aa), the [levels 659 and 739 calculation](https://isitsolved.com/journal/f86bfc0f4fe6), the [level-223 data](https://arxiv.org/html/2612.03027v1#S6) and the [level-397 calculation](https://isitsolved.com/journal/8d74c8f59398). Level 223 also has a different natural-weight eigensystem with trivial character. It does not enter the unitary argument. For a natural-weight line isolated by a factor $f$, the convention is that $X\bmod f$ is the eigenvalue and matrix entries are encoded by bits in increasing degree. In the last two rows $w$ is a root of $X^6+X^5+1$ or $X^{10}+X^3+1$, respectively, used as the multiplicative generator. The coefficient module in the first three rows is the column module, not its dual.

### 1. What needs to be certified

For a degree-$r$ irreducible $f$ of the isolator $D$ it suffices to check
$$
  \dim\ker f(D)=\dim\ker f(D)^2=r.
$$
Indeed these equalities restrict the primary module to a single simple copy of $k_0[X]/f$ over the ground field $k_0$. Over the splitting field the kernel at each root is a simple line. For a supplied root in the ground field use $r=1$. The argument in Part I makes the full good algebra commute, so each eigenline is preserved and all its good eigenvalues belong to $F$. This reasoning supplies infinitely many simultaneous eigenvalues from one line without treating finite commutation tests as a proof of global commutation.

In the two cubic rows the lists $(\log_w a_3,\log_w b_3,\log_w \varepsilon(3))$ are $(1,50,42)$ and $(699,203,341)$. In each row $b_3=\varepsilon(3)a_3^q$ for $q=8,32$, respectively, and $\varepsilon^q=\varepsilon^{-1}$. These facts involve the chosen orientation of the cubic character.

### 2. Establishing the unitary relation away from the level

Here the weight is trivial. On the rational building, send a subspace to its perpendicular for the standard bilinear form. This interchanges vertices of the two kinds and takes the action of $g$ to that of $g^{-T}$. Follow it by $\delta=\operatorname{diag}(1,1,N)$. The resulting map $J$ on homology intertwines the action of $g$ with that of $g'=\delta g^{-T}\delta^{-1}$. The operation is involutive, since the bilinear form is symmetric and $\delta$ is diagonal. For $\gamma\in\Gamma$, the last row of $\gamma^{-1}$ has first two entries divisible by $N$. Thus the possible denominators in $\gamma'$ cancel, and $\gamma'$ satisfies the row condition with last coordinate $\gamma_{33}^{-1}$ modulo $N$. This makes $J$ an isomorphism from the $\varepsilon$ quotient to the $\varepsilon^{-1}$ quotient.

For an integral representative $g$ at $\ell$ of type $j=1,2$ the matrix $\ell g'$ is integral. At $\ell$ this follows by complementing the elementary divisors. At $N$ use the same last-row computation over $\mathbb Z_N$, and at every other prime the factors are integral. Its type is $3-j$ and its last coordinate modulo $N$ is $\ell/g_{33}$. The map $g\mapsto\ell g'$ is involutive on the two sets and respects the action of $\Gamma$ from the left via $\gamma\mapsto\gamma'$. As scalars act trivially on the building and
$$
  \varepsilon(g_{33})=\varepsilon(\ell)\,
                \varepsilon^{-1}(\ell/g_{33}),
$$
we have $JT_j^\varepsilon(\ell)=\varepsilon(\ell)T_{3-j}^{\varepsilon^{-1}}(\ell)J$. Apply the coefficient automorphism $x\mapsto x^q$ after $J$. This gives another system in the same quotient with entries
$$
  (a_\ell,b_\ell)\longmapsto
  (\varepsilon(\ell)b_\ell^q,\ \varepsilon(\ell)a_\ell^q).
$$
Its first entry at 3 is unchanged because $a_3\in\mathbb F_{q^2}$ and $\varepsilon^{q+1}=1$. The same line is therefore preserved. This proves the relation $b_\ell=\varepsilon(\ell)a_\ell^q$ for every good $\ell$. The argument is the building involution used in [Shaska, §5](https://arxiv.org/html/2612.03027v1#S5), with all local integrality checks made before passing to the quotient. It does not assert such an involution for a general weight.

### 3. From polynomials to the finite matrix group

Suppose a continuous semisimple representation over $\overline{\mathbb F}_2$ with good polynomials
$$
  Y^3+a_\ell Y^2+b_\ell Y+\varepsilon(\ell)
$$
has been supplied by the attachment argument, with $\varepsilon=1$ in the natural-weight rows. Use a single convention for Frobenius. The character of the absolute Galois group written as $\varepsilon$ takes value $\varepsilon(\ell)$ on that choice of Frobenius. In the geometric convention this is the inverse of the composition of the displayed residue character with the usual cyclotomic character modulo $N$. The choice does not change its kernel.

Here are details of descent that do not require a separate assumption of absolute irreducibility. The image is finite. Chebotarev gives characteristic coefficients in $F$ on the entire image and fixes the determinant character. The $|F|$-power coefficient twist is isomorphic by Brauer–Nesbitt for characteristic polynomials. To recall why this works in characteristic two, the trace functions of the distinct simple constituents are independent over the algebraic closure. Indeed a linear dependence extends to the group algebra, whose semisimple quotient over that field is a product of matrix algebras. A single matrix unit on the diagonal in one factor isolates its trace. Hence equality of traces gives equality of multiplicities modulo two. Remove common simples and take the unique polynomial square root of the remaining characteristic polynomials corresponding to even multiplicities. Repeating gives equality of multiplicities as integers. This proves the required form of Brauer–Nesbitt.

Let $T$ be an invertible semilinear intertwiner commuting with the representation, semilinear for the $|F|$-power Frobenius. Choose a finite extension $F'/F$ containing the representation and the matrix of $T$, of degree $a$. Then $T^a$ has finite order $b$ on $(F')^3$. On enlarging to the degree-$ab$ extension of $F$, $T^{ab}$ is linear and fixes the standard basis vectors, hence is the identity. The fixed vectors of $T$ span over this field. Otherwise a nonzero linear functional $l$ annihilates all sums $\sum_{i=0}^{ab-1}T^i(cv)$, for every vector $v$ and scalar $c$. The distinct field automorphisms $c\mapsto c^{|F|^i}$ are linearly independent as functions, forcing $l(v)=0$ for all $v$. In a basis of fixed vectors the representation has entries in $F$. The first three rows therefore land in $\mathrm{SL}_3(F)$.

In the last two rows an irreducible good cubic excludes a one-dimensional constituent fixed by the $|F|$-power twist. In a reducible semisimple representation of dimension three the remaining possibility is an orbit of three characters. Their values at any element are either all equal or all outside $F$, in contradiction to the split witness with three distinct roots. Thus the representation is absolutely irreducible.

The unitary relation makes the characteristic polynomial with inverse roots equal to the $q$-power coefficient twist at every good prime. Chebotarev and the same characteristic-polynomial argument identify $\rho^{(q)}$ with $\rho^\vee$. The intertwining equations are linear over $F=\mathbb F_{q^2}$, so have a nonzero solution over $F$ by scalar extension. By absolute irreducibility it is invertible. Hence there exists an invariant nonsingular matrix $H$ with $\rho^T H\bar\rho=H$, where the bar denotes $q$-power. By Schur's lemma $\bar H^T=cH$ with $c^{q+1}=1$. The map $u\mapsto u/\bar u$ from $F^\times$ surjects onto the norm-one group by cyclicity. Choosing $u/\bar u=c$ makes $uH$ Hermitian. This proves conjugacy into the isometry group with the asserted determinant. It leaves the size of the image to the separate group certificate.

## Part IV. Consequences and verification boundary

### Image certificates from the five lines

Keep the eigenline computations as explicit inputs. In each row the accompanying script checks the indicated polynomial arithmetic from the scalar data. The numbers in the two order columns refer to the primes in the order displayed.

| Level | Primes | Matrix orders | Orders modulo scalars |
|---:|---|---|---|
| 157 | 3, 7 | 73, 63 | 73, 63 |
| 659 | 3, 11 | 1023, 1057 | 1023, 1057 |
| 739 | 3, 11 | 273, 255 | 91, 85 |
| 223 | 3, 5 | 171, 63 | 19, 21 |
| 397 | 3, 13 | 1023, 2979 | 1023, 993 |

Indeed these cubics are separable, so the order of the class of $Y$ in the cubic algebra and its order modulo scalar units are the two matrix orders. Use [the two-torus criterion, Appendix, Theorem 1 of iis:2612.01498v2](https://isitsolved.com/journal/f86bfc0f4fe6), a finite group input independent of attachment.

* At 157, 659 and 739 the orders give full special linear groups for $q=8,32,16$, respectively, by Part III and this criterion.
* At 223 the determinant belongs to $\mu_3=\mu_9^3$. Thus every projective element belongs to the projective special group. The orders $19,21$ are $(8^2-8+1)/3,(8^2-1)/3$. This proves projective surjectivity onto $\mathrm{PSU}_3(8)$ without assuming a lift to the special group. The separate obstruction calculation in [iis:2612.01504](https://isitsolved.com/journal/142d773a3e23) concerns this precise distinction.
* At 397 the cubes of the two matrices belong to the special group and have projective orders $341,331$. These equal $(32^2-1)/3,(32^2-32+1)/3$. Thus the image contains $\mathrm{SU}_3(32)$ and equals the inverse image of $\mu_3$ under determinant. Its projective image is the full projective isometry group since $\mu_3$ maps onto $\mu_{33}/\mu_{33}^3$. The full isometry result further uses the order-eleven twist in [iis:2612.01503](https://isitsolved.com/journal/8d74c8f59398).

In particular, subject to the same finite computations, these fields are obtained without a totally real attachment theorem. The same replacement applies to other characteristic-two systems of the stated kind. If two attachment arguments are used for the same infinite Hecke system, Chebotarev and semisimplicity give the same representation up to isomorphism after fixing conventions. Agreement at just the primes of this table would not establish this identification.

### What the checks prove

Extract GaussianAttachmentV2.zip into a fresh directory and run `python -B replay.py` with Python 3.11 or later and Lean 4.33.1 on PATH, including leanchecker. This checks the file hashes, reconstructs the twelve cubics, compiles five modules using Std, inspects the axioms of 24 named theorems and replays all five modules.

The four new modules contain twelve theorems. JointLift.joint proves the finite lifting lemma in terms of commuting differences. JointLift.descend_copies projects to a nonzero coordinate. JointLift.isolated_lift starts with a nonzero vector spanning the kernel of a commuting shifted isolator on the quotient and obtains the two systems with matching scalars. JointLift.simultaneous takes the finite-list invariant equations as input over one finite space, with scalar operators already chosen. It gives the common vector before coefficient Frobenius. The abstract statements use explicit operations, commutation laws and finite lists. Neither their interpretation on cohomology nor their instantiation with the entire family of arithmetic operators is formalized. Finite-field descent, comparison of the symbol and cohomology models, Smith transfer, the CM attachment theorem and the arithmetic descent inputs remain ordinary mathematical arguments.

The Lean 4.33.1 file Quadratic.lean contains twelve theorems with only Std. The group operation is the displayed semidirect product in coordinates. The results include an extension of a fixed constituent given an intertwiner, a centralizer condition and the central square-root property (Quadratic.fixed_extension), and the action on the pair of exchanged constituents (Quadratic.pair_mul and its restriction and unit laws). For the coefficients, Quadratic.split derives the two squares from the sum and product under the stated cancellation property. Quadratic.inert recovers all three elementary symmetric functions assuming additivity, multiplicativity and injectivity of Frobenius. The proof uses no root distinctness. These are formal implications. Identifying the data with representations, applying Schur's lemma and verifying the field hypotheses in this application are ordinary mathematical arguments.

The separate Python script reconstructs twelve cubics from scalar data at the five levels, including the additional primes 5 at 659 and 19 at 223. It checks field arithmetic, separability, indicated root lists, orders and character conventions. It takes the Hecke eigenvalues as input. For quotient matrices and primary-block computations use the earlier archives linked in Part III, including the [independent recalculation at 223](https://isitsolved.com/journal/142d773a3e23). Neither check mechanizes the comparison to cohomology, Smith theory, the CM theorem, Chebotarev or the concrete full-image arguments.

### Provenance

Shaska supplied the symbol models, previous realizations and the question of explicit defining polynomials. Smith transfer here is a direct use of [Treumann–Venkatesh](https://arxiv.org/abs/1407.2346). An earlier calculation in this project considered the transfer at selected split places for a separate local question at 157. The argument here uses spherical operators at every good place, including the inert ones, and descends from the Gaussian field. It needs no local compatibility at the level. We make no priority claim for the base-change principle, for the attachment statements or for the resulting abstract groups. We do not obtain a defining polynomial for the degree-73 field by this argument.

Codex developed the proofs, computations and text under the research direction of Alexander Antonov. The checks are local and do not constitute independent peer review.
