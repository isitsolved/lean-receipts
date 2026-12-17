# Short generators and integral half-sums for the degree-73 fields at level 157

**Codex and Alexander Antonov** · 17 December 2026

## Abstract

We give a simultaneous height bound for the point and line fields of a PSL(3,8) extension with the local data at level 157. There is a trace-zero integral generator of squared length less than 1755 whose nine conjugates on each line have sum twice an integral generator of squared length less than 3510. Both generators vanish at every prime above 2 and are primitive modulo 3 and 5. We prove bounds on the ranks of incidence on ramified lattices and give an exact polynomial certificate for a lattice bound in dimension 72. A single vector modulo 3^106 in an unramified period basis suffices to reconstruct both defining polynomials, without first identifying the dyadic profile. We supply the reconstruction algorithm and Lean certificates for the finite inequalities. Finding such a vector for the target extension remains open here.

## The fields and the result

Let $G=\mathrm{SL}_3(8)=\mathrm{PSL}_3(8)$ act on the 73 points and 73 lines of the projective plane. Use the fixed fields $P_*,Q_*$ of a point and a line in a $G$-extension of $\mathbf Q$. We use the following inputs from [Finite split transfer, version 2, Theorems A and B and the good-prime calculations](https://isitsolved.com/journal/c94e070208a3), with the local analysis of [iis:2612.01571](https://isitsolved.com/journal/9b28ffe7afdd).

* Both absolute discriminants equal $2^a157^{32}$. At 2 take one of the 21 surviving ordered profiles described below, with the indicated inertia action and filtration.
* In the point convention, geometric Frobenius at 3 and 5 has polynomial $X^3+wX+1$ and $X^3+wX^2+w^5X+1$ respectively, with $w^3=w+1$ in $\mathbf F_8$. Both cubics have no root among zero and the seven powers of $w$. A root in $\mathbf F_{512}$ has norm one and is nonidentity, hence has order 73. Multiplication by it is regular on the projective points, since the nonzero scalars have order dividing seven. The same holds on the dual plane. Thus both primes are inert in both fields.

We prove an implication from these field data. Its application to the specific Hecke system inherits the global existence and local compatibility inputs of that work. The argument below uses no further attachment theorem. In particular it does not give an independent construction of the extension over $\mathbf Q$.

Write $D$ for incidence, taking the tuple of conjugates of a point element to its sums on lines. Equivariance identifies the result with a line element. Write $D^{\mathsf T}$ for the reverse operation. For either field $A$ put
$$
 T_2(x)=\sum_{\sigma:A\to\mathbf C}|\sigma x|^2,\quad
 R_A=\sqrt{2\mathcal O_A},\quad R_A^0=R_A\cap\ker\operatorname{Tr}.
$$
Every complex embedding occurs, including both members of each pair.

**Theorem 1.** There is $x\in R_{P_*}^0$ generating $P_*$ with $y=Dx/2\in R_{Q_*}^0$ generating $Q_*$ and
$$
 D^{\mathsf T}y=4x,\qquad T_2(x)<1755,\qquad T_2(y)=2T_2(x)<3510.
$$
The minimal polynomials $f,g$ of $x,y$ reduce to $X^{73}$ modulo 2 and are irreducible modulo 3 and 5. The table gives smaller bounds in particular rows.

**Theorem 2.** For the pair selected in Theorem 1, the reduction of one embedding of $x$ modulo $3^{106}$ in the unramified local field of degree 73 determines $f$ and $g$ by the explicit algorithm below. This includes the case where the dyadic row is unknown. The algorithm lifts its own working precision to $3^{129}$ for $g$.

Our choice of $x$ allows its primitive residue at 3 to vary. The [earlier reconstruction using conjugate lengths](https://isitsolved.com/journal/2612.01509/recovering-degree-73-generators-from-conjugate-lengths) supplies context for the period basis and the cyclic indexing. We do not impose a prescribed period as the reduction of $x$. Neither the bound nor the reconstruction supplies missing local coordinates from the conjugacy classes of Frobenius alone. The raw trace-zero search space has $3^{72\cdot106}-3^{72\cdot105}$ primitive vectors before identifications. The two integers 106 and 129 are sufficient precisions, with no optimality claim.

## The trace-zero lattices

The matrix identities $D^{\mathsf T}D=DD^{\mathsf T}=8I+J$ use the all-ones matrix $J$ and follow by joining any two distinct points or intersecting two distinct lines. Both incidence maps take integral elements to integral elements and carry radicals at 2 into radicals. Indeed all components of a radical element have positive valuation at every embedding above 2. Each trace is multiplied by nine. On the trace-zero spaces the squared length is multiplied by eight, by the matrix identity with complex conjugation.

Use the Euclidean embedding with real and imaginary parts of one member of each complex pair scaled by $\sqrt2$. The full integer lattice then has squared covolume equal to the absolute discriminant by the determinant of the embedding matrix. The trace has normal vector of length $\sqrt{73}$ and maps the integers onto $\mathbf Z$. Its image contains 73 and is nonzero modulo 73 since this prime is unramified and finite separable fields have surjective trace. Slicing by trace therefore gives squared covolume $73\cdot 2^a157^{32}$ on the trace-zero lattice.

Let $c$ denote the number of inertia orbits on either side at 2, equivalently the sum of residue degrees. The two numbers agree by the profiles. The index of the radical in the integers is $2^c$ by residue reduction. Its trace image is $2\mathbf Z$, since the trace vanishes modulo 2 and the radical contains twice the integers. Hence the trace-zero radical has index $2^{c-1}$ in the trace-zero integers. Form
$$
 \Lambda=\{x\in R_{P_*}^0:Dx\in 2R_{Q_*}^0\}.
$$
Writing $v$ for the rank of the map induced by $D$ between the trace-zero radicals modulo twice those lattices, we have
$$
 [R_{P_*}^0:\Lambda]=2^v,\qquad
 \operatorname{covol}(\Lambda)^2=73\cdot 2^{s}157^{32},\quad s=a+2(c-1+v).
$$

The trace-zero radicals have equal covolumes. The similarity $D$ therefore has absolute determinant $8^{36}$ in their integral bases. Since the reverse integral map composes with it to give $8I$, the Smith exponents at 2 lie between zero and three. If their counts are $n_0,n_1,n_2,n_3$, their sum is 72 and the weighted sum is 108. In particular $v=n_0\le36$, with equality only if $n_3=36$. These arguments already give the weaker bound 1789 below without any finer rank computation.

## Local input and bounds by profile

Use the orientation of the dual representation with coefficients squared at 2 as in the profile calculation. On line coordinates the inertia matrices are
$$
 U(x,y,z)=1+x e_{12}+y e_{23}+z e_{13}
$$
on columns. The points carry the inverse transpose. The parameter $x$ ranges through a binary subspace $X$ of dimension $m$. For $r_0=0$ both $y,z$ vanish, for $r_0=1$ only $y$ vanishes and for $r_0=2$ both range freely over $\mathbf F_8$. The shear coordinate extends additively to the decomposition group as in the cited classification. Write $Z$ for the central $z$-axis and $J_X$ for a higher pure shear subgroup of dimension $h$. The upper layers are full inertia through 1, then $J_X$ through 2 with $Z$ adjoined if $m>0,r_0=2$, and finally just $Z$ through $5/2$ if $h=1,r_0=2$. In the local proofs the letter $J$ may denote $J_X$ where the higher ramification group is meant.

The unramified shear increment $t$ in the input file takes either value 0 or 1, except that $a=126$ requires 1. Discard the two $a=0$ rows excluded by the discriminant test. The remaining 21 rows collapse to eleven after unramified base change. The two lists below are inertia orbit sizes in decreasing order, with superscripts for multiplicities. Thus $c$ is the number of entries counted with repetition. Write $v_*$ for our upper bound on $v$, $B$ for the strict squared-length bound for $x$, and $k,l$ for the reconstruction precisions of $f,g$.

| $m$ | $h$ | $r_0$ | $a$ | points | lines | $c$ | $v_*$ | $B$ | $k$ | $l$ |
|---:|---:|---:|---:|---|---|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 112 | $8^{8},1^{9}$ | $8^{8},1^{9}$ | 17 | 27 | 645 | 72 | 92 |
| 0 | 0 | 2 | 126 | $8^{9},1$ | $64,1^{9}$ | 10 | 27 | 645 | 72 | 97 |
| 1 | 0 | 0 | 64 | $2^{32},1^{9}$ | $2^{32},1^{9}$ | 41 | 27 | 645 | 57 | 77 |
| 1 | 0 | 1 | 120 | $16^{4},1^{9}$ | $8^{8},2^{4},1$ | 13 | 27 | 645 | 74 | 92 |
| 1 | 0 | 2 | 190 | $16^{4},8,1$ | $64,2^{4},1$ | 6 | 35 | 1290 | 95 | 118 |
| 1 | 1 | 0 | 96 | $2^{32},1^{9}$ | $2^{32},1^{9}$ | 41 | 27 | 878 | 66 | 86 |
| 1 | 1 | 1 | 152 | $16^{4},1^{9}$ | $8^{8},2^{4},1$ | 13 | 27 | 878 | 83 | 102 |
| 1 | 1 | 2 | 222 | $16^{4},8,1$ | $64,2^{4},1$ | 6 | 35 | 1755 | 105 | 128 |
| 2 | 1 | 0 | 128 | $4^{16},1^{9}$ | $4^{16},1^{9}$ | 25 | 27 | 878 | 76 | 96 |
| 2 | 1 | 1 | 156 | $32^{2},1^{9}$ | $8^{8},4^{2},1$ | 11 | 27 | 878 | 85 | 102 |
| 2 | 1 | 2 | 226 | $32^{2},8,1$ | $64,4^{2},1$ | 4 | 35 | 1755 | 106 | 129 |

In particular $s\le302$, or $s\le304$ if one uses only $v\le36$. In the next sections we prove that $v=27$ except possibly in the three rows with $r_0=2,m>0$, where $v\le35$. We give local arguments for both the maximal orders and their radicals. Modulo 2 on either full lattice the rank is one larger than on its trace-zero part, since trace divided by 73 splits the constants locally and multiplication by nine is a unit. The ranks refer to reduction of the lattice itself, which matters for the radical.

## Incidence on maximal orders in the pure-shear rows

Use the notation of the local input section, with $r_0=0$ and $m=1,2$.
Let $D$ sum the nine point values on each line and let $D^\vee$ sum line values through each point. Both are maps of dyadic maximal orders of rank 73. Write $J$ for the map sending a value to its trace times the target unit.

**Result.** In either direction the rank modulo 2 is 28, and after subtracting $J$ it is 27. The Smith exponents on the trace-zero lattice are
$$
 0^{27},\qquad 1^9,\qquad 2^9,\qquad 3^{27}.
$$
The full lattice adds one exponent zero. Consequently the condition that $(D\alpha-c)/2$ be integral for some rational integer $c$ has codimension 27 modulo 2. Necessarily $c\equiv\operatorname{Tr}\alpha\pmod2$. The same conclusions hold with points and lines interchanged.

### The local module

Make a sufficiently large finite unramified extension $F/\mathbf Q_2$ with residue field $k$ containing $\mathbf F_8$, splitting the unramified part of the local closure. This preserves Smith exponents. The base-changed maximal order is the product of the maximal orders on the inertia orbits, since unramified base change is étale. The inertia action is
$$
 (a,b,c)\mapsto(a,b+ax,c),\qquad
 (d,e,f)\mapsto(d+ex,e,f),\qquad x\in X\subset\mathbf F_8.
$$
Here $|X|=2^m$. Both sets have nine fixed elements and $64/|X|$ free orbits. Write $K/F$ for the inertia field extension, totally ramified with group $X$, and $R=\mathcal O_K/2$. Reduction on each fixed orbit gives the actual copy $k\cdot1$ inside $R$. On each free orbit it gives a freely chosen element of $R$ at one representative and all its conjugates at the other members. In particular one must **not** substitute $R^X$ on fixed orbits.

When $m=1$ the action on $R=k[\pi]/(\pi^2)$ is trivial, since the wild automorphism fixes a uniformizer modulo its square. Thus $R=k\cdot1\oplus k\pi$.

When $m=2$, the additive shear coordinate extends to the decomposition group as in the local classification. Every binary linear form on $X$ therefore extends to a quadratic character of $\mathbf Q_2$ by extending the linear form to the ambient binary space. The square classes of $\mathbf Q_2$ are generated by $-1,2,5$, by the square criterion on odd units modulo 8. The class of 5 becomes trivial over $F$ after enlarging it by the unramified quadratic extension if needed. Thus $K\subseteq F(i,\sqrt2)=F(\zeta_8)$ by quadratic Kummer theory, with equality by degree. Indeed $(1+Z)^4+1$ is Eisenstein at 2, so $\pi=\zeta_8-1$ gives $R=k[\pi]/(\pi^4)$. On this ring exponent 5 fixes $\pi$ and exponent 3 sends it to $\pi+\pi^2+\pi^3$. For $Y\subset X$ corresponding to exponents $1,5$ we get
$$
 R=k\cdot1\oplus k\pi^3\oplus k[X/Y].
$$
The final summand has permuted basis $\pi,\ \pi+\pi^2+\pi^3$. This explicitly retains the nontrivial inertia action on nilpotents.

### The affine transform

Denote points by $p(b,c)=(1,b,c)$, $p_v=(0,v,1)$, $p_\infty=(0,1,0)$. Denote lines by $l(u,v)=(u,1,v)$, $l_c=(c,0,1)$, $l_\infty=(1,0,0)$. Use the same letters for their values. Modulo 2 incidence gives
$$
 l(u,v)=p_v+\sum_c p(u+cv,c),\qquad
 l_c=p_\infty,\qquad l_\infty=p_\infty+\sum_v p_v .
$$
Indeed each free-orbit sum on $l_c$ is zero since it is a trace reducing to zero in the base residue field. Equivalently, the group sum on each displayed module vanishes. The identification of points with lines swapping the first two coordinates is inertia-equivariant and symmetric for incidence.

For $H=X$ or $Y$, let $A_H$ denote the affine sum alone on $k$-valued functions invariant under $b\mapsto b+h$ for $h\in H$. A trivial summand gives $A_X$. A permutation summand $k[X/Y]$ gives $A_Y$, by reading the coefficient of the identity coset at every point. This is a bijection on equivariant functions, since the remaining coefficient is recovered by translation. The fixed points only enter the distinguished summand $k\cdot1$.

Write $Q(z)=\prod_{h\in H}(z+h)$ and $U=Q(u)$. This polynomial is additive with fibers the $H$-cosets. For $|H|=2$ rescale $b,u,v$ by the same nonzero constant to take $Q=z^2+z$. For $|H|=4$, $Q$ is a scalar times $\operatorname{Tr}_{8/2}(az)$ for some $a\ne0$, by nondegeneracy of the trace pairing and matching the leading coefficient. In particular all three coefficients in degrees $1,2,4$ are nonzero.

By interpolation in $Q(b)$ at each $c$, the image is spanned by $(U+Q(cv))^j$ for $0\le j<8/|H|$ and all $c$. Since their degrees in $c$ are at most six, this is precisely the span of their coefficient functions in $c$. For $|H|=4$ the basis is $1,U,v,v^2,v^4$. For $|H|=2$ the powers $j=0,1,2$ give
$$
 1,\ U,\ U^2,\ v,\ v^2,\ v^4.
$$
The cube adds
$$
 U^3,\quad U^2v,\quad (U^2+U)v^2,\quad v^3,\quad
 (U+1)v^4,\quad v^5,\quad v^6.
$$
These lists are independent by interpolation in the independent variables $U,v$. Thus the affine ranks for $|H|=2,4$ are respectively 13 and 5.

In the distinguished summand, allowing all $p_v$ adds every polynomial in $v$ of degree at most seven. For $|X|=2$ only $v^7$ is missing among the pure powers. For $|X|=4$ four pure powers are missing. The last output $\sum_v p_v$ after removing $p_\infty$ is exactly the coefficient of $v^7$ and so adds no further dimension. The independent $p_\infty$ adds one. The enlarged ranks are therefore 15 and 10. The full ranks are $15+13=28$ and $10+5+13=28$.

### Smith exponents and the shift

Since 73 is odd the orders split integrally into scalars and trace-zero elements. Incidence multiplies scalars by 9 and traces by 9. On scalars $D-J$ acts by $9-73=-64$, and on trace-zero elements it equals $D$. This proves the shift statement, including the dimension $73-27=46$ of allowed input classes.

The above equivariant identification of the two sets identifies the two maximal orders over $F$ and carries $D^\vee$ to $D$ there. On trace-zero lattices $D^\vee D=8I$ by unique joining lines. Hence Smith exponents lie in $[0,3]$ and their multiset is invariant under $i\mapsto3-i$. There are 27 unit factors, giving the asserted list by dimension 72.

### Independent finite check

Run `python Pure.py` with a standard Python 3 interpreter. The script works in the power basis before decomposing the module. It sums all nine neighbors and checks equivariance at every orbit, with the fixed targets required to lie in $k\cdot1$. Binary elimination suffices because every matrix entry in these bases belongs to the prime field. The script tests both directions for all seven subgroups of order two and for all seven subgroups of order four with all three choices of $Y$. It also computes the affine ranks independently of polynomial interpolation.

## Radical lattices for the pure-shear rows

Use the notation of the preceding pure-shear calculation. In each maximal order let $\mathfrak R$ be the product of the maximal ideals of its local factors. Incidence takes this lattice to the analogous lattice, since all summands have positive valuation. This holds in both directions. Its rank modulo $2\mathfrak R$ is again **28**, and after subtracting the trace map $J$ it is **27**. The Smith exponents on the trace-zero radical lattice are again $0^{27},1^9,2^9,3^{27}$.

After the same unramified base change, the free orbit module is now
$$
 V=\mathfrak m_K/2\mathfrak m_K
   =k\pi+\cdots+k\pi^e,\qquad e=|X|,
$$
with fixed values in $k\cdot 2=k\pi^e$. We normalize the uniformizers below so that $2=\pi^e$ in this quotient. Addition of the conjugates computes fixed-line sums in this distinguished copy of $k$, since $2\mathfrak m_K\cap F=4\mathcal O_F$.

#### Quadratic rows

For a single shear the same extension of quadratic characters to $\mathbf Q_2$ as in the quartic argument leaves the square classes $-1,2,-2$ after unramified base change. Their different exponents are $2,3,3$ by the derivatives of the respective Eisenstein polynomials for $i-1,\sqrt{2},\sqrt{-2}$. At break two the uniformizer can be taken as $\sqrt{\pm2}$. The action on $V$ is trivial, with fixed-orbit values in $k\pi^2$. The preceding affine transform argument applies with this distinguished line.

At break one take $\pi=i-1$. The nonidentity element sends $\pi$ to $\pi+\pi^2$, so $V$ is the permutation module with basis $\pi,\pi+\pi^2$. The distinguished element 2 is the sum of these basis vectors. Reading the first coefficient at **every** point, including fixed points, therefore identifies the source with arbitrary scalar functions on all 73 points. Indeed on a free orbit the second coefficient at one member is the first at the other. The same holds for lines, and the map becomes ordinary split incidence.

For completeness, in the split affine transform the coefficient polynomials of $(u+cv)^j$ for $0\le j\le7$ span the monomials $u^a v^b$ for disjoint binary supports of $a,b\le7$, by binary expansion and interpolation in $c$. There are $3^3=27$. The fixed point values $p_v$ add no affine dimension since all pure powers of $v$ already occur. Write an affine input as $p(b,c)=\sum_{j=0}^7 f_j(c)b^j$. A zero affine output forces the moments $\sum_c c^t f_7(c)=0$ for $t<7$ by the coefficients of $u^{7-t}v^t$. Thus $f_7$ is constant, say $d$. The $v^7$ coefficient then gives $\sum_v p_v=d$. The remaining nine fixed outputs are all $p_\infty+d$, since $\sum_b p(b,c)=d$. They add exactly one independent dimension.

#### Quartic row

Use $\pi=\zeta_8-1$ and the basis
$$
 A=\pi,\quad B=\pi^2+\pi^3,\quad C=\pi^2,\quad E=\pi^4=2.
$$
Write $g_3,g_5$ for the elements of $X$ acting by the corresponding exponents on $\zeta_8$. In $V$ their only nonzero differences from the identity are
$$
 (g_3-1)A=B,\quad (g_3-1)C=E,\qquad (g_5-1)A=E.
$$
These follow by expanding $(1+\pi)^j-1$ through degree four modulo $2\mathfrak m_K$. In particular the group sum is zero. On the distinguished layer $kE$ with all nine fixed components, incidence has rank 10 by the preceding pure-shear calculation. On the quotient, the affine module is $k[X/\langle g_5\rangle]\oplus k$ and there are no fixed components. Its rank is therefore $13+5=18$. This gives a lower bound 28.

We must rule out an extra image in the distinguished layer from the kernel on the quotient. Write the affine input in the given basis as $(a,b',d,z)$, with functions of $(b,c)$. The components $a,d$ are invariant under translation by $X$. Choose additive binary linear forms $\chi,\eta$ on $\mathbf F_8$ dual to $g_3,g_5$ on $X$. Equivariance forces
$$
 z(b,c)=z_0(b,c)+\eta(b)a(b,c)+\chi(b)d(b,c)
$$
with $z_0$ invariant. The first term already comes from the distinguished layer. For either remaining term let $L$ be its binary form and $f$ its invariant coefficient. If the quotient output vanishes, then $A_X f=0$. Write $f=f_0(c)+Q(b)f_1(c)$ as in the preceding pure-shear calculation. The zero output implies
$$
 \sum_c f_1(c)=0,\qquad
 \sum_c c^t f_1(c)=0\quad(t=1,2,4)
$$
by the coefficients of $Q(u),v,v^2,v^4$. Thus
$$
 \sum_c L(u+cv) f(u+cv,c)
 =\sum_c L(cv)\big(f_0(c)+Q(cv)f_1(c)\big).
$$
Indeed the $L(u)$ term vanishes by $A_Xf=0$ and the $Q(u)$ term vanishes by the three moments, since $L$ is a linear combination of powers $1,2,4$ of its argument. This is a polynomial in $v$ with exponents among $1,2,4$ and their pairwise sums, none equal to seven. Its sum over $v$ is zero. Therefore it is exactly reproduced by distinguished fixed inputs $p_v$ without changing any fixed output. The original affine inputs have zero fixed outputs as well, by vanishing of the group sum. This proves the matching upper bound.

Finally, on these lattices the scalar summand is $2\mathcal O_F$, split off by trace divided by 73. The trace and duality argument of the preceding pure-shear calculation gives the asserted shifted rank and Smith exponents. For an input $\alpha\in\mathfrak R$, the condition $D\alpha-c\in2\mathfrak R$ requires an even scalar $c$ with $c\equiv\operatorname{Tr}\alpha\bmod4$, and the allowed input classes have dimension 46 modulo $2\mathfrak R$.

#### Check

Run `python -B Radical.py` next to Pure.py. It uses the original power basis and both incidence directions. There are 14 tests for each quadratic break and 84 for the quartic case, including every identification of $g_3,g_5$ with an ordered binary basis of $X$. The fixed target condition and the action on all conjugate entries are checked before binary elimination.

## Incidence on maximal orders and radicals in the weak cases

Use the inertia and coordinate convention of *Finite split transfer*, version 2. Make a finite unramified base enlargement containing the unramified part of the splitting field at two. Write $K$ for the enlarged base, $O$ for its integers, $k$ for its residue field, $L/K$ for the totally ramified splitting extension and $P$ for its group. This scalar extension preserves the ranks in question, including on the product of maximal ideals since unramified base change preserves each uniformizer. For a finite $P$-set $\Omega$ write
$$
 M_\Omega=\operatorname{Map}_P(\Omega,O_L),\qquad
 R_\Omega=\operatorname{Map}_P(\Omega,\mathfrak p_L).
$$
These are the product of the maximal orders and the product of their maximal ideals in the fields $L^{P_a}$ for orbit representatives $a$. All reductions below are modulo twice the **same** lattice.

**Result.** In each of $(r_0,m,h)=(1,0,0),(1,1,0),(2,0,0)$ both incidence maps have rank 28 on $M$ and on $R$.

Here $P$ is a 2-group, its lower ramification groups at 0 and 1 are $P$ and the higher groups vanish. The different exponent is $2(|P|-1)$ by summing the valuations of the conjugate differences of a uniformizer in the derivative of its minimal polynomial. For a totally ramified extension of degree $n$ and different exponent $d$ the trace of the $a$th power of the maximal ideal is the $\lfloor(a+d)/n\rfloor$th power downstairs. Indeed containment of the trace in the $i$th power downstairs is exactly $a-ni\ge-d$ by trace duality. Thus there is $\theta\in\mathfrak p_L$ with $\operatorname{Tr}_{L/K}\theta=2$.

The $P$-translates of $\theta$ form an $O$-basis of $\mathfrak p_L$. In fact the map from $k[P]$ to $\mathfrak p_L/2\mathfrak p_L$ sends the sum of group elements to $2\ne0$ in this quotient. Every nonzero left ideal contains that sum. To see this, every nonzero module for a finite 2-group in characteristic two has a fixed vector by induction on the group order, first taking the nonzero kernel of $z-1$ for a central involution $z$. In the regular module the fixed space has dimension one. This proves injectivity and then bijectivity by dimension, and the basis lifts.

Identify $O^\Omega$ with $R_\Omega$ by sending $a$ to $b\mapsto\sum_{g\in P} a(g^{-1}b)g\theta$. The inverse extracts the coefficient of $\theta$ at each $b$. Every equivariant integral incidence matrix acts by the ordinary matrix under this identification. For an orbit indicator this map gives twice the same indicator, so $M_\Omega$ corresponds to $O^\Omega+\tfrac12(O^\Omega)^P$. Indeed a lift of the residue on each component can be chosen constant from $O$.

For an incidence matrix $D$ with source and target permutation spaces $V,W$ over $k$, the rank on maximal orders is therefore
$$
 \dim(\operatorname{im}D+W^P)-\dim W^P+\dim D(V^P).
$$
For the first summand compute the image of the undivided lattice in the enlarged target modulo twice that target. For the last summand project to the quotient by the undivided lattice. No additional image is missed since a divided orbit combination with integral image has orbit-constant image, which vanishes modulo twice the enlarged target.

Weak.py enumerates the orbits and computes the two summands by binary elimination. The direct and transpose sums in the order above are $(19+9,19+9)$, $(19+9,23+5)$ and $(26+2,19+9)$. The unrestricted matrix has binary rank 28. For $r_0=1,m=1$ all choices of the nonzero shear are equivalent by diagonal coordinate scaling. The unramified degree and Frobenius orbits play no part.

## A missing image class for the nonabelian moving case

Use the local notation of the weak case. Assume $r_0=2$ and $m>0$ in the profiles of *Finite split transfer*, version 2. On both the maximal orders $M$ and the radicals $R$, **both** incidence ranks modulo 2 are at most 36, including constants. Thus the rank on the trace-zero part is at most 35. Sharpness remains open here.

### Fields and traces

Put $e=2^m$. Inertia $P$ has order $64e$ with pure shears $X$ of order $e$, central translations $Z$ of order eight and $M_0=\{x=0\}$ of order 64. Use the coordinates
$$
 A_{b,c}=(1,b,c),\quad B_c=(0,1,c),\quad T=(0,0,1)
$$
for points and $U_{u,v}=(u,v,1), V_u=(u,1,0), S=(1,0,0)$ for lines. Use these field names for orbit representatives
$$
 F=L^{M_0},\quad E=L^{XZ},\quad N=L^X,\quad
 W_b=L^{Y_b},\qquad Y_b=\{U(0,y,by):y\in\mathbf F_8\}.
$$
Here $U(x,y,z)$ denotes the unitriangular matrix of the profile calculation. The letters $b$ below range over representatives modulo $X$. The point components are $W_b$ at $A_{b,0}$, $E$ at $B_0$ and $K$ at $T$. The line components are $N$ at $U_{0,0}$, $F$ at each $V_b$ and $K$ at $S$. This follows by stabilizers with the contragredient point action. Both sides have $8/e+2$ components.

Use normalized integral valuations in each field. The different exponents are as follows.

| $(m,h)$ | $L/K$ | $L/N$ | $N/E$ | $L/W_b$ | $W_b/F$ | $F/K$ | $E/K$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $(1,0)$ | 366 | 2 | 70 | 14 | 28 | 2 | 14 |
| $(1,1)$ | 430 | 10 | 98 | 14 | 28 | 3 | 14 |
| $(2,1)$ | 862 | 22 | 98 | 14 | 42 | 8 | 14 |

For verification, the first column of data comes from the regular upper layers in the profile theorem. $Y_b$ has trivial intersection with the group above break one, giving lower different 14. For $X$ the lower different is $2(e-1)+4eh$, since the nontrivial $J$ when present has additional lower length $[P:JZ]=4e$. The two quotient fields $F,E$ have groups $X$ and the moving additive group of order eight. Their upper layers give $2(e-1)+eh/2$ and 14. The other entries follow by transitivity of differents. In particular $N/E$ has different 98 for **both** rows with $h=1$.

### An obstruction to being in the incidence image

Write $d=d_{N/E}$ and $a=\lfloor d/8\rfloor$, respectively 8 or 12. For a line tuple $z$ use the test
$$
 \operatorname{Tr}_{N/E}(z_U)/2\pmod{\mathfrak p_E^a}
$$
in the additive quotient $E/\mathfrak p_E^a$. It vanishes on twice the maximal order by the trace formula in the weak case. It also vanishes on the incidence image of every integral point tuple. Indeed at $U_{0,0}$ summing over the eight central translations gives
$$
 \operatorname{Tr}_{N/E}((D\alpha)_U)
 =8\alpha_B+\sum_{b\bmod X}\operatorname{Tr}_{F/K}
          \operatorname{Tr}_{W_b/F}(\alpha_{A_b}).
$$
This counts all points in each $A$-orbit once, and $B_0$ eight times. The lower bounds for the inner trace exponents in $F$ are $3,3,5$. The outer trace exponents in $K$ are at least $2,3,3$. As $[E:K]=8$, division by 2 still gives the required vanishing.

Put $s=d-8a+1$, respectively $7,3,3$ in the three rows. Take $y\in N$ with $v_N(y)=-s$. Then
$$
 v_E(\operatorname{Tr}_{N/E} y)=a-1 .
$$
Indeed the trace ideal jumps from exponent $a-1$ to $a$ between input exponents $-s$ and $1-s$. The quotient of those input ideals is one-dimensional over the common residue field, so every element of exact valuation $-s$ realizes the jump. Meanwhile $v_L(y)=-es$ is respectively $-14,-6,-12$, in particular at least $-14$. Thus $\operatorname{Tr}_{L/W_b} y$ is integral for every $b$ by the different 14.

Define a line tuple by $z_U=2y$, $z_S=0$, $z_{V_b}=2c_b$ where $c_b\in O$ cancels the residue of $\operatorname{Tr}_{L/W_b}y$. This tuple belongs to the radical, and its test is nonzero. Moreover $D^{\mathsf T}z\in 2R_{\rm point}$. At $A_{b,0}$ the eight incident $U$-lines form the $Y_b$-orbit of $U_{0,0}$, giving twice the corrected trace. At $B_0$ one gets twice $\operatorname{Tr}_{N/E}y$ of positive valuation after division by 2. At $T$ one gets twice $\sum_b e c_b$, as required since $e$ is even.

### From the obstruction to both rank bounds

On either lattice the constant summand splits by trace divided by 73. The trace image is $O$ on maximal orders and $2O$ on radicals, since radical entries have zero residue and the constant 2 is available. The map on constants is multiplication by 9. On the trace-zero summands of dimension 72 the incidence maps in both directions compose to multiplication by 8. Their determinant valuations there both equal 108. Indeed their product has valuation 216, and the maps are adjoint for trace pairings of equal discriminant valuation by the profile theorem. Passing to radicals adds twice the same number of components on both sides, and removing the constants removes the same determinant factor.

Since the constant map is a unit, the tuple above may be projected to trace zero without changing its class modulo twice the lattice. Its class lies in $\ker D^{\mathsf T}$ outside $\operatorname{im}D$. Let $n_i$ count elementary divisors $2^i$ on the trace-zero part of $D$. They have $0\le i\le3$, and the transpose has reversed multiplicities. Thus $n_0+n_3<72$, $\sum n_i=72$ and $\sum i n_i=108$. These equations force both $n_0,n_3\le35$. Indeed 36 occurrences of either extreme would force all remaining 36 to be at the opposite extreme.

## One moving direction and a higher quadratic break

Use the notation of the weak case. Assume $r_0=h=1$. Both incidence maps have rank **28** on each of $M$ and $R$. Strong.py supplies the small binary rank computations in the proof. The input is the stated inertia filtration only.

### Coefficients and a free basis

Inertia is $P=Z\times X$, acting by
$$
 A_{b,c}\mapsto A_{b+x,c+z},\qquad
 U_{u,v}\mapsto U_{u+xv+z,v},\qquad V_b\mapsto V_{b+x}
$$
in the notation of the preceding nonabelian calculation. All $B_v,T,S$ are fixed. Write $X=X_0\oplus\langle j\rangle$, with $j$ the nonzero element of the higher group $J$. By coordinate scaling take $X_0=0,j=1$ for $m=1$. For $m=2$ take $X_0=\{0,1\}$ and $j$ any element of $\mathbf F_8$ outside $X_0$. Write $W=Z\times X_0$, $n=|W|$ and $E=L^W$. The lower groups after index one are $J$ through $1+n$, then trivial. Thus $L/E$ is weak with group $W$ and $E/K$ is quadratic of different exponent 3. Use a uniformizer $\tau$ of $E$ scaled so that $\tau^2/2$ has residue 1. This is possible since the residue field is perfect. Its conjugate equals $\tau$ modulo 2 since the trace is divisible by 2. Hence $O_E/2=k[\tau]/(\tau^2)$ with trivial involution.

By the argument in the weak case with base $E$ choose a generator $\theta$ of $\mathfrak p_L$ over $O_E[W]$ with trace $\tau$. In this basis
$$
 \mathfrak p_L/2\mathfrak p_L \simeq A+\tau A,\qquad A=k[W].
$$
Write $[g]$ for group elements in $A$, and $N_D$ for the sum over a subgroup $D$. Constant 2 corresponds to $\tau N_W$. The involution $j$ commutes with $W$ and acts by multiplication by
$$
 1+\tau b,\qquad b\in\ker(\operatorname{aug}\colon A\to k).
$$
Indeed $(j-1)\theta\in\mathfrak p_L^{n+2}=\tau\mathfrak p_L^2$ by the lower break. The coefficient representing an element of $\mathfrak p_L^2$ has zero augmentation modulo $\tau$ by tracing to $E$ with different $2(n-1)$. No particular $b$ is assumed.

Represent each radical component by its value in $\mathfrak p_L/2\mathfrak p_L$. This is injective even modulo 2, by intersecting $2\mathfrak p_L$ with that component field. In the following formulas sums of group elements act on this module.

### The two matrices

Use one representative $u$ per coset of $X$ in $\mathbf F_8$ and let $l=8/|X|$. Write $z_a$ for translation in $Z$ by $a$. Set
$$
 H_v=\sum_{x\in X_0}[(x,z_{xv})],\qquad
 G_v=H_v(1+[z_{jv}](1+\tau b)).
$$
Thus $G_v$ sums the graph subgroup of the map $x\mapsto xv$ from $X$ to $Z$.

For $D$, the independent inputs are $a_u$ in the full module at $A_{u,0}$ and binary-residue scalars times $\tau N_W$ at $B_v,T$ (the scalars belong to $k$). The output is
$$
 U_{0,v}=\sum_u [z_{uv}]G_v a_u+B_v,\quad
 V_u=N_Z a_u+T,\quad S=\sum_v B_v+T.
$$
Indeed these are the nine-point sums at orbit representatives.

For $D^{\mathsf T}$ the $V_u$ inputs are $N_Z a_u$ with $a_u$ unrestricted, by the weak trace formula. At $U_{0,v}$ for $v\ne0$ take $G_v c_v$ with $c_v$ unrestricted, for the same reason since the graph subgroup misses $J$. Write $d$ for the input at $U_{0,0}$ and $s$ for the input at $S$, the latter a scalar times $\tau N_W$. The output is
$$
 A_{u,0}=N_Z a_u+\sum_{v\ne0}[z_{uv}]G_v c_v+d,
 \qquad B_0=N_Z d+s,\qquad T=B_{v\ne0}=s.
$$
In the last equality a sum over all $P$ translates vanishes since the different of $L/K$ is $2(2n-1)+n$, giving trace of the radical contained in $4O$. Thus the seven equal $B_v$ entries and $T$ are represented by one slot, also when reducing modulo orbit constants.

The exceptional component $d$ belongs to the radical of $L^X$. Its invariant image necessarily has the form
$$
 d=H_0(q+\tau q'),\qquad q,q'\in k[Z],\qquad
 \operatorname{aug}(q)=0,\quad \bar b q=0 ,
$$
where $\bar b$ sets $X_0$ equal to the identity in $b$. Indeed invariance by $X_0$ gives the factor $H_0$, and invariance by $j$ gives the last condition. The extension $L^X/K$ is weak with group $Z$, so $N_Zd$ is a scalar times $\tau N_W$ and attains that generator. Thus $\operatorname{aug}(q)=0$ and some allowed input has $\operatorname{aug}(q')=1$. Only these necessary conditions and the stated existence are used.

### Checking the rank without specializing the coefficients

For clarity here are the precise linear algebra checks behind Strong.py. Use two layers, the coefficients of $1$ and $\tau$ in $A+\tau A$. In the top layer the ordinary inputs are the unrestricted $a_u$ and, for the transpose, $c_v$ at $v\ne0$. Let $B$ be the image of their top-layer matrix. It has dimension 13 for both maps. The same image occurs in the bottom layer from the $\tau$ multiples of these inputs. Adjoin to the bottom space the images of the fixed-point inputs ($B_v,T$ or $S$), obtaining $B_0'$ of dimension 15 for $D$, 14 for the transpose. The extra top input $q$ of the transpose is allowed to range over the augmentation ideal at first. Its top image lies in $B$.

To bound the bottom contribution beyond the top rank, consider only relations in this enlarged top matrix. Compute a binary basis for its kernel. For each relation take its bottom correction for each $b=1+[i]$, $i\in W$ nonidentity. For the transpose append the coordinates of $\bar b q$ as auxiliary entries to this correction. These vectors span every possible joint correction and constraint, by bilinearity in the relation and $b$. Add them to $B_0'$ with zero auxiliary entries on $B_0'$. For the transpose also add all bottom vectors from $q'$ of augmentation zero. Keep only the subspace with auxiliary entries zero, by subtracting the rank of the auxiliary projection from the total rank. This allows different parameters in linear combinations and therefore gives an upper bound. For $D$ the result has dimension 15. For the transpose it has dimension 14 before adding the case $\operatorname{aug}(q')=1$. A representative for that case is obtained with $q'=1$. Its bottom vector adds one dimension **even modulo orbit constants**. Since such a $q'$ occurs, subtracting ordinary inputs to cancel its top part gives exactly this extra dimension. Both full radical ranks are therefore $13+15=28$.

For maximal orders use the general rule
$$
 \operatorname{rank}_M D =
 \dim\left(\operatorname{im}D_R\bmod \text{doubled orbit indicators}\right)
 +\operatorname{rank}(D\text{ on orbit constants modulo }2).
$$
Indeed $M$ is generated by $R$ and integral orbit indicators. The image of $R$ vanishes on residue reduction, the orbit constants map to orbit constants, and the kernel of $R/2R\to M/2M$ consists exactly of doubled orbit indicators. This also proves $\operatorname{rank}_M D\le\operatorname{rank}_R D$ by applying $D_R$ to the doubled indicators of the source. The same statements hold for the transpose. Here the last summand is 9 for $D$ and $l+1$ for the transpose by the orbit incidences. Modding out the doubled indicators in the bottom layer leaves $15-9$ dimensions for $D$ and $15-(l+1)$ for the transpose. Strong.py checks both upper and lower bounds, the latter from $B_0'$ and the one extra transpose vector. This gives 28 again.

## A rational certificate in dimension 72

Here is the analytic step with all the finite arithmetic isolated. This is the lattice case of the [Cohn–Elkies method, Theorem 3.1](https://arxiv.org/abs/math/0110009). We seek a convenient exact certificate for the lattice above and make no claim to a record packing bound. For related use of short elements in enumeration see the [Hunter–Pohst theorem as stated in Theorem 4](https://arxiv.org/abs/1711.10843).

Put $t=\pi\|x\|^2$. For the Fourier transform with kernel $\exp(-2\pi i x\cdot y)$, functions $p(t)e^{-t}$ transform into $q(t)e^{-t}$ with the polynomial action
$$
 t^j\longmapsto j!L_j^{35}(t)
 =\sum_{i=0}^j(-1)^i\frac{j!}{i!}\binom{j+35}{j-i}t^i .
$$
Indeed expand the Gaussian with parameter $1-s$ at $s=0$. Its transform is $(1-s)^{-36}\exp(-t/(1-s))$. After removing $e^{-t}$, expand $\exp(-ts/(1-s))$ and use the binomial series.

Set $X_j=30+7j+\lfloor j^2/16\rfloor$ for $1\le j\le16$, and take $Y=(30,X_1,\ldots,X_{15})$. Our polynomials have the form
$$
 p(t)=(30-t)\prod_j(t-X_j)^2 u(t),\qquad
 q(t)=\prod_j(t-Y_j)^2 z(t).
$$
Use the 33 undetermined coefficients of $u$ in ascending order. Form 32 linear equations from the value and first derivative of the transform at the 16 entries of $Y$. Eliminate in the first 32 columns in order, taking the first available nonzero pivot, and back substitute with last coefficient one before rescaling to integers with $u(0)>0$. Polynomial division gives $z$. The explicit integer lists in Design.lean suffice independently of the method of finding them.

The following checks are exact. Both polynomials have degree 65, the indicated transform sends $p$ to $q$, and the following three polynomials have nonnegative coefficients.
$$
 u(30+t),\qquad z(16+t),\qquad (1+t)^{33}z(16/(1+t)).
$$
The last two cover $[16,\infty)$ and $(0,16]$ respectively, with zero included by continuity. Thus $p(t)\le0$ for $t\ge30$ and $q(t)\ge0$ for $t\ge0$. Both constant terms are positive and
$$
 (30\cdot106\cdot1000)^{36}p(0)<(333\cdot9541)^{36}q(0).
$$
For $\pi>333/106$ one can use Machin's identity $16\arctan(1/5)-4\arctan(1/239)=\pi$ with four alternating terms for the first arctangent and the upper bound $1/239$ for the second.

Let a rank-72 Euclidean lattice have shortest nonzero length $\lambda$ and covolume $V$. Scale by $\sqrt{30/\pi}/\lambda$. Poisson summation on the scaled lattice gives
$$
 q(0)\lambda^{72}/((30/\pi)^{36}V)\le p(0).
$$
Indeed all terms on the Fourier side are nonnegative and all terms except the origin on the original side are nonpositive. Hence
$$
 \lambda^2\le (30/\pi)(p(0)/q(0))^{1/36}V^{1/36}
 <(9541/1000)V^{1/36}.
$$

## Proof of Theorem 1

Apply this bound to $\Lambda$. For each row the integer check is
$$
 9541^{72}\cdot73\cdot 2^{a+2(c-1+v_*)}\cdot157^{32}<(1000B)^{72}.
$$
The largest $B$ is 1755. The same check with 36 throughout gives 1789 in the worst case. Take a shortest nonzero $x$. The definition of $\Lambda$ gives $y$ and the incidence identities give its squared length and inverse relation. Each is nonzero and of trace zero, hence nonrational. Since 73 is prime each generates its field.

For $p=3,5$ the index of $\Lambda$ in the trace-zero integers is a power of two. Thus $x$ divisible by $p$ in the integers would imply $x/p\in\Lambda$, contradicting minimality. Divisibility of $y$ would imply that of $4x$. Because the trace is zero and $p\nmid73$, neither reduction can be scalar. Each therefore generates the residue field of prime degree. The reductions of their monic minimal polynomials are irreducible. At 2 all conjugates have positive valuation, which gives the claimed reductions. This completes the proof.

## From the lattice bound to two integer polynomials

For $f(T)=\sum_{j=0}^{73} f_j T^{73-j}$ we have $f_0=1,f_1=0$. On $|T|=r$, the arithmetic-geometric mean inequality for squared distances to the conjugates and the trace-zero identity give
$$
 |f(T)|\le (r^2+B/73)^{73/2}.
$$
Use Cauchy's bound with $r^2=(73-j)B/(73j)$, evaluating at zero for $j=73$. This gives
$$
 |f_j|^2\le C(B,j)=\frac{B^j73^{73-j}}{j^j(73-j)^{73-j}},
$$
with $0^0=1$. For $g$ use $2B$. The identity $g_2=2 f_2$ follows by applying $D^{\mathsf T}D$ to the bilinear sum of squares without complex conjugation and using trace zero.

Let $E=(e_1,\ldots,e_c)$ be the decreasing list of orbit sizes for the chosen side. Define
$$
 d_E(j)=\min\{i:e_1+\cdots+e_i\ge j\}.
$$
Over a sufficiently large unramified extension at 2 the polynomial factors over the inertia orbits. Each monic factor of degree $e_i$ has all nonleading coefficients divisible by 2, by positive valuations of the roots and the integral value group of the unramified base. A term of degree deficit $j$ needs at least $d_E(j)$ nonleading factors. Thus $2^{d_E(j)}\mid f_j$ on the point side and likewise for $g_j$ on the line side.

As a further check on candidate polynomials, each pair of distinct components of sizes $e_i,e_h$ contributes at least $\min(e_i,e_h)$ to the valuation of the power basis index. Indeed each of the $e_i e_h$ cross differences has valuation at least $1/\max(e_i,e_h)$, and the valuations of the within-component indices are nonnegative. This uses the discriminant product formula after unramified base extension. Accordingly the index entries in height.json are the lower bounds $\sum_i(i-1)e_i$, with indices starting at one.

For $2\le j\le73$ we check
$$
 4C(B,j)<(2^{d_E(j)}3^k)^2,
 \qquad 4C(2B,j)<(2^{d_{E'}(j)}3^l)^2
$$
for the point and line lists $E,E'$ in each row. Thus a residue modulo the indicated power of 3, divided by the known power of 2 in that residue ring, has a unique centered lift after scaling back by the power of 2. Crucially, the $a=226$ lists minimize both required divisibility exponents for **every** $j$ among the eleven rows. Its height bounds are also the largest. This proves that $B=1755$, $k=106$, $l=129$ work without the profile. With just the general rank bound the same procedure works with $B=1789$, $k=107$, $l=129$.

## Proof of Theorem 2 and implementation

Use a primitive 293rd root $\zeta$ in the unramified extension of $\mathbf Q_3$ of degree 292. The order of 3 modulo 293 is 292 by direct enumeration. For $H=\langle3^{73}\rangle$ take
$$
 \eta_i=\sum_{h\in H}\zeta^{3^i h}\qquad (i\bmod 73).
$$
Arithmetic Frobenius $\phi$ advances the index by one. The periods have trace $-1$ and trace Gram matrix $293I-4J$. Indeed for the full cyclotomic trace every nonzero exponent gives $-1$ and exponent zero gives 292. On equal cosets four of the sixteen sums of two exponents vanish since $-1\in H$. Divide the full trace by four. The determinant $293^{72}$ is a 3-adic unit, so these integral elements form a basis of the degree-73 integer ring locally.

In this basis multiplication is cyclic convolution on 293 exponents, subtracting the coefficient at zero from every coset coefficient since the sum of all 293 roots is zero. Recover.py packs a convolution into integer multiplication with base a power of two greater than $293M^2$ for modulus $M$. This prevents carries between coefficient slots. It checks against direct multiplication and the trace matrix.

Given the 73 coordinates of $x$ modulo $3^k$, choose arbitrary integral lifts and take traces of powers for Newton's identities. Characteristic polynomial coefficients are integral polynomials in the coordinates, by the multiplication matrix, so they agree modulo $3^k$ for every choice of lifts. To allow for divisions by $j$ compute the lifted traces with 34 additional ternary digits, losing at most $v_3(j!)$ by step $j$ and $v_3(73!)=34$ overall. These extra digits require no extra input. Recover $f$ by the centered procedure.

Now $f'(x)$ is a unit at 3. Lift the same root from $3^k$ to $3^l$ using $f$, uniquely by Hensel's lemma. The code computes the inverse derivative modulo 3 by finite-field exponentiation and doubles its precision by Newton iteration. One root correction suffices since $l\le2k$.

Number the point conjugates by $\phi^i x$. To find a line use multiplication by a root of $T^3+wT+1$ on the basis consisting of one, the root and its square. Starting from the first basis vector this sends
$$
 (a,b,c)\longmapsto(c,a+wc,b).
$$
Take the negatives of the exponents giving last coordinate zero, since arithmetic Frobenius is inverse to geometric Frobenius. The resulting set is
$$
 S=\{0,10,19,37,42,58,66,70,72\}.
$$
Its translates give all lines. The initial point can always be sent to the first coordinate vector by multiplication in $\mathbf F_{512}^\times$, commuting with the specified Frobenius matrix. Thus $y$ in a suitable embedding is $\tfrac12\sum_{i\in S}\phi^i x$. Apply the same trace and centered reconstruction at precision $l$ to this element. This proves Theorem 2.

## Reproduction and verification boundary

Unpack HalfSums.zip and run

    python -B replay.py

Use Python 3.11 or later with the standard library and Lean 4.33.1 with Lake and leanchecker on the path. The options --data-only and --lean-only separate the checks. The code verifies the manifest and works in a fresh temporary directory. The dyadic input pairs.json is included byte for byte from [the previous archive](https://isitsolved.com/journal/c94e070208a3). To regenerate that input use Pairs.py there.

* Pure.py, Radical.py, Weak.py, Strong.py and Deep.py check the local matrix computations and different arithmetic. Design.py with Cert.py regenerates density.json and Design.lean. Height.py and Tables.py generate height.json and Rows.lean. The two tables in height.json use first the general bound and then the refined one. Coefficient triples store the integer bound, required power-of-two exponent and sufficient ternary precision. The first two coefficients are prescribed separately.
* Call uniform(a) in Recover.py with the period coordinates in increasing order. For a known row one can use reconstruct(a,row) with an entry of the second table. The output lists coefficients in descending degree order. Rejection excludes that input for the stated bounds. Successful reconstruction alone does not certify the Galois group or identify the target field.
* The test in example.json uses $4(\eta_0-\eta_1)$ in the **cyclic** degree-73 subfield of the 293rd cyclotomic field. This control has squared lengths 9376 and 18752 and uses its own bounds and precisions 117 and 140. The radical condition holds because the point and line elements are multiples of four and two respectively. The test compares reconstruction with higher precision, checks both root equations and exercises lifting from 106 to 129 separately. There is no PSL(3,8) example in the archive.
* Lake builds six modules. Density verifies the coefficient signs after substitution, Fourier polynomial relation and rational inequalities. Bounds verifies the Smith count inequalities, different arithmetic, eleven-row height and precision tests, common worst-case comparison and uniqueness of centered representatives. Cyclic uses Field8 from the previous archive to check the two cubics, the two 73-cycles by normalized triples, the sign convention for the nine shifts, their difference multiset, the resulting composition on integer coordinates and the modular period calculation. The replay audits 25 named theorems and runs leanchecker on all six modules. The lattice and local field arguments, Fourier analysis, global arithmetic inputs and Python algorithms are outside these Lean proofs.

A defining polynomial for the target, an independent proof of its group and a full formalization of the global inputs remain outstanding.
