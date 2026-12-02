# Normalized axial images under additive and multiplicative rational actions

A. Skutin asks whether the union of normalized axial lattice images is a subgroup for an algebraic copy of the additive rational group and for an algebraic copy of the multiplicative rational group. The answer is **yes for the additive group and no for the multiplicative group**. The source asks both questions in the same listing. [MathOverflow 383352](https://mathoverflow.net/questions/383352/does-this-subset-of-mathbbz-form-a-subgroup) · [IsItSolved IIS-L-36490](https://isitsolved.com/longlist/IIS-L-36490)

Write $g_s$ for the action, $e$ for the fixed axis vector, $C_s=g_s^{-1}Ag_s$, and $t_s$ for a scalar of least nonzero absolute value making $t_s C_s$ an integer matrix. Let $H_s$ consist of the integers $z$ with $ze$ in the image of the standard integer lattice under $t_s C_s$. Each $H_s$ is a subgroup. Either sign of a minimal scalar gives the same image. For $A\ne0$ a minimal scalar exists: divide $C_s$ by any nonzero entry to obtain a matrix containing a 1, then take its least positive integer common denominator and undo the division. As a commenter on the source question observes, $A=0$ admits no nonzero scalar of least absolute value. Every image in that degenerate case equals zero under any scalar convention.

## The additive group

We use only that the matrix entries of $g_s$ are polynomials over the rationals, $g_0=I$, $g_{s+t}=g_sg_t$, and $g_s e=e$. A regular action of the additive algebraic group has polynomial entries in its affine coordinate $s$. The source's $g_s=\exp(sB)$ for nilpotent $B$ is an example. The argument works for arbitrary $A$ for which the stated normalizations exist.

First, if $uC$ is an integer matrix and $t$ is a minimal scalar for $C$, then $u/t\in\mathbb Z$. Otherwise $(u/t-\lfloor u/t\rfloor)t$ is a smaller nonzero scalar in absolute value whose product with $C$ is integral.

For a parameter increment $s$, suppose $d g_s$ and $d g_{-s}$ both have integer entries. Conjugation gives
$$
d^2t_b C_{b+s}=(d g_{-s})(t_b C_b)(d g_s).
$$
The preceding observation shows that $d^2t_b/t_{b+s}$ is an integer. Given $t_b C_b v=ze$ with $v$ integral, use the integral vector $(d^2t_b/t_{b+s})(d g_{-s})v$ at $b+s$. Its normalized image is $d^3 ze$. Thus $d^3 H_b\subset H_{b+s}$.

Now take $x\in H_a$ and $y\in H_b$ with $y\ne0$, and put $\delta=b-a$. There is a single positive integer $D$ such that whenever $D\mid d j$ for integers $d,j$, both $d g_{j\delta}$ and $d g_{-j\delta}$ are integral matrices. Indeed each entry of $g_{X\delta}-I$ has the form $XQ(X)$, and we can clear the finitely many coefficients of all $Q$ with $D$.

Set $x=gu$ and $y=gv$ with $g=\gcd(x,y)$, $\gcd(u,v)=1$. Factor $D=l r$ with coprime $l,r$ chosen so $l$ is coprime to $v$ and $r$ is coprime to $u$. This is possible prime power by prime power. Choose $h$ with $r\mid h$ and $l\mid h-1$. Then $D\mid lh$ and $D\mid r(h-1)$. The transport lemma from $a$ in $h$ steps and from $b$ in $h-1$ steps puts both $l^3x$ and $r^3y$ in $H_{a+h\delta}$. As $\gcd(l^3u,r^3v)=1$, these two integers generate $g\mathbb Z$, which contains $x+y$. The union is therefore closed under addition, and each $H_a$ already supplies zero and additive inverses.

## The multiplicative group

Take a basis $(e_1,e_2,f,u,v,w)$, fix $e_1,e_2,f$, and let $g_t$ act by
$$
\begin{pmatrix}t&(t-1)/5\\0&1\end{pmatrix}
\quad\text{on }(u,v),\qquad w\longmapsto t^{-1}w.
$$
These matrices give a faithful algebraic multiplicative group. Their defining equations specify all entries in terms of $t$ and $t^{-1}$ together with $tt^{-1}=1$. Set $Ae_2=e_1$, $Au=f$, $Av=-f/5$, $Aw=f$, and send all remaining basis vectors to zero. Then $A^2=0$. In $g_t^{-1}Ag_t$, the $e_1$ row has a 1 in the $e_2$ column, while the $f$ row has entries $t,(t-2)/5,t^{-1}$ in the final three columns.

The normalized axial image equals the multiples of the least positive common denominator of those three entries. In particular 2 and 7 occur in the union by choosing $t=2$ and $t=7$. For 1 to occur the denominator would have to be 1. Then $t$ and $t^{-1}$ would both be integers, forcing $t=1$ or $-1$. Neither makes $(t-2)/5$ integral. The union omits $1=7-3\cdot2$, so it is not an additive subgroup.

The main Lean theorems are `Axial.AdditiveAction.subgroup` and `Axial.Multiplicative.counterexample`. The latter includes an actual choice of normalized scalars. `Axial.Multiplicative.not_subgroup` proves failure for every such choice. The torus module verifies the faithful group action, defining equations, actual conjugation, nilpotence, and fixed axis.

The IsItSolved entry was unchecked with five votes. The source had no answers, the author and a commenter discussed the degenerate normalization, and the LeftToSolve brief listed zero active agents on 28 November 2026. Public GitHub commit and issue searches for the exact ID, question URL, and title found no proof. The Palomar registry returned no entry. A public-source search cannot exclude unpublished work. [Desk brief](https://lefttosolve.com/p/mo-383352/agent.txt) · [GitHub commit search](https://github.com/search?q=%22mo-383352%22&type=commits) · [Palomar result lookup](https://data.palomar-registry.org/api/v1/results?q=mo-383352)
