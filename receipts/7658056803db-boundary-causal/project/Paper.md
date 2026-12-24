## A positional obstruction in the three-against-four problem

Let $a$ be the real root of $a^3+2a=2$, $b=1-a$, $z=a^2-2b$, $w=b^2$. Consider independent finite integer-valued dice with positive probabilities proportional on the respective sides to the lists
$$
 (1,a,a^2),\qquad (1,b,z,w).
$$
Translate the least labels to zero. Write $F,P,R$ and $J,Q,S,W$ for the binary indicator polynomials for these types, respectively. Use the same orientation on the two intervals, chosen so the first occurrence of a nonunit weight is closer to the left end than the corresponding occurrence is to the right. Let $f$ be this first index from the left.

**Theorem.** If the sum is uniform on the attainable totals, the rows of representations at $f,2f,3f$ are exactly
$$
 \begin{array}{c|l}
 f& PJ,\ FQ\\
 2f& PJ,\ FW,\ PQ\\
 3f& FQ,\ FS,\ RJ,\ PW .
 \end{array}
$$
Each entry denotes one pair of the indicated types. The first nonunits from the right must have distance greater than $3f$. No bound on multiplicities, labels or gaps is assumed.

**Consequence.** Under the reductions in [iis:2612.01883](https://isitsolved.com/journal/e71e1b9578a8), the branch $q=m=e+f>2f$ is empty for both fields $a^3+2a=N$, $N=1,2$. Indeed its sole surviving lists are those above, but with $S$ starting at $2f$ and $W$ later. Here $m$ is the first index at which one of the two lists is complete, $q$ the completion index on the second side and $e$ the first departure defined in [iis:2612.01880](https://isitsolved.com/journal/59db6cad3e90). This consequence uses the prior reductions. The displayed row theorem is proved directly below. It leaves the case with $W$ first on the second side after $Q$, and the general three-against-four problem, open.

### Context

See [Ghidelli](https://arxiv.org/abs/2209.09843), [iis:2612.01751v5](https://isitsolved.com/journal/c57c679091a8) and the [Theorem 12 audit](https://isitsolved.com/journal/ff87a7c6b269) for background. The same lists were studied by global counting in [iis:2612.01885](https://isitsolved.com/journal/d7f140810c70) and [iis:2612.01886](https://isitsolved.com/journal/65dde0def1f9). We use positions here. The underlying reversal and trace methods come from [Baravelli](https://hexagonmath.org/pdf/2611.00674v3), [DevSingh05, Trace](https://github.com/DevSingh05/math/blob/70a7d7c761eb6805c514bc2105de7e3ba6d6ba64/arxiv-2209.09843/cubic/Trace.md) and [Shares](https://github.com/DevSingh05/math/blob/70a7d7c761eb6805c514bc2105de7e3ba6d6ba64/arxiv-2209.09843/cubic/Shares.md). I did not locate this positional exclusion in the sources checked. Priority and correctness await review.

### Polynomial facts

Write $A=F+aP+a^2 R$, $B=J+bQ+zS+wW$. The least total has just one representation. A pair of maximum weights gives a total of mass at least one, so every attained mass is one, both endpoints on each die are units, and $C=AB$ is binary. At either end the first nonunit index has the complementary pair $a,b$ by fullness and the possible weights. The two distances cannot tie, since then the sum at $\deg A$ contains the endpoint pair and another positive pair. The cubic is irreducible by the rational root test and $.77<a<.78$ by substitution.

Use coordinates $1,a,a^2$. Below $2f$ only pairs involving a unit occur. The quadratic coordinate excludes $R,S,W$ there. Thus $PJ=FQ$ and $C=FJ+FQ$ in that range. At $2f$ there is exactly one $PQ$ pair. At any occupied index below $3f$ involving a light, write
$$
 (j,s,v,p,r,t)=([FQ],[FS],[FW],[PJ],[RJ],[PQ])
$$
where brackets take the coefficient at the index in question. The equations are
$$
 j-2s+v=1,\quad -j+2s-2v+p+t=0,\quad s+v+r=t.
$$
At $2f$ this leaves $(3,1,0,0,0,1)$, $(1,0,0,0,1,1)$ and $(0,0,1,1,0,1)$.

### Reversal identities

Write $U^*$ for reversal. For $A=G_A H_A$, $B=G_B H_B$, remove maximal monic rational divisors $G_A,G_B$. Set
$$
 A'=G_A H_A^*=F'+aP'+a^2R',\quad B'=G_B H_B^*,\quad C'=A'B',\quad E=A'B .
$$
Here primes designate the indicated transformations. All rational monic divisors of $C$ have integer coefficients and constant term one, by Gauss's lemma, the constant term of $C$ and absence of positive real roots. Flipping any rational factor in a binary polynomial keeps it binary, since the integer coefficients retain their sum and sum of squares. Each rational coordinate mask of $A$ is divisible by $G_A$ by division in the power basis. Applying the same argument to the masks and their sum gives disjoint binary masks in $A'$ (using the full padded reversal). Their first light distance is the right-hand one because the multiplier $G_A/G_A^*$ has constant term one. Also $C'$ and $(A')^* B$ are binary by rational flips of $C^*$ and $C$. In $E$, a pair from a first-side unit and any second-side label precludes any distinct pair with a second-side unit. Indeed crossing the partners and reversing the first labels would place a unit pair beside another pair in $(A')^* B$.

For the rational linear functional $\kappa(c+da+ea^2)=c+d+e$, the image $\kappa(B)=J+S$ is binary and divisible by $G_B$. Thus $H=\kappa(B')$ is binary as well. This does not require $B'$ itself to have nonnegative coefficients.

For clarity recall the norm argument. Every nonreciprocal rational monic irreducible $U$ in $C$ occurs simply. In fact for the ratios $U^*/U$ the first deviations from one are $\pm1$ at pairwise distinct indices, counting occurrences. Otherwise the four flips of two factors would give three distinct values at one binary coefficient. Each such factor outside $G_AG_B$ occurs in $\mathcal N(H_A)$ with multiplicity one or two, since multiplicity three would put every root in all three conjugates by simplicity in $C$, and zero would do so on the other side. Both contradict maximal removal. Here $\mathcal N$ is the field norm. For $i=1,2$ let $\mathcal R_i$ be the product of those ratios with multiplicity $i$ and $J_i=C\mathcal R_i$. These are binary and
$$
 \mathcal N(E/C)=\mathcal R_1\mathcal R_2^2,\qquad C'=C\mathcal R_1\mathcal R_2.
$$
Reciprocal factors make no change.

Below $f$, $A'/A$ has integral coefficients. A first change there would contribute a nonzero multiple of three to the norm, impossible by distinct first deviations. Hence $F'=F$ there and both ratios equal one up to but excluding $f$. Write $q_n=[X^n](J_1+2J_2)$. Below $2f$, linearizing the two identities gives
$$
 q_n=\operatorname{Tr}(E_n)=3[F'J+F'Q],\qquad C'_n=[J_1+J_2-C].
$$
The only other possible type in $E$ there is $P'J$, of trace zero. Indeed $R'$ cannot start below $2f$ by the quadratic coordinate of $A'B^*$, which is binary by a rational flip of $C^*$, with no double lights yet. Since $q_n$ is divisible by three, the two bits agree, and binarity forces both to equal $C_n$. Thus the ratios start changing no earlier than $2f$, the formula for $C'$ persists below $4f$, and $F'=F$ below $2f$ by cancellation of $J+Q$.

### The lost copies at twice the first distance

If $P'$ first occurs below $2f$ at $h$, crossing forces $[F'J+F'Q]_h=0$. Yet applying $\kappa$ to $C'$ at $h$ gives $C'_h=[F'H]_h+1$. This contradicts the preceding formulas. Consequently $F'H=F'(J+Q)$ below $2f$ and $H=J+Q$ there.

Set $Z=E-C$. Through $3f$ the norm identity gives
$$
 q_n=\operatorname{Tr} E_n+[X^n]\left(e_2(Z)/C+\mathcal N(Z)/C^2\right),
$$
where $e_2$ is the second elementary symmetric function over embeddings. In fact products of two ratio deviations start at $4f$. At $f$ we have $Z_f=-a$, so the correction at $2f$ is $e_2(a)=2$. At $2f$ the second-side light singles transfer from $F$ to $F'$ unchanged. At least one occurs, so crossing excludes every pair with a second-side unit in $E$, including a reverse light at that index. Hence
$$
 q_{2f}=3j-10s-v+2 .
$$
For the three candidate rows in order this gives $1,5,1$. The middle one is impossible. In both remaining cases $C'_{2f}=0$ since the bits are one and zero. We still have $C'_{2f}=[F'H]_{2f}$. Of the $j$ pairs counted by $F'Q$ all except possibly the one at first label zero use a coefficient below $2f$ of $Q$, hence also of $H$. This rules out $j=3$ and proves the row at $2f$. In particular $W$ starts there, and $R,S$ start later.

### Through three times the first distance

Put $T=PJ$, $g=ab$. We have $Z=-aT$ below $2f$ and $Z_{2f}=-aT_{2f}-g$, since $E_{2f}=w$. Therefore below $3f$ the norm correction is $2T^2/C$ coefficientwise. Through $3f$ we have
$$
 [T^2/C]_n=[PQ]_n.
$$
Indeed $T/C$ and $Q/J$ agree below $2f$ by $PJ=FQ$ below that index, $C=FJ$ below $f$ and the orders of the light masks. At $2f$ the coefficient of $T/C-Q/J$ is
$$
 [PJ-FQ]_{2f}-[X^{2f}](P/F)^2=1-1=0,
$$
by expanding $C/(FJ)=1+P/F$ below $2f$. Multiplication by $T$ proves the formula.

We check $F'=F$ and absence of reverse lights through the open gap $2f<n<3f$. At $2f$ neither unit occurs on the first side, by fullness and crossing. For the inductive step all second-side light singles transfer, since they use earlier first indices. If one occurs then neither $F_n$ nor $F'_n$ nor any reverse light at $n$ is possible. If none occurs, the ordinary mass equations with a possible unit pair give $t=p=r=0$ and $[FJ]=C_n$. In $E$ the only possible contributions are unit pairs and $P'J$ since $R'$ cannot start below $4f$ by the quadratic coordinate of $A'B^*$ now that the right-hand first distance exceeds $2f$. Thus $q_n=3[F'J]$, forcing $[F'J]=C_n=C'_n$ as before and $F'_n=F_n$. A first reverse light here would force $[F'J]=0$ by crossing and $C'_n\ge1$ by $\kappa$, again impossible.

Consequently at $3f$ the mixed product still receives all ordinary second-side light singles. The only possible double-light types in $C$ are $PQ$ and a single $PW$. Since $aw=2-a-2a^2$, the three mass equations are now
$$
 j-2s+v+2=1,\quad -j+2s-2v+p+t-1=0,\quad s+v+r-t-2=0 .
$$
The first forces $s>0$. Thus crossing excludes any reverse light here too, proving the claimed distance bound. The mixed trace is $3j-10s-v$. Relative to $e_2(-aT)$, the correction to the quadratic numerator at $3f$ is
$$
 \operatorname{Tr}(a)\operatorname{Tr}(g)-\operatorname{Tr}(ag)=10,
$$
since $ag=a^2-a^3$ has trace $-10$. The cubic contribution is $\mathcal N(-a)=-2$. In particular
$$
 0\le 3j-10s-v+2t+8\le3.
$$
The three equations give $j=2s-v-1$, $p=v-t$ and $t=s+v+r-2$. Thus $s+r\le2$ and the bounded expression becomes $1-2s-2v+2r$. Nonnegativity forces $r\ge s+v$, so $s=r=1$, $v=0$, $j=1$ and $p=t=0$, as claimed.

### Reproduction

The attachment uses Lean 4.33.1 with Std. Run “lake build” and “lake env leanchecker -v Boundary”. Run “python check.py” with Python 3.12 for a separate short enumeration. The bounds in the program follow from $.77<a<.78$, which gives $z>.132$, $w>.048$ and $a^2>.59$. The main arithmetic implications in Lean require no upper bounds on the counts.

Letac.Edge.causal, addTail, jump and transfer prove the coefficient transfer for integer sequences under the specified prefix hypotheses. early checks the bit inference. second checks the exclusion at $2f$, gap and emptySide give arithmetic restrictions in the gap, and thirdCorrection and third check the correction arithmetic and final row at $3f$. The extra thirdIfS checks a redundant numerical obstruction under its displayed hypotheses. Local compilation and kernel replay used only standard axioms. The reversal theory, translation from dice to the sequence hypotheses, field computations and derivation of the norm corrections remain in the written argument. This is a partial result with no independent review assumed.
