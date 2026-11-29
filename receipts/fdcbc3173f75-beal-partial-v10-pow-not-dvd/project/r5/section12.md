## 12. Research round 5 (version 8): local obstructions, root numbers and the profile of a counterexample

Round 5 is theoretical. It asks which constraints on a counterexample in the six remaining signatures are *local*, that is, congruences and $\ell$-adic conditions. It proves the complete list of them, and on the Mordell curves of §10.6 it separates what is local (the root number) from what is not (the rank). The computations are small checks of the theorems, and the congruence theorems are proved in Lean.

### 12.1 T1: with the base fixed, only the prime 13 obstructs {3,4,p}

In $\{3,4,p\}$, let $b$ be the base of the $p$-th power. Over $\mathbb Z$ the three orders become $X^3+Y^4=b^p$ (from $A^3+B^4=C^p$ and $A^3+C^p=B^4$) and $X^3-Y^4=b^p$ (from $B^4+C^p=A^3$), with $X,Y$ not both divisible by any prime.

**Theorem 12.1.** Let $K\ne0$ be an integer, $\varepsilon=\pm1$ and $\ell$ a prime. The equation $X^3+\varepsilon Y^4=K$ has a solution in $\mathbb Z_\ell$ with $X,Y$ not both divisible by $\ell$, except exactly when $\ell=13$ and $K\equiv7$ ($\varepsilon=+1$) or $K\equiv6$ ($\varepsilon=-1$) modulo 13.

*Proof.* Let $\ell\ge5$. A solution mod $\ell$ with $(X,Y)\not\equiv(0,0)$ is a smooth point, because $3X^2$ and $4Y^3$ do not both vanish, so it lifts to $\mathbb Z_\ell$ by Hensel's lemma. If $\ell\mid K$, the point $(X,Y)=(-\varepsilon,1)$ is such a solution. If $\ell\nmid K$, put $d_3=\gcd(3,\ell-1)$ and $d_4=\gcd(4,\ell-1)$. By the Jacobi-sum formula (Ireland–Rosen, Ch. 8), the number $N$ of solutions mod $\ell$ satisfies $|N-\ell|\le(d_3-1)(d_4-1)\sqrt\ell$. So $N>0$ unless $\sqrt\ell\le(d_3-1)(d_4-1)$. That needs $d_3=3$, $d_4=4$ and $\ell\le36$, that is $\ell\equiv1\pmod{12}$ and $\ell\le36$, which leaves only $\ell=13$; counting mod 13 gives the two exceptions.

For $\ell=2$: cubing is a bijection of $\mathbb Z_2^\times$. Take $Y\in\{0,1\}$ with $K-\varepsilon Y^4$ odd and let $X$ be its cube root.

For $\ell=3$: the fourth powers of units are exactly $1+3\mathbb Z_3$, since squaring is an automorphism of $1+3\mathbb Z_3$. Take $X\equiv K-\varepsilon\pmod 3$. Then $K-X^3\in\varepsilon(1+3\mathbb Z_3)$, so $K-X^3=\varepsilon Y^4$ for a unit $Y$. $\square$

So congruences remove one class of $b$ mod 13 per order, and nothing else:

| $p$ | $A^3+B^4=C^p$, $A^3+C^p=B^4$ | $B^4+C^p=A^3$ |
|---|---|---|
| 13 | $b\not\equiv7$ | $b\not\equiv6$ |
| 17 | $b\not\equiv11$ | $b\not\equiv2$ |
| 19 | $b\not\equiv6$ | $b\not\equiv7$ |
| 23 | $b\not\equiv2$ | $b\not\equiv11$ |

**Check by a logic network.** Take $b\le10\,000$, $p\in\{13,17,19,23\}$, both signs, and the label "some prime $\ell\le47$ obstructs". Its mutual information with $b$ mod 13 is $0.271$ nats; with $b$ mod $\ell$ for every other prime $\ell\le43$ it is at most $2.2\cdot10^{-5}$. A logic-gate network on ($b$ mod 13, $p$, sign) learns a circuit that is exact on all $b\le20\,000$, half of them unseen in training. Its truth table flags exactly the 8 cases of the table above.

### 12.2 T1b: the complete list of one-variable local obstructions

Fix one variable $V$ of an order $A^x+B^y=C^z$ and let the other two vary, with exponents $e_1,e_2$.

The argument of Theorem 12.1, with $d_i=\gcd(e_i,\ell-1)$, shows where obstructions can occur. Unless $\ell$ is 2, 3 or a prime dividing $e_1e_2$, they need $\ell\le\bigl((d_1-1)(d_2-1)\bigr)^2$.
- We tested every prime up to that bound exhaustively mod $\ell$ (`t1_profile.py`).
- At $\ell=2$, $\ell=3$ and the primes dividing $e_1e_2$, we decided $\ell$-adic solvability exactly, modulo $\ell^{2v+1}$ with $v=\max(v_\ell(e_1),v_\ell(e_2))$ (`t1_padic_check.py`). That modulus suffices by Hensel's lemma applied to a free variable that is a unit. None of the 156 cases has an obstruction.
- The residue 0 is never forbidden: the free exponents are coprime, so $U^{e_1}=\mp W^{e_2}$ always has a solution in units.

**Theorem 12.2 (complete local profile).** For a solution of each order, every variable avoids the residues in Table 12.1. These are the only local obstructions on a single variable. If $V$ avoids them, the equation in the other two variables has primitive solutions in every $\mathbb Z_\ell$ and in $\mathbb R$.

**Table 12.1.** Forbidden residues; "—" means no local obstruction.

| order | $C$ | $A$ | $B$ |
|---|---|---|---|
| $A^3+B^4=C^{13}$ | mod 13: 7 | mod 53: 5, 8, 10, 20, 26, 34, 41, 47, 51 | mod 79: 25, 54 |
| $A^3+B^{13}=C^4$ | mod 79: 25, 54 | mod 53: 2, 6, 12, 19, 27, 33, 43, 45, 48 | mod 13: 7 |
| $A^4+B^{13}=C^3$ | mod 53: 2, 6, 12, 19, 27, 33, 43, 45, 48 | mod 79: 25, 54 | mod 13: 6 |
| $A^3+B^4=C^{17}$ | mod 13: 11 | mod 137: 33, 42, 44, 45, 92, 93, 95, 104 | mod 103: 15, 49, 54, 88 |
| $A^3+B^{17}=C^4$ | mod 103: 15, 49, 54, 88 | mod 137: 33, 42, 44, 45, 92, 93, 95, 104 | mod 13: 11 |
| $A^4+B^{17}=C^3$ | mod 137: 33, 42, 44, 45, 92, 93, 95, 104 | mod 103: 15, 49, 54, 88 | mod 13: 2 |
| $A^3+B^4=C^{19}$ | mod 13: 6 | mod 229: 31, 32, 166 | — |
| $A^3+B^{19}=C^4$ | — | mod 229: 63, 197, 198 | mod 13: 6 |
| $A^4+B^{19}=C^3$ | mod 229: 63, 197, 198 | — | mod 13: 7 |
| $A^3+B^4=C^{23}$ | mod 13: 2 | mod 47: 2, 4, 16, 21, 28; mod 139: 52, 99, 127; mod 277: 90, 191, 273 | mod 139: 12, 16, 41, 51, 88, 98, 123, 127; mod 277: 80, 91, 186, 197 |
| $A^3+B^{23}=C^4$ | mod 139: 12, 16, 41, 51, 88, 98, 123, 127; mod 277: 80, 91, 186, 197 | mod 47: 19, 26, 31, 43, 45; mod 139: 12, 40, 87; mod 277: 4, 86, 187 | mod 13: 2 |
| $A^4+B^{23}=C^3$ | mod 47: 19, 26, 31, 43, 45; mod 139: 12, 40, 87; mod 277: 4, 86, 187 | mod 139: 12, 16, 41, 51, 88, 98, 123, 127; mod 277: 80, 91, 186, 197 | mod 13: 11 |
| $A^3+B^5=C^7$ | mod 31: 14, 17 | mod 71: 2, 18, 33, 38, 53, 69 | mod 43: 18, 19, 24, 25 |
| $A^3+B^7=C^5$ | mod 43: 18, 19, 24, 25 | mod 71: 2, 18, 33, 38, 53, 69 | mod 31: 14, 17 |
| $A^5+B^7=C^3$ | mod 71: 2, 18, 33, 38, 53, 69 | mod 43: 18, 19, 24, 25 | mod 31: 14, 17 |
| $A^3+B^5=C^{11}$ | mod 31: 10, 21 | — | mod 67: 4, 11, 21, 46, 56, 63 |
| $A^3+B^{11}=C^5$ | mod 67: 4, 11, 21, 46, 56, 63 | — | mod 31: 10, 21 |
| $A^5+B^{11}=C^3$ | — | mod 67: 4, 11, 21, 46, 56, 63 | mod 31: 10, 21 |

All 57 entries are theorems in Lean (`BealCongr.lean`, §12.6), for example
> `cong_3_4_13_C_mod13 : A ^ 3 + B ^ 4 = C ^ 13 → C % 13 ∉ [7]`.

They hold for all natural numbers, without coprimality. Per variable, the allowed fraction of residues is between 0.83 and 1. So local conditions thin a search (the wheel of §10.1 already uses them) but cannot exclude any of the six signatures.

### 12.3 T2: root numbers of the Mordell curves; parity is local, rank 0 is not

Let $p=6m+r$ with $r\in\{1,5\}$. Take a solution of $\{3,4,p\}$ in which $b$ is the base of the $p$-th power, $a$ the base of the cube and $d$ the base of the fourth power. It gives the point $(\pm a/b^{2m},\,d^2/b^{3m})$ on $E_k:\ Y^2=X^3+k$, where $k=s\,b^r$, with $s=+1$ for the first two orders and $s=-1$ for the third (Lean: `mordell_i`–`mordell_iii`).

**Lemma 12.3.** This point has infinite order.

*Proof.* By the Nagell–Lutz theorem, every torsion point of $E_k$ other than $O$ has integer coordinates, since $k\in\mathbb Z$. Here $X=\pm a/b^{2m}$ with $b\ge2$, $m\ge1$ and $\gcd(a,b)=1$, which is not an integer. $\square$

**Theorem 12.4 (root number).** Let $b\ge2$, $s=\pm1$, $r\in\{1,5\}$, $k=s\,b^r$, and let $w$ be the global root number of $E_k$. Put:
- $b_0$ = the part of $b$ prime to 6, and $\left(\frac{-1}{b_0}\right)=(-1)^{(b_0-1)/2}$;
- $\displaystyle\chi(b)=\prod_{p\ge5,\ v_p(b)\equiv2,4\ (\mathrm{mod}\ 6)}\left(\frac p3\right)$.

Then
$$w=-W_2(k)\,W_3(k)\left(\frac{-1}{b_0}\right)\chi(b),$$
where $W_\ell(k)$ is the local root number at $\ell$. It depends only on the class of $k$ in $\mathbb Q_\ell^\times/\mathbb Q_\ell^{\times6}$ (24 classes at 2 and 36 at 3; the table is in `r5/t2_local.txt`). In particular $W_2(k)=-1$ for odd $k$, and $W_3(k)=-1$ exactly when $3\nmid k$ and $k\equiv5,7\pmod 9$. So for $\gcd(b,6)=1$:
$$w=\left(\frac{-1}{b}\right)\varphi(k)\,\chi(b),\qquad \varphi(k)=-1\text{ if }k\equiv5,7\ (\mathrm{mod}\ 9),\ \text{else }+1.$$

*Proof.* We have $w=w_\infty\prod_\ell w_\ell$ with $w_\infty=-1$, and primes of good reduction contribute 1.

Let $\ell\ge5$ divide $k$. The reduction is additive and potentially good. Since $\Delta=-432k^2$, the semistability defect is $e=12/\gcd(12,v_\ell(\Delta))=6/\gcd(6,v_\ell(k))$. Rohrlich's formula (Rohrlich 1993) gives $w_\ell=\left(\frac{-1}{\ell}\right)$ for $e\in\{2,6\}$, $w_\ell=\left(\frac{-3}{\ell}\right)$ for $e=3$, and $w_\ell=1$ for $e=1$.

Since $r$ is prime to 6, $\gcd(6,v_\ell(k))=\gcd(6,v_\ell(b))$. So an odd $v_\ell(b)$ gives $\left(\frac{-1}{\ell}\right)$, $v_\ell(b)\equiv\pm2\pmod 6$ gives $\left(\frac{-3}{\ell}\right)=\left(\frac\ell3\right)$, and $6\mid v_\ell(b)$ gives 1. Over the $\ell$ with $v_\ell(b)$ odd, the product of $\left(\frac{-1}{\ell}\right)$ is the Jacobi symbol $\left(\frac{-1}{b_0}\right)$.

$E_k$ and $E_{ku^6}$ are isomorphic over $\mathbb Q_\ell$, so $W_2$ and $W_3$ depend only on the sixth-power class of $k$. We computed them with PARI's `ellrootno(E, ℓ)` on one representative of each class; closed forms are in Liverance (1995). $\square$

**Corollary 12.5.**
1. $w$ is not periodic in $b$. For example $289=17^2$ and $361=19^2$ are both $\equiv1\pmod{72}$, but $\chi(289)=-1$ and $\chi(361)=+1$, so $w(E_{\pm b^5})$ is $-1$ for $b=289$ and $+1$ for $b=361$. For $b$ prime to 6 with no prime exponent $\equiv\pm2\pmod6$ (for example $b$ squarefree), $w$ depends only on $b$ mod 36.
2. Among $b\le20\,000$, the share with $w=+1$ is 0.47, 0.45, 0.53 and 0.55 for $(s,r)=(+,1),(+,5),(-,1),(-,5)$.
3. If a solution with base $b$ exists, $E_k$ has positive rank (Lemma 12.3), so $L(E_k,1)=0$ (Kolyvagin). Then either $w=-1$, or $w=+1$ and the analytic rank is at least 2. When $w=-1$, no descent can exclude $b$: by the 2-parity theorem (Monsky 1996; Dokchitser–Dokchitser 2010), the $2^\infty$-Selmer corank is odd, so 2-descent always leaves rank $\ge1$ open. This is the case for 13,419 of the 26,880 curves for $p=23$ (§11.2).

**Checks.**
- On all 27,566 curves of §10.6 and §11.2 ($p=31,29,23$), the formula of Theorem 12.4 agrees with `ellrootno`, and the simplified form agrees on all 9,186 curves with $b$ prime to 6.
- On the 24,639 curves whose rank is determined by 2-descent, $(-1)^{\mathrm{rank}}=w$ in every case. On the 2,927 curves with a rank interval $[r_0,r_0+2]$, $w=(-1)^{r_0}$.

**Is rank 0 a local property?** The parity of the rank is local, by Theorem 12.4. The data say that rank 0 itself is not. We used the 10,644 curves for $p=23$ with $w=+1$ and rank determined by 2-descent; 186 of them have rank 2.
- *Classes.* Take the 24 classes ($s$, $b$ mod 72) with $b$ prime to 6, $\chi(b)=1$ and $w=+1$. Rank-2 curves spread over them as if at random: 18 classes contain both ranks, against 19.4 expected if rank were independent of the class.
- *Mutual information.* Between the rank and $b$ mod $\ell$, it stays at the level of a permutation baseline for every prime $5\le\ell\le43$ ($|z|\le2.5$). It is significant only for the 2-adic data of $b$ ($b$ mod 8: $z=14$) and, weakly, for $\chi$ ($z=7$). The rank-2 rate is 6.0% for $v_2(b)=3$ against 1.4% for odd $b$. So local data change the *probability* of rank 2, as Tamagawa ratios do in 3-isogeny descent (Bhargava–Elkies–Shnidman 2020), but they do not decide it.
- *Logic network.* A network on local features ($b$ mod 8, 9, 5, 7, 13, $\chi$, $s$), trained on $b\le6\,720$, reaches balanced accuracy 0.53–0.60 on $b>6\,720$ (5 seeds), against 0.83–0.87 on its training data. It memorizes and finds no rule.

So neither congruences nor root numbers shortcut the Mordell route. For the half of the values of $b$ with $w=-1$, each curve must be handled on its own (generators, saturation, lattice search, §11.1), and only the Baker bound makes the set of $b$ finite.

### 12.4 O13: the profile of a hypothetical counterexample

Putting the unconditional results of this paper together, a primitive solution in one of the six remaining signatures must satisfy all of the following. Baker's conjecture adds only the upper bound in item 1.
1. **Size.** $C^z$ lies beyond the searched bound: $10^{50}$ for $\{3,4,13\}$ and $\{3,5,11\}$, $10^{48}$ for $\{3,4,p\}$ with $p=17,19,23$, $10^{42}$ for $\{3,5,7\}$ (§10.5, §11.4, §11.6). Under Baker it lies below the bounds of §10.0, between $10^{85.3}$ ($\{3,5,11\}$) and $10^{600.9}$ ($\{3,5,7\}$).
2. **abc quality.** $q=\log C^z/\log\mathrm{rad}(ABC)>1/s$ (Lemma 2.4). This threshold is 1.48 for $\{3,5,7\}$, 1.51 for $\{3,4,13\}$, between 1.56 and 1.60 for $\{3,4,17\},\{3,4,19\},\{3,4,23\}$, and 1.60 for $\{3,5,11\}$. The record is 1.6299.
3. **Congruences.** Every variable avoids its classes in Table 12.1 (Lean).
4. **Mordell curves**, for $\{3,4,p\}$. The base $b$ of the $p$-th power gives a point of infinite order on $E_{\pm b^r}$. So $w(E)=-1$, or $w(E)=+1$ with $L(E,1)=0$; Theorem 12.4 gives $w$ in closed form. For $p=23$ this rules out 10,458 of the 26,880 curves ($b\le13\,441$, both signs), which have rank 0 by 2-descent. It leaves the 13,419 curves with $w=-1$, the 186 of rank 2, and at most 2,817 curves of rank 0 or 2.
5. **Expected number.** In the random model of §11.5 with singular series $\approx1$, the expected number of solutions above the searched bounds is between $2\cdot10^{-20}$ (an order of $\{3,5,11\}$) and $9\cdot10^{-15}$ (an order of $\{3,5,7\}$), about $2\cdot10^{-14}$ in total (§12.5).

### 12.5 O14: expected numbers of solutions

The model of §11.5 counts the values $A^x+B^y$ (density $c\,X^{1/x+1/y}$ with $c=\Gamma(1+\frac1x)\Gamma(1+\frac1y)/\Gamma(1+\frac1x+\frac1y)$). It counts each as a $z$-th power with probability $\approx t^{1/z-1}/z$, which gives $E=c\,(\frac1x+\frac1y)\frac1z\,X_0^{s-1}/(1-s)$ above $X_0$. The local factors at the primes $\ell\le50$ multiply to $1.000$ (to three decimals) in every order. Summed over the three orders of each signature:

| signature | $s$ | searched to | $E$ above the searched bound | $E$ in $[10^6,$ searched bound$]$ |
|---|---|---|---|---|
| $\{3,4,13\}$ | 0.6603 | $10^{50}$ | $7.5\cdot10^{-18}$ | $6.6\cdot10^{-3}$ |
| $\{3,4,17\}$ | 0.6422 | $10^{48}$ | $4.2\cdot10^{-18}$ | $4.5\cdot10^{-3}$ |
| $\{3,4,19\}$ | 0.6360 | $10^{48}$ | $2.0\cdot10^{-18}$ | $4.0\cdot10^{-3}$ |
| $\{3,4,23\}$ | 0.6268 | $10^{48}$ | $6.9\cdot10^{-19}$ | $3.3\cdot10^{-3}$ |
| $\{3,5,7\}$ | 0.6762 | $10^{42}$ | $2.1\cdot10^{-14}$ | $9.5\cdot10^{-3}$ |
| $\{3,5,11\}$ | 0.6242 | $10^{50}$ | $9.6\cdot10^{-20}$ | $3.3\cdot10^{-3}$ |

Even the ranges we searched were expected to hold only about 0.03 solutions in total, so finding none there is weak evidence on its own. What the model shows is the scale: above the searched bounds, a counterexample would be an event of probability about $10^{-14}$, almost all of it in $\{3,5,7\}$.

### 12.6 Lean: BealCongr.lean

`BealCongr.lean` contains the reduction lemma `mod_eq` and the 57 theorems of Table 12.1. It uses no Mathlib, only the core lemmas `Nat.pow_mod`, `Nat.add_mod` and `Nat.mod_lt`. Each proof checks two kinds of finite facts with `decide +kernel` (kernel evaluation, no `native_decide`):
- for each of the two free variables, that its power residue lies in an explicit list ($\ell$ cases each);
- one table over the forbidden set and the two lists, of at most 4,836 cases.

The file compiles with Lean v4.33.1 in 37 seconds on one core. `#print axioms` gives only `propext` and `Quot.sound`.

### 12.7 Summary of round 5

- **Unconditional theorems.** The complete list of local obstructions on one variable in the six remaining signatures (Theorems 12.1 and 12.2, Lean). They are weak: they remove at most 17% of the residues of a variable and exclude no signature.
- **Root numbers.** The root number of every Mordell curve of $\{3,4,p\}$ in closed form (Theorem 12.4, checked on 27,566 curves). The parity of the rank is local; rank 0 is not, and local data only shift its probability.
- **Profile and model.** The profile of a hypothetical counterexample (§12.4), and expected numbers of solutions of about $10^{-14}$ above the searched bounds (§12.5).
- **No signature is settled in this round.** The list of §11.7 stands: 6 explicit signatures under Baker's conjecture, 7 without GRH, and $\{3,3,p\}$ for $p>10^9$.
- **Next.** An explicit lower bound for the canonical height on $Y^2=X^3+k$ would replace the `ellratpoints` step of §11.1 and could finish $\{3,4,23\}$. The 2,817 curves of rank 0 or 2 for $p=23$ need $L(E,1)$.

None of this proves Beal's conjecture.
