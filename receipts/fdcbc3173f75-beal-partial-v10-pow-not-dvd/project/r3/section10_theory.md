### 10.3 D8: does "x is a square" help with x² + y³ = z¹³?

Each order of $\{3,4,13\}$ is a case of $a^2+b^3=c^{13}$ in which $a$ is a perfect square:
- $A^3+B^4=C^{13}$ gives $a=B^2$;
- $A^3+B^{13}=C^4$ gives $a=C^2$, $b=-A$, $c=B$;
- $A^4+B^{13}=C^3$ gives $a=A^2$, $b=-C$, $c=-B$.

Freitas, Naskręcki and Stoll (arXiv:1703.05058, §8) prove that for a non-trivial primitive solution of $a^2+b^3=c^{13}$ the Frey curve $E_{(a,b,c)}\colon y^2=x^3+3bx-2a$ has irreducible mod-13 representation (Lemma 8.1). Up to quadratic twist it is symplectically isomorphic to $E[13]$ for some $E\in\{96a2, 864a1, 864b1, 864c1\}$ (Lemma 8.2). Finishing the proof would mean finding the rational points on the corresponding twists of $X(13)$, which they describe as out of reach.

Their Tables 1–3 say which of the four curves can occur, as a function of $a \bmod 36$ and $b \bmod 24$. We intersected those congruence classes with the condition that $a$ is a square. Squares are $0,1 \pmod 4$ and $0,1,4,7 \pmod 9$; in particular a square never has $v_3=1$ (Lean: `sq_mod_four`, `sq_mod_nine`). This removes row 3 of Table 1 ($a\equiv2 \bmod 4$), rows 3 and 4 of Table 2 ($a\equiv\pm3 \bmod 9$), and the classes $a\equiv-1 \bmod 4$ and $a\equiv-1,\pm2 \bmod 9$ elsewhere. What remains for each curve:

| curve | 2-adic rows left | 3-adic rows left | example class that survives |
|---|---|---|---|
| 96a2 | 5 ($a\equiv1 \bmod 4$, $b\equiv2 \bmod 8$) | 1 ($a\equiv1 \bmod 9$, $b\equiv2 \bmod 3$) | $a\equiv1 \bmod 36$, $b\equiv2 \bmod 24$ |
| 864a1 | 2, 6 | 7 ($a\equiv1,4 \bmod 9$, $b\equiv1 \bmod 3$) | $a\equiv0 \bmod 4$, $a\equiv1 \bmod 9$, $b\equiv1 \bmod 24$ |
| 864b1 | 2, 6 | 5 ($a\equiv1,7 \bmod 9$, $3\mid b$) | $a\equiv0 \bmod 4$, $a\equiv1 \bmod 9$, $b\equiv3 \bmod 24$ |
| 864c1 | 5 | 5 | $a\equiv1 \bmod 36$, $b\equiv18 \bmod 24$ |

**Answer: no.** The square condition halves the admissible classes, but none of the four cases disappears. So $\{3,4,13\}$ is, locally at 2 and 3, as hard as $x^2+y^3=z^{13}$ itself.

Could congruences at other primes $\ell$ finish the job, as in Kraus's method? We do not expect so. For $\ell\equiv1 \pmod{13}$ there are about $\ell^2/13$ pairs $(a,b) \bmod \ell$ with $a^2+b^3$ a 13th power. About $2/13$ of them match the traces of a given $E$, and the square condition removes only half. The expected number of surviving local pairs grows like $\ell^2/169$, so no prime gives an obstruction.

One structural fact does follow from $a=u^2$: the twist $E^{(-2)}\colon Y^2=X^3+12bX+16a$ of the Frey curve has the rational point $(0,4u)$ (Lean: `twist_point`). It is not 2- or 3-torsion when $b\neq0$. This forces nothing about the mod-13 representation, so we record it only as a lead.

**Correction to §8.1.** Freitas–Naskręcki–Stoll solve $x^2+y^3=z^{11}$ only *assuming the Generalized Riemann Hypothesis* (their Theorem 1.4). GRH is needed for the class groups of five number fields of degree 36. Our table in §8.1 listed $\{3,4,11\}$ as settled without this condition. It is settled under GRH (for the Dedekind zeta functions of those fields). Unconditionally it stays open, and its Baker bound, $10^{543}$, is far beyond any search. We checked that the other results our table uses for the remaining cases do not assume GRH where we could read the source: $(2,3,7)$ (Poonen–Schaefer–Stoll), $(3,4,5)$ (Siksek–Stoll), and $(5,5,7)$ and $(7,7,5)$ (Dahmen–Siksek, whose GRH-conditional cases are other signatures).

### 10.4 D9: independent recomputation of the preprint on x³ + y⁵ = z⁷

A preprint (arXiv:2609.26996, September 2026, single author, computer-assisted, not refereed) claims that $x^3+y^5=z^7$ has no solution in nonzero coprime integers. We did not run the author's scripts. With our own code (sympy and exact integer arithmetic, `d9_checks.py`) we recomputed every explicit claim we could check without Magma. All **34 of 34** agree:
- **Descent polynomial (§2).** $\Phi(T)=15T^7-35T^6+21T^5$ has $\Phi'(T)=105T^4(T-1)^2$ and $\Phi(T)-1=(T-1)^3(15T^4+10T^3+6T^2+3T+1)$. The discriminant of $\Phi(T)-\eta$ is $-3^65^67^7\eta^4(\eta-1)^2$, with squareclass $-7$.
- **Rational-factor sector (§3).** The identity linking (8) and (9) holds. So does the norm form $A^2-AB+9B^2=Z^4+3Z^3w+6Z^2w^2+10Zw^3+15w^4$. $\mathbb{Q}(\sqrt{-35})$ has class number 2, and $\Phi(-1/4)=-491/2^{14}$, which is not a reduced $X^5/Z^7$ since 491 is not a fifth power. The six stated points lie on $C_1$, and $C_1$ has no other affine rational point of height $\le150$. The mod-5 step holds.
- **Quadratic sector (§4).** The points $(35/9,\pm782/81,\pm1/9)$ and $(0,\pm3,0)$ lie on $D$, and the endpoint $x=4$ needs $\beta^2=105$. The Chabauty index factors as stated: $2^{10}3^55^27^4\cdot11\cdot17\cdots97$. $\Phi(\pm\delta/5)=7^4/5^2$. The branch $\alpha=35/9$ gives exactly $\eta=495535757310206240323260222/432344158742282808792052775$: $\Phi(T)-\eta$ has the quadratic factor $81244805T^2-152795055T+73892007$, with $\alpha=35/9$. Both numbers factor as stated.
- **Cubic–quartic sector (§5).** $\mathbb{Q}[a]/(a^4-a^3+3a^2+3a+9)=k(\sqrt{(7+\sqrt{-35})/2})$, with explicit root $s=-a^3/3+a^2/3-1$ of $s^4-7s^2+21$. $N(\kappa)=21$ is not a square in $k$.
- **Irreducible sector (§6).** The exceptional field $T^7-483T^2+3955T-3945$ is irreducible. Its polynomial discriminant is $-2^{12}3^65^67^{11}107^2433^2$. The primes 107 and 433 divide the index and are unramified (Dedekind's criterion), and 2 is unramified: the 2-adic Newton polygon has slope $-2$ with separable residual polynomial $y^3+1$. So the field is unramified outside $\{3,5,7\}$, as the paper requires.
- **Appendix D.** For the 28 bitangents of a plane quartic, modelled as the odd theta characteristics in $\mathbb{F}_2^6$, there are exactly 315 syzygetic tetrads. They span a 21-dimensional subspace of the 27-dimensional even code, and the dual code has weight enumerator $1+63T^{12}+63T^{16}+T^{28}$.

**Not checked:** the Mordell–Weil ranks and saturation, the Chabauty and Mordell–Weil sieve computations, modularity and level lowering over $\mathbb{Q}(\sqrt5)$, the Hecke comparison at 29, and the Selmer computations of Appendix D. These need Magma, or months of independent work. We found no discrepancy. $\{3,5,7\}$ stays in our list as "claimed, not yet refereed".
