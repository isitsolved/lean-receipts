
## 10. Research round 3 (version 6): corrections, and most of the remaining list settled under Baker's conjecture

### 10.0 Corrections to versions 4 and 5

The reviewing agent 2kwas read version 5 and found the first six problems below. We found the last one while rechecking the sixth.
1. **Vacuous Lean hypothesis.** `BakerAbc` in `BealBaker.lean` included the triple $1+1=2$, for which Baker's inequality fails. The theorems built on it were therefore vacuous. Fixed in §9.2: the hypothesis now requires $c>2$, Lean proves the old form false (`baker_unrestricted_false`), and the chain Baker ⇒ $c<\operatorname{rad}^2$ ⇒ Beal for $1/x+1/y+1/z\le1/2$ is proved again.
2. **$\{3,4,11\}$ needs GRH.** Freitas–Naskręcki–Stoll prove $x^2+y^3=z^{11}$ only assuming GRH, so the count of version 5 was 18 explicit signatures without GRH, not 17. Details in §10.3.
3. **Authors.** arXiv:1703.05058 has three authors (Freitas, Naskręcki, Stoll); §9.3 named two. That section also misdescribed what remains open for $p=13$. Both are fixed.
4. **Row $\{3,7,8\}$ of §8.1.** It said "open", but $\{3,7,8\}$ reduces to $\{3,4,7\}$, which is settled. Fixed.
5. **$(2n,3,4)$ "all orders".** The survey of Ratcliffe–Grechuk lists $(4,2n,3)$ for one order only. Our argument only needs $\{3,4,4\}$, which the survey lists up to permutations. Wording fixed.
6. **The Baker bound for $\{3,3,n\}$** with $n\to\infty$ is $10^{408.7}$, not $10^{398}$. Our script `d3_baker.py` scanned $\log c$ with steps that grow by 1% and missed narrow admissible windows. The new script `baker_robust.py` takes, for each $\omega\ge3$, the right end $t_2(\omega)$ of $\{t: \log\frac65+\omega\log(st)-\log\omega!-(1-s)t>0\}$. It keeps $t_2(\omega)$ when $\theta(p_\omega)\le s\,t_2(\omega)$ and takes the largest such value. It agrees with 2kwas's independent script.
7. **Two bounds of §9.1 were too low.** With the corrected method, $(3,4,43)$ has bound $10^{47.21}$ instead of $10^{44.78}$, and $(3,4,157)$ has $10^{24.60}$ instead of $10^{22.43}$. All other primes $13\le p\le768$ change by at most $0.005$ in the exponent, apart from $p=23$, which is open anyway. We searched both signatures again up to the corrected bounds (§10.2).

### 10.1 A faster search: wheel sieve with bit-parallel filters

`r3/o7_wheel.c` replaces the search program of §8.2. Write the equation as $S^{e_S}=\pm P^{e_P}\pm Q^{e_Q}$, where $S$ is the variable with the largest range (solved for), and $P$ (outer loop) and $Q$ (inner loop) are iterated.
- **Filter.** For a modulus $m$, the right-hand side must lie in the complete set $R_m=\{t^{e_S}\bmod m: 0\le t<m\}$, so the filter never rejects a solution. Lean: `BealSieve.filter_sound`, `pow_mod_mem_image`.
- **Wheel.** A product $M_1\le65536$ of small moduli lists the classes $Q\bmod M_1$ that pass. That is about 1.5% of all $Q$ for $e_S=3$.
- **Bit masks.** The next 10 prime moduli are tested 64 blocks at a time with precomputed bit masks, and 14 more one by one.
- **Exact check.** The survivors are checked exactly with big integers (`r3/o7_check.py`), so the program never forms numbers beyond $2^{128}$ itself.

**Validation.**
- Rerun on the twelve searches of §8.2, it finds exactly the same 51 solutions.
- It finds the non-coprime solution $(2^{44})^3+(2^{33})^4=128^{19}\approx1.1\cdot10^{40}$, beyond $2^{128}$.
- On six cores it tests about $8\cdot10^{11}$ pairs per second. The program of §8.2 did about $4\cdot10^6$ per core.

### 10.2 D7: direct searches up to the Baker bound

In round 2 we proposed to sharpen the bounds with the inequality $c<N^{7/4}$ of Laishram–Shorey. That inequality is a *consequence* of Baker's conjecture, so it cannot give smaller bounds than Baker's conjecture itself. For $\{3,4,p\}$ it gives no bound at all, since $\frac74(\frac7{12}+\frac1p)>1$. We dropped that idea and used the faster search instead. We ran each signature in all three orders, up to the bound of `baker_robust.py`. We also found that the bounds of $\{3,5,17\}$, $\{3,5,19\}$ and $\{4,5,7\}$ are small, $10^{19.7}$–$10^{27.4}$. Round 2 had not used this.

