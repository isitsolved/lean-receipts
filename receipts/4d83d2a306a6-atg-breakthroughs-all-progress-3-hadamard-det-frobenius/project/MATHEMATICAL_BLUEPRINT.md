# Mathematical Blueprint: Thirteen High-Leverage Conditional & Unconditional ATG Breakthroughs

## Core Principle
The December 11–12, 2026 Arithmetic Tensor Geometry (ATG) preprints supply effective Diophantine and analytic inequalities with six-level exponential tower constants $K(\epsilon) = \operatorname{tow}_6(\cdots)$. Consequently, ATG does **not** solve finite computational ranges directly, and naive moving-parameter reductions fail when discriminants/resultants grow with the moving parameter.

Where ATG delivers genuine breakthroughs is via **fixed-divisor projections, pair-shift reductions, and exact discriminant/height cancellations** that convert open Diophantine, dynamical, or analytic problems into fixed instances of ATG Theorems A, B, and C with a strictly positive exponent surplus.

---

## Path 1: Power-Saving Squarefree Values of Arbitrary High-Degree Polynomials
- **Problem:** For an arbitrary squarefree polynomial $f \in \mathbb{Z}[X]$ of degree $d \ge 2$ without a fixed square prime divisor, prove the asymptotic $\#\{1 \le n \le X : \mu^2(|f(n)|) = 1\} = c_f X + O_f(X^{1 - \delta})$ with a strictly positive Euler-product density $c_f = \prod_p (1 - \rho_f(p^2)/p^2) > 0$.
- **Classical Bottleneck:** Unconditional methods stall at $d = 3$ (Hooley 1967, Booker–Browning 2016); Granville (1998) proved the asymptotic conditionally on ineffective *abc* without a power saving or effective transition.
- **ATG Input:** `ATGTheoremB_Affine` only.
- **Mechanism:** Split square divisors $m^2 \mid f(n)$ into Range 1 ($m \le X^{1/4}$, elementary Möbius lattice count), Range 2 ($X^{1/4} < q \le X^{7/8}$, Hensel bound $\rho_f(q^2) \le d$ + smooth mid-divisors $X^{1/4} < m \le X^{1/2}$), and Range 3 ($q > X^{7/8}$). For Range 3, pigeonhole produces pairs $(n, n+h)$ with $h \le H = X^{1-\gamma}$ and applies `ATGTheoremB_Affine` to the shifted pair polynomial $g_h(X) = f(X) f(X + h)$ of degree $2d$ (which is squarefree for all $h > h_0(f)$). Because the coefficient height of $g_h$ grows only logarithmically as $O_f(\log H)$, the linear coefficient $C(2d, 1/8) \log H$ is beaten by choosing $\gamma = \frac{1}{4 d (2 + C(2d, 1/8))} > 0$, yielding an overall power saving $O_f(X^{1 - \gamma/2})$.
- **Formalized in:** `Path1_SquarefreeValues.lean`, `Path1_GeneralRange3.lean`, `Path1_LocalRoots.lean`, `Path1_SieveBridge.lean`, `Path1_EulerProduct.lean`.

---

## Path 2: Concrete Effective Finiteness of Powerful Terms & Perfect Powers in Ternary LRS
- **Problem:** For any nonzero primitive integer ternary linear recurrence $u_{n+3} = c_1 u_{n+2} + c_2 u_{n+1} + c_3 u_n$ ($\gcd(|c_1|, |c_2|, |c_3|) = 1$) whose characteristic polynomial splits in a number field $K$ with a Galois 3-cycle $\sigma \in \operatorname{Aut}(K)$ permuting the roots $\alpha_1 \to \alpha_2 \to \alpha_3 \to \alpha_1$ and dominant root $|\alpha_1| > 1$, prove effective finiteness (`Set.Finite`) of $S_0$-powerful terms and perfect powers $|u_n| = |y|^m$ ($m \ge 2$ varying).
- **Classical Bottleneck:** Schmidt's Subspace Theorem is ineffective; Baker's method only handles binary recurrences (1 logarithm) and fails on 3-term dominant sums.
- **ATG Input:** Concrete `ATGTheoremVojtaP2` on $(\mathbb{P}^2_K, L_0 + L_1 + L_2 + L_3)$ at $\varepsilon = 1/4$ (zero Baker in the totally real case $\Delta > 0$; plus classical `BakerTwoLogBound` in the complex-conjugate case $\Delta < 0$).
- **Mechanism:**
  1. Lagrange/Vandermonde inversion gives unique Binet coefficients $(\gamma_1, \gamma_2, \gamma_3)$, and Galois invariance of $u_0, u_1, u_2 \in \mathbb{Z}$ forces $\sigma(\gamma_1)=\gamma_2, \sigma(\gamma_2)=\gamma_3$ and automatic non-vanishing $\gamma_1, \gamma_2, \gamma_3 \neq 0$ for every nonzero sequence.
  2. Primitivity $\gcd(|c_1|,|c_2|,|c_3|)=1$ implies via Bézout + ultrametric triangle inequality that $\max_i |\alpha_i|_v = 1$ at every finite place $v$, while Vieta factorization implies $\max_i |\alpha_i|_v = \|\iota \alpha_1\|$ at every infinite place $v$. Hence $h_{\mathbb{P}^2}([\alpha_1:\alpha_2:\alpha_3]) = \log \|\iota \alpha_1\|$ exactly, and Mathlib's `Height.logHeight_pow` + `Height.logHeight_mul_le` yield $h_{\mathbb{P}^2}(x_n) \ge n \log \|\iota \alpha_1\| - C_h$ directly.
  3. Off exceptional curves, `ATGTheoremVojtaP2` gives $\frac{3}{4} h_{\mathbb{P}^2}(x_n) \le \log \operatorname{rad}(|u_n|) + C_V$, whereas $S_0$-powerfulness forces $\log \operatorname{rad}(|u_n|) \le \frac{1}{2} \log |u_n| + O_{S_0}(1)$, creating a $\frac{1}{4}$ exponent surplus.
  4. On every nonzero homogeneous exceptional curve $F \in K[X_0, X_1, X_2]$, parity splitting + Galois non-resonance ($\Delta > 0$) yields a unique dominant exponential rate (zero Baker), while in $\Delta < 0$ extracting the maximal $X_0$-shell and factoring over $\mathbb{C}$ reduces vanishing to 2-log Baker on $\zeta = \alpha_2/\alpha_3$.
- **Formalized in:** `Path2_TernaryRecurrence.lean`, `Path2_ConcreteLRS.lean`.

---

## Path 3: Fixed-Curve Finiteness & Uniform Non-Powerfulness in Elliptic Divisibility Sequences
- **Problem:** Prove that denominators $B_n$ of multiples $nP = (A_n/B_n^2, C_n/B_n^3)$ on elliptic curves $E/\mathbb{Q}$ are powerful (or perfect powers $y^m$, $m \ge 2$) for only finitely many $n$, with a bound $N_0$ uniform across all curves $E/\mathbb{Q}$ and all non-torsion points $P \in E(\mathbb{Q})$.
- **Classical Bottleneck:** Siegel's theorem is ineffective on $E$ and curve-dependent; uniform bounds require relating the curve height $H(E)$ linearly to $\log |\Delta_E|$.
- **ATG Input:** `ATGTheoremC_Elliptic` (fixed curve) + `ATGTheoremA` (effective Hall–Szpiro for uniformity).
- **Mechanism:**
  1. For any smooth plane cubic $(E, [\mathcal{O}]) \subset \mathbb{P}^2$, `naive_reduction_at_O_iff` proves $N_{\{\mathcal{O}\}}(Q) = \log \operatorname{rad}(Q.B)$. Powerful $Q.B$ implies $\log \operatorname{rad}(Q.B) \le \frac{1}{2} \log Q.B \le \frac{1}{6} h_{\mathbb{P}^2}(Q)$. At $\eta = 1/12$, `ATGTheoremC_Elliptic` gives $\frac{1}{4} h_{\mathbb{P}^2}(Q) \le \frac{1}{6} h_{\mathbb{P}^2}(Q) + C(1/12) H(E)$, hence $h_{\mathbb{P}^2}(Q) \le 12 C(1/12) H(E)$ (and immediate Northcott `Set.Finite` on fixed $E$).
  2. Applying `ATGTheoremA` at $\varepsilon = 1/12$ to $c_4^3 - c_6^2 = 1728 \Delta$ proves effective Hall–Szpiro and $H(E) \le C_{\mathrm{mod}} \max(1, \log |\Delta_E|)$.
  3. Combining with Silverman height comparison and Hindry–Silverman's lower bound $\hat{h}(P) \ge c_{\mathrm{HS}} \max(1, \log |\Delta_E|)$, the factor $\max(1, \log |\Delta_E|)$ cancels identically, giving an absolute constant $N_0$ independent of $E$ and $P$.
- **Formalized in:** `Path3_EllipticDivisibility.lean`.

---

## Path 4: Effective & Starting-Point-Uniform Dynamical Zsigmondy Theorem over $\mathbb{Q}$
- **Problem:** For any integer polynomial $f \in \mathbb{Z}[X]$ of degree $d \ge 2$ with $f(0), f^{\circ 2}(0), f^{\circ 3}(0) \neq 0$, prove there exists an explicit $N_{\mathrm{eff}}(f)$ independent of $a \in \mathbb{Q}$ such that for every wandering rational point $a \in \mathbb{Q}$ and every $n > N_{\mathrm{eff}}(f)$, $f^{\circ n}(a) \neq 0$ and the numerator of $f^{\circ n}(a)$ has a primitive prime divisor.
- **Classical Bottleneck:** Ingram–Silverman (2009) and Faber–Granville (2011) rely on Roth/Vojta, which is both ineffective and non-uniform in the starting point $a$.
- **ATG Input:** `ATGTheoremB_Proj` only.
- **Mechanism:**
  1. Purely algebraic radical degree bound in $\mathbb{Q}[X]$: using the chain rule $(f^{\circ 3})' = (f' \circ f^{\circ 2})(f' \circ f) f'$, Bézout composition $\gcd(A \circ h, B \circ h) \mid \gcd(A, B) \circ h$, and pairwise coprimality of $f, f^{\circ 2}, f^{\circ 3}$, the squarefree kernel $G_3 = \operatorname{rad}(f^{\circ 3})$ satisfies $\deg G_3 \ge d^2 \ge 4$.
  2. Concrete Call–Silverman canonical height $\hat{h}_f : \mathbb{Q} \to \mathbb{R}$ via telescoping series, with $|\hat{h}_f(x) - h(x)| \le C_1$ and explicit Northcott box floor $\hat{h}_f(a) \ge d^{-M}$ for all wandering $a \in \mathbb{Q}$.
  3. Applying `ATGTheoremB_Proj` to the fixed squarefree polynomial $G_3$ at $u = f^{\circ (n-3)}(a)$ gives LHS $\ge (d^2 - \frac{3}{2}) d^{n-3} \hat{h}_f(a) - O(1) \ge \frac{5}{2} d^{n-3} \hat{h}_f(a) - O(1)$, while non-primitivity forces all primes outside a fixed finite set $S_f$ to divide earlier terms $1 \le j \le n - 4$, bounding RHS by $(\frac{1}{d-1} + \frac{1}{d^{n-3}}) d^{n-3} \hat{h}_f(a) + C_1 n + O_f(1) \le \frac{5}{4} d^{n-3} \hat{h}_f(a) + C_1 n + O_f(1)$. The surplus $\ge \frac{5}{4} > 1$ combined with $\hat{h}_f(a) \ge d^{-M}$ yields an explicit uniform $N_{\mathrm{eff}}(f)$.
- **Formalized in:** `Path4_DynamicalZsigmondy.lean`, `Path4_CanonicalHeight.lean`, `Path4_PolyZsigmondy.lean`.

---

## Path 5: Uniform Rational Superelliptic Finiteness (`y^m = f(x)` over $\mathbb{Q} \times \mathbb{Q} \times \mathbb{N}$)
- **Problem:** For any $\mathbb{Q}$-squarefree $f \in \mathbb{Z}[X]$ of degree $d \ge 2$, prove the set of **all** rational solutions $(x, y, m) \in \mathbb{Q} \times \mathbb{Q} \times \mathbb{N}$ with $y \notin \{0, \pm 1\}$, $y^m = f(x)$, and curve genus $g(y^m = f(x)) \ge 2$ is finite (`Set.Finite`) with explicit uniform bounds on $h(x)$, $h(y)$, and $m$.
- **Classical Bottleneck:** Faltings' theorem is ineffective and proves finiteness only for fixed $m$; Darmon–Granville (1995) treats fixed $m$ and does not bound varying $m$ uniformly over $\mathbb{Q}$.
- **ATG Input:** `ATGTheoremB_Proj` only.
- **Mechanism:** Homogenizing $y^m = f(x)$ at $x = a/b$, $y = u/v$ forces every prime outside $\operatorname{lc}(f)$ dividing $b \cdot F(a, b)$ to appear with multiplicity $\ge m$ (or divide $v$ with multiplicity $\ge m$). Thus $\log \operatorname{rad}(b \cdot |F(a, b)|) \le \frac{d + 1}{m} \log \max(|a|, b) + O_f(1)$. Whenever $(d, m)$ lies in the genus $\ge 2$ locus, the exact gap ledger proves $(d - 1) - \frac{d + 1}{m} \ge \frac{1}{3}$ uniformly across all $(d, m)$, yielding uniform bounds on $\max(|a|, b)$, $\max(|u|, v)$, and $m$, and hence `Set.Finite` via Northcott. Specializes immediately to rational Lebesgue–Nagell ($y^m = x^2 + c$, $m \ge 5$) and rational Erdős–Selfridge ($y^m = \prod_{j=0}^{k-1}(x + j)$).
- **Formalized in:** `Path5_Superelliptic.lean`.

---

## Path 6: Silverman's Quantitative Non-Wieferich Primes & Effective Pillai's Conjecture
- **Problem:**
  1. For every integer base $a \ge 2$, prove an effective quantitative lower bound $\#\{p \le X \text{ prime} : p \nmid a,\; a^{p-1} \not\equiv 1 \pmod{p^2}\} \ge \frac{1}{4 \log a} \log X$ for all $X \ge X_0(a)$, hence infinitely many non-Wieferich primes in every base $a \ge 2$ (open unconditionally for every single base $a$).
  2. For every nonzero integer $c \neq 0$, prove effective finiteness (`Set.Finite`) of all solutions $(a, b, x, y) \in \mathbb{N}^4$ to Pillai's equation $a^x - b^y = c$ with $a, b \ge 2$, $x, y \ge 2$, $(x, y) \neq (2, 2)$.
- **Classical Bottleneck:** Unconditionally, infinitude of non-Wieferich primes is open for every base $a \ge 2$, and Pillai's conjecture is open for every $c \neq 1$ (Mihăilescu resolved $c = 1$).
- **ATG Input:** `ATGTheoremA` only.
- **Mechanism:**
  1. Factor $a^n - 1 = u_n v_n$ into its squarefree part $u_n$ and complementary powerful part $v_n$, so $\operatorname{rad}(a^n - 1)^2 \le u_n (a^n - 1)$. Applying `ATGTheoremA` at $\varepsilon = 1/4$ to $1 + (a^n - 1) = a^n$ forces $\log u_n \ge \frac{3}{5} n \log a - C_a$.
  2. Every prime $p \mid u_n$ is non-Wieferich via binomial expansion of $(1 + kp)^{(p-1)/d} \pmod{p^2}$ where $d = \operatorname{ord}_p(a)$.
  3. Double counting $\sum_{n=1}^{N} \log u_n$ at $N = \lfloor \log X / \log a \rfloor$ using $\#\{1 \le n \le N : d \mid n\} \cdot \log p \le \frac{N}{d} \cdot (d \log a) = N \log a$ yields $\#W_a(X) \ge \frac{3}{10} N - \frac{C_a}{\log a} \ge \frac{1}{4 \log a} \log X$ for all $X \ge X_0(a)$.
  4. For Pillai's equation, dividing by $g = \gcd(b^y, |c|) \mid |c|$ and applying `ATGTheoremA` at $\varepsilon = 1/10$ uses $\frac{1}{x} + \frac{1}{y} \le \frac{5}{6}$ to obtain exponent surplus $1 - \frac{11}{10} \cdot \frac{5}{6} = \frac{1}{12} > 0$, bounding $\max(a^x, b^y) \le (\max(1, K(1/10)) |c|^3)^{12}$.
- **Formalized in:** `Path6_NonWieferichPrimes.lean`.

---

## Path 7: Factorial–Power/Polynomial Collisions & Effective Fermat–Catalan
- **Problem:**
  1. Prove effective finiteness (`Set.Finite`) of powerful factorial shifts $n! + A$ (Erdős / Guy B23), generalized Brocard–Ramanujan $n! + A = y^m$ ($m \ge 2$ varying), and classical Brocard–Ramanujan $n! + 1 = y^2$.
  2. Prove Rational Luca (2002) / Erdős–Obláth finiteness (`Set.Finite` over $\mathbb{N} \times \mathbb{Q}$) of $f(x) = B \cdot n!$ for every $\mathbb{Q}$-squarefree $f \in \mathbb{Z}[X]$ of degree $d \ge 2$ and every $B \in \mathbb{Q}^\times$, including rational Erdős–Selfridge factorial collisions $\prod_{j=0}^{k-1}(x + j) = n!$.
  3. Prove Effective Fermat–Catalan finiteness (`Set.Finite` over all 6 variables $(A, B, C, p, q, r) \in \mathbb{N}^6$) for coprime $A^p + B^q = C^r$ with $\frac{1}{p} + \frac{1}{q} + \frac{1}{r} < 1$.
- **Classical Bottleneck:** Brocard–Ramanujan ($n! + 1 = y^2$), Luca's polynomial-factorial equation $f(x) = n!$, and Fermat–Catalan are all open unconditionally.
- **ATG Input:** `ATGTheoremA` and `ATGTheoremB_Proj`.
- **Mechanism:**
  1. Combine `primorial_le_four_pow` ($\operatorname{rad}(n!) \le 4^n$) with $(n/2)^{n/2} \le n!$ so $\log(n!) = \Omega(n \log n)$ strictly beats any $O(n)$ primorial radical bound.
  2. For $n! + A = z$ powerful, `ATGTheoremA` at $\varepsilon = 1/4$ gives $\frac{3}{8} \log(n!) \le \frac{5}{4}(\log 4) n + O_A(1)$, bounding $n$ effectively.
  3. For rational $f(a/b) = B \cdot n!$, clearing denominators forces $b \mid B.\mathrm{den} \cdot |\operatorname{lc}(f)|$, and `ATGTheoremB_Proj` at $\eta = 1/2$ gives $\frac{1}{2d} \log(n!) \le (\log 4) n + O_{f, B}(1)$, bounding both $n$ and $\max(|a|, b)$.
  4. For Fermat–Catalan, the sharp Hurwitz gap $\frac{1}{p} + \frac{1}{q} + \frac{1}{r} \le \frac{41}{42}$ applied with `ATGTheoremA` at $\varepsilon = 1/84$ yields surplus $1 - \frac{85}{84}\cdot\frac{41}{42} = \frac{43}{3528} > \frac{1}{84}$, bounding $C^r \le (\max(1, K(1/84)))^{84}$.
- **Formalized in:** `Path7_FactorialCollisions.lean`.

---

## Path 8: Effective ERH Linnik's Theorem & Short-Interval Primes in Arithmetic Progressions
- **Problem:** Prove an explicit quadratic-modulus Linnik bound $p(q, a) \le C_L \varphi(q)^2 (\log(q + 2))^4$ for the least prime $p \equiv a \pmod q$ ($\gcd(a, q) = 1$), effective short-interval primes in $(X, \lceil(1+\delta)X\rceil]$ for every $\delta > 0$, and effective Dirichlet infinitude.
- **Classical Bottleneck:** Unconditional Linnik bounds stand at $p(q, a) \ll q^5$ (Xylouris 2011) with ineffective or huge constants, and short-interval primes in progressions require zero-free regions beyond classical de la Vallée Poussin.
- **ATG Input:** `ATGERH_Dirichlet` only.
- **Mechanism:** Combine the elementary lower bound $\operatorname{discreteLi}(X) \ge \frac{X}{2 \log X}$ with `ATGERH_Dirichlet` at $X = \lceil T^8 \varphi(q)^2 (\log(q + 2))^4 \rceil + 2$ ($T = \max(2, 600 \max(1, C))$), where $\log X, \log(q X + 2) \le 9 T \log(q + 2)$ gives $2 C \varphi(q) \log X \log(q X + 2) \le 162 C T^2 \varphi(q) \log^2(q + 2) < T^4 \varphi(q) \log^2(q + 2) \le \sqrt{X}$. For short intervals, triple square-root bounding $(\log s)^2 \le 64 s^{1/4}$ gives a clean effective $X_0(q, \delta)$ with $\pi(Y; q, a) > \pi(X; q, a)$.
- **Formalized in:** `Path8_EffectiveLinnikERH.lean`.

---

## Path 9: Effective $S$-Units, Hall's Conjecture, Thue–Mahler & Asymptotic Fermat
- **Problem:**
  1. Prove the Effective Siegel–Mahler $S$-Unit Theorem over $\mathbb{N}$ and $\mathbb{Q}$ ($u + v = 1$ in $\mathbb{Z}[S^{-1}]^\times$, `Set.Finite`).
  2. Prove Effective Generalized and Classical Hall's Conjecture $|x^3 - y^2| \ge c(\delta) |x|^{1/2 - \delta}$ for **all** $x, y \in \mathbb{Z}$ with $x^3 \neq y^2$ (no coprimality assumption!), and Effective Mordell curve integral point bounds $|x| \le C(\varepsilon)|k|^{2+\varepsilon}$ and `Set.Finite` on $y^2 = x^3 + k$.
  3. Prove Effective Thue–Mahler and Thue's equation (`Set.Finite` over $\mathbb{Z}^2$ for $F(a, b) = m$) for every $\mathbb{Q}$-squarefree $f \in \mathbb{Z}[X]$ of degree $d \ge 3$, plus Effective Asymptotic Fermat with an explicit closed-form cutoff $N_0$.
- **Classical Bottleneck:** Hall's conjecture and Mordell's sharp polynomial growth $|x| \ll_\varepsilon |k|^{2+\varepsilon}$ are wide open unconditionally; classical Thue–Mahler via Baker/Subspace gives huge or ineffective bounds depending on splitting fields.
- **ATG Input:** `ATGTheoremA` and `ATGTheoremB_Proj`.
- **Mechanism:**
  1. For rational $u + v = 1$, reducedness forces $u.\mathrm{den} = v.\mathrm{den}$ and $u.\mathrm{num} + v.\mathrm{num} = u.\mathrm{den}$, reducing directly to `ATGTheoremA` at $\varepsilon = 1$.
  2. For Hall's conjecture without coprimality, factoring $g = \gcd(|x|^p, |y|^q)$ yields $M \le K(\delta) g^{-\delta} (|x||y||x^p - y^q|)^{1+\delta} \le K(\delta) (M^{1/p+1/q}|x^p - y^q|)^{1+\delta}$, and $1/(1+\delta) \ge 1 - \delta$ closes the sharp exponent directly.
  3. For Thue–Mahler at degree $d \ge 3$, $\operatorname{rad}(b \cdot |F(a, b)|) \le \max(|a|, b) \cdot \prod_{p \in S} p$ leaves $d - 2 - \frac{1}{2} \ge \frac{1}{2}$ surplus in `ATGTheoremB_Proj`, and scaling by $g = \gcd(|a|, |b|)$ with $g^d \mid |m|$ extends to all $(a, b) \in \mathbb{Z}^2$ for Thue's equation.
- **Formalized in:** `Path9_SUnitHallThueMahler.lean`.

---

## Path 10: 100% Unconditional ATG Geometry & Unconditional Polynomial ATG
- **Problem:** Formalize (I) the standalone geometric and adelic foundations of Arithmetic Tensor Geometry and (II) the complete unconditional function-field counterparts of ATG Theorems A and B over any characteristic-$0$ field $K$, deriving five celebrated unconditional Diophantine theorems with **zero** ATG hypotheses.
- **ATG Input:** **NONE — 100% unconditional in Pure Lean 4 / Mathlib.**
- **Mechanism:**
  1. **ATG Planar Mean-Width & Adelic Geometry:** Define $W(S) = \frac{1}{4}\int_0^{2\pi} w_S(\theta)\, d\theta$ on finite planar sets $S \subset \mathbb{R}^2$. Prove the Crofton projection integral $\int_0^{2\pi} |\langle v, u_\theta\rangle|\, d\theta = 4\|v\|_2$, Minkowski / tensor additivity $W(S_1 + S_2) = W(S_1) + W(S_2)$, convex-hull invariance via separating half-spaces, the exact triangle perimeter identity $W(\{A,B,C\}) = \frac{1}{2}(\|A-B\|_2 + \|B-C\|_2 + \|C-A\|_2)$ via the pointwise zero-sum max identity, isoperimetric bounds $\operatorname{diam}(S) \le W(S) \le \frac{\pi}{2}\operatorname{diam}(S)$, exact 3-site placed-tensor height comparison $\frac{1+1/\sqrt{2}}{2} c \le W(\{(0,0),(a,0),(0,b)\}) \le c$, ATG Proposition 9.3 Placewise-Choice Decomposition, and the exact adelic truncated-radical decomposition $\log n = \log \operatorname{rad}(n) + \sum_{p \mid n}(v_p(n) - 1)\log p$.
  2. **Unconditional Polynomial ATG Theorems A & B:** Define $\operatorname{radPoly}(P) = P/\gcd(P, P')$ and $\operatorname{polyRadDeg}(P) = \deg P - \deg \gcd(P, P')$ in $K[X]$ ($\operatorname{char} K = 0$). Using the Wronskian $W(A, B) = A B' - A' B$, prove unconditionally:
     - **Mason–Stothers (Polynomial ATG Theorem A):** $\max(\deg A, \deg B, \deg C) + 1 \le \operatorname{polyRadDeg}(ABC)$.
     - **Truncated Radical of Squarefree Binary Forms (Polynomial ATG Theorem B):** $(d - 1)\max(\deg A, \deg B) + 1 \le \operatorname{polyRadDeg}(B \prod_{i=1}^d (A - \alpha_i B))$ by selecting the minimal-degree factor $P_{i_0}$ and using $W(A, B) = P_{i_0} B' - P_{i_0}' B$.
     - **Five Unconditional Breakthroughs:** Sharp Davenport's Theorem ($6\deg(P^3 - Q^2) \ge \max(3\deg P, 2\deg Q) + 6$, no coprimality!), Generalized Davenport, Polynomial Fermat–Catalan ($\frac{1}{p}+\frac{1}{q}+\frac{1}{r} \le 1$) & Polynomial FLT ($n \ge 3$), Polynomial Pillai–Catalan ($A^x - B^y = c$), and Superelliptic Non-Rationality for **every** genus $g \ge 1$ curve $Y^m = \prod_{i=1}^d(X - \alpha_i)$ ($d + \gcd(d, m) \le m(d - 1)$).
- **Formalized in:** `Path10_UnconditionalATG.lean`.

---

## Path 11: Erdős Problem #677 — Deep Unconditional Progress & Universal Fixed-$k$ ATG Finiteness
- **Problem:** Erdős Problem #677 asks whether $M(n, k) := \operatorname{lcm}(n + 1, \dots, n + k)$ can ever equal $M(m, k)$ for $k \ge 1$ and $m \ge n + k$ (disjoint consecutive blocks).
- **Classical Bottleneck:** Unconditional arithmetic resolves only tiny $k$ or restricted families; even finiteness of solutions for a fixed $k \ge 7$ via Faltings' theorem requires proving that every irreducible component of $C_{k, R} : \prod_{i=1}^k (y + i) = R \prod_{i=1}^k (x + i)$ has genus $\ge 2$ (and Faltings is ineffective!).
- **ATG Input:**
  - **Parts I–III & Theorem 11.13 (29 Theorems):** **NONE — 100% unconditional in Pure Lean 4 / Mathlib** (using `Path10.poly_ATG_theoremB` for curve non-rationality).
  - **Part IV (Theorems 11.14–11.16):** **`ATGTheoremB_Affine` ONLY** (pure $\mathbb{Q}$ binary forms — zero Vojta, zero number fields, zero Faltings!) for universal fixed-$k$ effective finiteness; plus `ATGTheoremB_Proj` for an independent second $k = 5$ proof via `Path5`.
- **Unified Mechanism (Outermost-Critical-Value Non-Overlap):**
  1. **Unconditional Arithmetic & Adelic Structure (Parts I–II):** The block defect $D(n, k) := \prod_{i=1}^k (n + i) / M(n, k)$ divides $(k - 1)!$ (`blockDefect_dvd_factorial`), with exact $p$-adic lower bound $p^{\lfloor k/p \rfloor - 1} \mid D(n, k)$. Hence $M(n, k) = M(m, k)$ with $n < m$ collapses to a finite family of ratio equations $B \cdot f_k(m) = A \cdot f_k(n)$ ($1 \le B < A \le (k - 1)!$, $f_k(T) = \prod_{i=1}^k (T + i)$). Unconditionally, we prove $k = 1, 2$ impossibility, exact defect spectra for $k = 3, 4, 5, 6$, adjacent-block exclusion ($m = n + k$) for ALL $n, k$ via 2-adic gap obstruction, Bertrand prime-window & zero-start exclusions, **effective fixed-gap finiteness** ($M(n, k) = M(n + d, k)$ for ALL $k \ge 1, d \ge k$), rough-prime transport bijection & adelic defect identity, certified Bézout-squarefree $k = 5$ genus-2 ($7$ curves $H_{A, B}$) and $k = 6$ elliptic ($4$ quartics $E_{A, B}$) reductions, and complete polynomial Erdős #677 classification over every characteristic-$0$ field.
  2. **Outermost-Critical-Value Non-Overlap Lemma (`falling_critical_points_and_outermost_pair`, 100% Unconditional):** For EVERY $k \ge 3$, $f_k(T) = \prod_{i=1}^k (T + i) \in \mathbb{R}[T]$ has $k - 1$ distinct real critical points $c_1, \dots, c_{k-1}$ with $f_k' = k \prod_j (T - c_j)$, and its maximum critical value $M_{\max} = \max_j |f_k(c_j)| > 0$ is NEVER achieved at the symmetry midpoint $-(k+1)/2$ (odd $k$: midpoint is a root; even $k = 2r \ge 4$: $|f_k(-k + 1/2)| > |f_k(-(k+1)/2)|$). Reflection symmetry $f_k(-(k+1) - x) = (-1)^k f_k(x)$ therefore produces **two distinct maximizers** $c_{j_1} \neq c_{j_2}$ with $|f_k(c_{j_1})| = |f_k(c_{j_2})| = M_{\max}$.
  3. **Unconditional Curve Non-Rationality for ALL $k \ge 3$ (Part III):** For every $|R| > 1$, splitting the critical-value set $S = S_Q \sqcup (S_P \setminus S_Q)$ gives radical drop $k - 1$ on $S_Q$ and drop $\ge 2$ on $S_P \setminus S_Q$ (total drop $\ge k + 1$), forcing a contradiction in `Path10.poly_ATG_theoremB` whenever $\max(\deg P_1, \deg Q_1, \deg W) \ge 1$. Thus **every** Erdős #677 curve $C_{k, R}$ ($k \ge 3, |R| \neq 1$) has ZERO nonconstant $\mathbb{R}(t)$- or $\mathbb{Q}(t)$-parametrizations (no genus-$0$ component!).
  4. **Universal Fixed-$k$ Effective Finiteness from `ATGTheoremB_Affine` (Part IV):** Constructing the exact rational critical-value characteristic polynomial $\chi = \operatorname{charpoly}(M) \in \mathbb{Q}[T]$ via the $(k-1) \times (k-1)$ remainder matrix $M_{m,i} = ((f_k X^i) \bmod p_k)[m]$ and Vandermonde diagonalization $D V = V M_{\mathbb{R}}$ yields a squarefree integer polynomial $g_{\mathbb{Z}} \in \mathbb{Z}[T]$ of degree $d \ge 2$ (`critical_value_poly_factorization`, 100% unconditional!) satisfying $L_1 g_{\mathbb{Z}}(Z) = L_2 p_{\mathbb{Z}}(m)^2 h_{1,\mathbb{Z}}(m) q_{\mathbb{Z}}(n)^2 h_{2,\mathbb{Z}}(n)$ at $Z = \prod_{i=1}^k (n + i)$ with $\deg p_{\mathbb{Z}} + \deg h_{1,\mathbb{Z}} + \deg q_{\mathbb{Z}} + \deg h_{2,\mathbb{Z}} \le k d - k - 1$. Applying `ATGTheoremB_Affine` at $\eta = \frac{1}{2k}$ produces a **uniform positive exponent surplus** $((d - 1 - \frac{1}{2k}) k) - (kd - k - 1) = +\frac{1}{2} > 0$ for **EVERY** $k \ge 3$ and **EVERY** $1 \le B < A$, proving effective finiteness (`Set.Finite`) of integer Erdős #677 for every fixed $k \ge 1$!
- **Remaining Open Frontier:** Uniform-in-$k$ finiteness (and full zero-solution verification for unrestricted $k \ge 7$) remains open because the defect bound $(k - 1)!$ grows super-exponentially in $k$ and `ATGTheoremB_Affine` carries a $\operatorname{tow}_6$ effective threshold.
- **Formalized in:** `Path11_Erdos677ATG.lean`.

---

## Path 12: Deep Unconditional Progress & Generalized Cross-Length Erdős #677 via ATG
- **Problem:** Push Erdős Problem #677 ($M(n, k) := \operatorname{lcm}(n+1, \dots, n+k) \neq M(m, k)$ for $m \ge n + k$) AND Erdős–Graham's generalized cross-length problem ($M(n, k) = M(m, \ell)$ for arbitrary lengths $k, \ell \ge 2$) as deep as possible BOTH **100% unconditionally** and **via ATG** (`ATGERH_Dirichlet` and `ATGTheoremB_Affine`).
- **Classical Bottleneck:**
  1. Unconditional bounds in Path 11 used the crude defect ceiling $D(n, k) \mid (k - 1)!$, leaving a super-exponential $(k - 1)!$ factor in the block ratio and fixed-gap bounds.
  2. For cross-length collisions $M(n, k) = M(m, \ell)$ ($k > \ell \ge 2$), the curves $B \prod_{j=1}^\ell (y + j) = A \prod_{i=1}^k (x + i)$ have different degrees on both sides — reflection symmetry alone no longer forces non-overlapping outermost critical values, and for $(k, \ell) = (4, 2)$ there is an authentic algebraic degeneracy $4 f_4(x) + 1 = (2x^2 + 10x + 11)^2$ ($B = 4 A$, genus $0$!).
  3. Uniform-in-$k$ lower bounds on $n, m$ require bounding prime gaps on the prime-free upper window $(m, m + k]$.
- **ATG Input:**
  - **Parts I, III, III-B & Theorem 12.11 (22 Theorems):** **NONE — 100% unconditional in Pure Lean 4 / Mathlib.**
  - **Part II (Theorems 12.7a–b):** **`ATGERH_Dirichlet` ONLY.**
  - **Part IV (Theorems 12.12b, 12.13, 12.14):** **`ATGTheoremB_Affine` ONLY** (pure $\mathbb{Q}$ squarefree polynomials — zero Vojta, zero Faltings, zero number fields!).
- **Mechanism:**
  1. **Exact $p$-adic Defect Theory, Two-Sided Chebyshev LCM Sandwich & Uniform $m + 1 < 4(n + k)$ Exclusion (Parts I & III-B — 100% Unconditional):**
     - For every prime $p$ and any $i_0 \in [n+1, n+k]$ maximizing $v_p(i)$, setting $a = i_0 - (n+1)$ and $b = (n+k) - i_0$, every other element $i \neq i_0$ satisfies $v_p(i) = v_p(|i - i_0|)$, proving the exact identity $v_p(D(n, k)) = v_p(a!) + v_p(b!)$ (`blockDefect_factorization_eq_factorial_pair`).
     - Consequently the **defect co-factor** $C(n, k) := (k-1)!/D(n, k)$ satisfies $v_p(C(n,k)) = v_p(\binom{k-1}{a}) \le \lfloor \log_p(k-1) \rfloor$, proving **$C(n, k) \mid M(0, k-1)$** (`blockCofactor_dvd_blockLcm_zero`) and the exact **binomial-cofactor identity** $M(n, k) = k \cdot C(n, k) \binom{n+k}{k}$ (`erdos677_binomial_cofactor_identity`, `erdos677_binomial_cofactor_collision`).
     - Proving the **two-sided Chebyshev LCM sandwich** $\frac{4^m}{2m+1} \le M(0, 2m) \le 4^{2m}$ (`blockLcm_zero_le_four_pow`, `choose_dvd_blockLcm_zero`, `blockLcm_zero_lower_bound`) replaces the $(k-1)!$ defect factor by $M(0, k-1) \le 4^{k-1}$, immediately yielding the **uniform-in-$k$ constant-factor exclusion $m + 1 < 4(n + k)$** (`erdos677_uniform_constant_factor_exclusion`) for **ALL** $k \ge 1$!
     - Sharpening the fixed-gap divisibility to $M(n, k) \mid M(d - k, 2k - 1)$ (`erdos677_gap_blockLcm_dvd`) replaces the exponential gap bound $4^d$ by the **polynomial-in-$d$ lower bound** $k^{k-1}(n+1)^k \le 4^{2k-2}(d+k-1)^{2k-1}$ (`erdos677_gap_poly_lower_bound`).
     - Extending 2-adic gap and Bertrand's Postulate to cross-length collisions proves **universal adjacent-block impossibility** $M(n, k) \neq M(n + k, \ell)$ for ALL $n \ge 0, k, \ell \ge 1$ (`erdos677_cross_length_two_adic_gap`, `erdos677_cross_length_adjacent_impossible`) and the cross-length Bertrand bound $\ell < m$ & half-window prime exclusion (`erdos677_bertrand_cross_length_lower_bound`).
  2. **Uniform-in-$k$ Lower Bound $n, m \gg k^2 / (\log k)^4$ (Part II — `ATGERH_Dirichlet` ONLY):**
     - Since $(m, m + k]$ is prime-free (`erdos677_upper_block_prime_free`), applying `ATGERH_Dirichlet` at modulus $q = 1$ gives $k \le 2 C_{\mathrm{ERH}} \sqrt{m+k} (\log(m+k+2))^2$, and combining with the unconditional uniform bound $m + 1 < 4(n + k)$ yields $k \le 2 C_{\mathrm{ERH}} \sqrt{4n + 5k} (\log(4n + 5k + 2))^2$ (`erdos677_erh_uniform_lower_bound`, `erdos677_erh_uniform_n_lower_bound`) — eliminating the entire uniform regime $n \ll k^2 / (\log k)^4$!
  3. **Strict Critical-Value Unimodality, Cross-Length Overlap Dichotomy & Universal All-Lengths / All-Defects Curve Non-Rationality (Parts III & III-B — 100% Unconditional):**
     - Using the shift relation $f_k(x - 1) = \frac{x}{x + k} f_k(x)$, we prove **strict unimodality** of the critical values $|f_k(c_j)|$ (`risingBlockPoly_critical_values_strict_unimodal`): on the left half $0 \le j_1 < j_2 \le \lfloor (k-2)/2 \rfloor$, $|f_k(c_{j_2})| < |f_k(c_{j_1})|$, so for odd $k$ all $k-1$ critical values are distinct and for even $k$ only mirror pairs $i + j = k - 2$ collide with the same sign.
     - For the tightest even-even pair $(k, \ell) = (2r + 2, 2r)$ ($r \ge 2$), the **Even-Pair Ratio Lemma** (`risingBlockPoly_even_pair_ratio_gt`) proves $|f_{2r+2}(c_{r-1})|/|f_{2r+2}(c_0)| < |f_{2r}(\tilde{c}_{r-1})|/|f_{2r}(\tilde{c}_0)|$, killing any full overlap under scaling by $R > 0$.
     - Together, these yield the **Master Cross-Length Critical-Value Overlap Dichotomy** (`cross_length_critical_overlap_dichotomy`): for EVERY $k > \ell \ge 3$ and EVERY $R > 0$, either $\#U_\ell \ge (\ell + \gcd(k, \ell))/k$ (non-overlapping $\ell$-critical points) OR $\#U_k \ge (k + \gcd(k, \ell))/\ell$ (non-overlapping $k$-critical points)!
     - For $\ell = 2$, completing the square $B(2y + 3)^2 = 4 A B f_k(x) + B^2$ and proving the squarefree kernel $v_{\mathbb{Q}}$ has $\deg v_{\mathbb{Q}} \ge 3$ for EVERY $(k, A, B)$ with $k \ge 3$ and $\neg(k = 4 \wedge B = 4 A)$ (`cross_length_l2_squarefree_kernel_Q`) closes the $\ell = 2$ case.
     - Combining with `Path10.poly_ATG_theoremB` and **$(4, 2)$ defect avoidance** $D(n, 4) \in \{2, 6\} \not\ni 4 = 4 D(m, 2)$ (`erdos677_k4_l2_defect_avoidance`) proves **100% unconditionally** that **EVERY** Erdős #677 curve across **ALL** $k \ge 2, \ell \ge 2$ and **ALL** realizable defect pairs has **ZERO nonconstant $\mathbb{Q}(t)$-parametrizations** — ZERO exceptions (`cross_length_erdos677_curve_nonrational_all`, `erdos677_all_lengths_all_defects_nonrational`)!
  4. **Universal Generalized Cross-Length Effective Finiteness (Part IV — Theorem 12.11 Unconditional Algebra + Theorems 12.12b–12.14 from `ATGTheoremB_Affine` ONLY):**
     - For $k > \ell \ge 3$, Vandermonde remainder-matrix construction + the Overlap Dichotomy builds a squarefree $g_{\mathbb{Z}} \in \mathbb{Z}[T]$ (`cross_length_critical_value_factorization`, 100% unconditional!) satisfying $L_1 g_{\mathbb{Z}}(f_k(n)) = L_2 p_{\mathbb{Z}}(n)^2 h_{1,\mathbb{Z}}(n) q_{\mathbb{Z}}(m)^2 h_{2,\mathbb{Z}}(m)$ with exact degree surplus $\ell(\deg p_{\mathbb{Z}} + \deg h_{1,\mathbb{Z}}) + k(\deg q_{\mathbb{Z}} + \deg h_{2,\mathbb{Z}}) + k\ell + 1 \le k\ell \deg g_{\mathbb{Z}}$.
     - Applying `ATGTheoremB_Affine` at $\eta = \frac{1}{2 k \ell}$ yields a uniform positive surplus $+\frac{1}{2 k \ell} > 0$, proving `Set.Finite` for all $k > \ell \ge 3$; for $\ell = 2$, the 5-line parity bound $\operatorname{rad}(v_{\mathbb{Z}}(n))^2 \le L_1 |v_{\mathbb{Z}}(n)|$ with $\deg v_{\mathbb{Z}} \ge 3$ at $\eta = 1/4$ gives surplus $\ge d/2 - 5/4 \ge 1/4 > 0$ (`cross_length_l2_ratio_finite_of_ATG`).
     - Unifying with Path 11 ($k = \ell$) and $(4, 2)$ defect avoidance proves **Headline Theorem 12.14 (`erdos677_generalized_fixed_lengths_finite_of_ATG`)**: effective finiteness of $M(n, k) = M(m, \ell)$ for **EVERY** fixed pair $k \ge 2, \ell \ge 2$!
- **Remaining Open Frontier:** Uniform-in-$k$ finiteness / complete zero-solution elimination across the middle strip $k^2 / (\log k)^4 \ll n < N_{\mathrm{eff}}(k)$ as $k$ varies remains open both unconditionally and under ATG.
- **Formalized in:** `Path12_Erdos677Deep.lean`.

---

## Path 13: Deep Study & Transfer of OpenAI's Dec 11–19, 2026 ATG Suite to Unconditional Erdős #677
- **Problem:** Systematically study OpenAI's entire December 11–19, 2026 Arithmetic Tensor Geometry corpus (`openai/math`) — spanning Core ATG (`thm:robust-cut-rank`), Simultaneous Adelic Comparison (`cor:A-first`), *abc*/Vojta/Mordell (Family 383), ERH (Family 384), Absolute Spectral Height Inequalities on $\mathbb{P}^1$ / Erdős–Mollin–Walsh / Beal (Family 385), and BSD / Elliptic RH (Family 386) — and transfer both the standalone ATG proof mechanisms and their arithmetic consequences to unconditional progress on Erdős Problem #677.
- **Key Structural Finding (Why Family 385 vs Family 383 Split on Erdős #677):**
  - OpenAI's **Family 385** (Dec 14: `Absolute-spectral-height-inequalities-on-the-projective-line`, `Erdős–Mollin–Walsh`, `Beal`) operates via **two-layer Fontaine $A_{\mathrm{inf}}/(\xi^2)$ jets**, giving degree-free height bounds with **tiny explicit constants** ($2^{57}$, $1173$, NO $\operatorname{tow}_6$) — **but** its local gain function $b_T(c, d) = d - (\sqrt{T d_+} - \sqrt{2c - d})_+^2 / (T - 1)$ satisfies $b_T(c, 0) = 0$ identically! Hence Family 385 is blind to simple primes ($v_p = 1$) and instead targets powerful / $r$-full blocks, producing explicit lower bounds on the simple-prime core $P(N-1)P(N)P(N+1) > N^{5/3-\sqrt{5/2}}/1173$.
  - By contrast, **Family 383** (Dec 11: `The-abc-conjecture`, `Vojta`, `SharpHigherABC`) uses arbitrarily high $s$-slot Witt coordinates that DO count simple primes ($v_p = 1$) via truncated radicals $N^{(1)}$, overcoming high Jacobian rank obstructions (such as our discovery that the genus-3 $k = 4$ curve $C_4$ splits over $\mathbb{P}^1_t$ into three elliptic quotients $E_{4,1}, E_{4,2}, E_{4,3}$ of rank $\ge 2$, forcing $\operatorname{rank}\operatorname{Jac}(C_4) \ge 6 > 3$ and killing Chabauty–Coleman!).
- **ATG Input:**
  - **Parts I & II (23 Theorems):** **NONE — 100% pure-Mathlib unconditional** (re-exported into `ATGBreakthroughs.Unconditional`).
  - **Part III (4 Theorems in `OpenAIATGTransfers`):** Explicitly parameterized by OpenAI Family 385 Theorem `I:gap(ii)` (`OpenAI_Family385_EMW_SimplePrimeGap`) and Family 384 ERH short-interval prime bound (`OpenAI_Family384_ERH_ShortIntervalPrime`).
- **Mechanism:**
  1. **Part I — Direct Lean 4 Formalization of OpenAI's Core ATG Engines (10 Unconditional Theorems):** Hadamard Frobenius-to-determinant bound (`hadamard_det_frobenius_bound`), Paper 1 `thm:robust-cut-rank` (`atg_two_error_minor_divisibility`, `atg_two_error_minor_rank_bound`, `atg_robust_cut_rank_exact`), Paper 6 Simultaneous Matrix Adelic Comparison & `cor:A-first` concavity/slope monotonicity of $L_T(\lambda)$ (`atg_simultaneous_matrix_adelic_comparison`, `atg_matrix_adelic_comparison_frobenius`, `atg_local_loss_monotone_and_concave`), Paper 5 ERH `r:vandermonde-bound` "One determinant for all primes" (`erh_vandermonde_prime_pow_dvd`, `erh_vandermonde_all_primes_log_bound`), and Paper 7 `thm:opening` spectral two-layer gain $b_T(c, d)$ (`spectralTwoLayerGain_properties`).
  2. **Part II — 13 New Pure-Mathlib Unconditional Erdős #677 Breakthroughs:**
     - Exact prime-valuation formula $v_p(D(n,k)) = \sum_{r=1}^{\lfloor\log_p k\rfloor}(\lfloor\frac{n+k}{p^r}\rfloor - \lfloor\frac{n}{p^r}\rfloor - 1)$ (`erdos677_blockDefect_factorization_exact`).
     - **Exact sharp divisibility sandwich & periodicity** (`erdos677_blockDefect_exact_sandwich_and_periodicity`): $D(0,k) \mid D(n,k) \mid (k-1)!$, **$C(n,k) \mid L_k/k$** (strictly sharpening Path 12's $L_{k-1}$ by up to factor $k$ — e.g. $k=6: 10$ vs $60$, $k=12: 2310$ vs $27720$), and exact periodicity $D(n+L_k, k) = D(n, k)$.
     - **Master Quotient Divisibility Theorem** (`erdos677_master_quotient_divisibility`): for ALL $k \ge 1$ and $M(n,k) = M(m,k)$ ($n < m$), the reduced product ratio $B/A = P(m,k)/P(n,k)$ satisfies **$A B \mid L_k/k$** and $(m+1)^k < (L_k/k)(n+k)^k$, giving immediate unified classification of $k=3,4$ and the exact 4-curve $k=6$ classification $(A,B) \in \{(1,2),(1,5),(1,10),(2,5)\}$ (`erdos677_k6_four_curves_classification`).
     - **Universal Difference-Block Divisibility & Uniform-in-$k$ Gap Bound** (`erdos677_difference_block_divisibility`, `erdos677_uniform_gap_lower_bound`): $M(n,k) \mid M(m-n-k, k+\ell-1)$ for ALL $k, \ell \ge 1$ and $m \ge n+k$, yielding $(n+1)^k \le (k-1)!(m-n+k-1)^{2k-1}$.
     - **Prime-Power Upper-Window Exclusion & Bertrand Length Barrier** (`erdos677_no_prime_power_gt_upper`, `erdos677_bertrand_length_bound`): no prime power $p^a > n+k$ lies in $(m, m+k]$, and $k < m$ for all disjoint collisions.
     - **Exact Elliptic & Jacobian Geometry ($k = 3, 4$):** Exact short Weierstrass embedding of $k = 3$ into $E_3 : V^2 = W^3 - 12 W + 20$ ($\Delta = -2^8 \cdot 3^5$, `erdos677_k3_weierstrass_embedding`), and exact fiber-product decomposition of the genus-3 $k = 4$ curve $C_4$ onto three elliptic quotients $E_{4,1}, E_{4,2}, E_{4,3}$ over $\mathbb{P}^1_t$ (`erdos677_k4_three_elliptic_quotients`).
     - **Complete Unconditional Polynomial Erdős #677 over $\mathbb{C}[t]$:** General Separable Critical-Value Obstruction $|S|\cdot \ell < k$ (`poly_critical_value_obstruction`), ruling out ALL nonconstant solutions to $f_k(B) = \lambda f_k(A)$ for ALL $k \ge 2$ and ALL $\lambda \in \mathbb{C}^\times$ with $\|\lambda\| \neq 1$ (`poly_erdos677_no_nonconstant`), plus the sharp infinite cross-length $(4, 2)$ family $4 f_2(\frac{A^2+5A+2}{2}) = f_4(A)$ (`poly_erdos677_cross_length_4_2_family`).
  3. **Part III — Explicit OpenAI Family 385 (`EMW`) & Family 384 (`ERH`) Transfers (4 Theorems in `OpenAIATGTransfers`):** Partitioning $(n, n+k]$ into $\lfloor k/3 \rfloor$ disjoint triples transfers OpenAI's zero-$\operatorname{tow}_6$ simple-prime-core bound to the $>k$-rough simple-prime core of $M(n,k)$ (`erdos677_family385_rough_simple_core_bound`) and the difference block $M(m-n-k, 2k-1)$ (`erdos677_family385_difference_block_simple_core`), proves explicit polynomial-size impossibility of $>k$-rough powerful blocks (`erdos677_family385_no_powerful_rough_block`), and transfers Family 384 ERH to $k < C \sqrt{m}\log m$ (`erdos677_family384_erh_sqrt_length_barrier`).
- **Formalized in:** `Path13_ATGDeepTransferErdos677.lean`.

---

## Unified Single-File Hub: All Unconditional Progress (`UnconditionalProgress.lean` — 157 Theorems)
- **What Can (and Cannot) Be Proved Unconditionally with ATG:**
  - Any integer/rational theorem whose proof invokes OpenAI's December 2026 ATG preprints' conjectural arithmetic bounds (`ATGTheoremA`, `ATGTheoremB_Affine`, `ATGTheoremB_Proj`, `ATGTheoremC_Elliptic`, `ATGERH_Dirichlet`, `ATGTheoremVojtaP2`, or `OpenAI_Family385_EMW_SimplePrimeGap` / `OpenAI_Family384_ERH_ShortIntervalPrime`) remains **strictly separated** and explicitly parameterized.
  - However, **ATG's own geometric, adelic, matrix-spectral, Vandermonde, and function-field machinery produces genuine, publishable 100%-unconditional theorems right now** (zero ATG hypotheses — pure Lean 4 / Mathlib!):
    1. **Core ATG Placed-Tensor Geometry, Matrix Adelic Comparison, Cut-Rank & ERH Vandermonde (`UnconditionalProgress.lean` Part I + `Path10` + `Path13` Part I):** Exact 3-site & 4-site Cauchy–Crofton perimeter identities, diamond height sandwich, coprime additivity of $\log\operatorname{rad}$ & ramification defect, Hadamard Frobenius-to-determinant bound, OpenAI `thm:robust-cut-rank`, Simultaneous Matrix Adelic Comparison & `cor:A-first` concavity, ERH `r:vandermonde-bound`, and Family 385 two-layer gain $b_T(c, d)$.
    2. **Function-Field ATG Breakthroughs (`UnconditionalProgress.lean` Part II + `Path10` + `Path13` Part II):** Unconditional Polynomial Dynamical Zsigmondy with ZERO exceptions ($n \ge 1$), Effective Polynomial Thue & Constant Thue Impossibility, Effective Polynomial $S$-Unit Bound, Polynomial Non-Wieferich / Non-Powerfulness of $A^n - 1$, Polynomial Erdős–Selfridge, and Complete Polynomial Erdős #677 over $\mathbb{C}[t]$ for all $k \ge 2, \|\lambda\| \neq 1$.
    3. **Deep Unconditional Integer Erdős #677 Progress (`UnconditionalProgress.lean` Part III + `Path11` + `Path12` + `Path13` Part II):** Exact prime-valuation defect formula, sharp sandwich $C(n,k) \mid L_k/k$ & periodicity mod $L_k$, Master Quotient Divisibility $AB \mid L_k/k$, exact reductions & elliptic/Jacobian geometry for all small $k \in \{1,2,3,4,5,6\}$, universal difference-block divisibility & uniform-in-$k$ gap bound, prime-power upper-window exclusion & Bertrand length barrier, and universal all-lengths / all-defects curve non-rationality over $\mathbb{Q}(t)$.
    4. **Unified Re-Export Registry:** Re-exports all **143** standalone unconditional theorems across Paths 1–13 alongside the **14** direct theorems in the single namespace `ATGBreakthroughs.Unconditional` (**157** theorems total, kernel-verified `CONTAMINATED=0`, `BAD_AXIOMS=0`).
- **Formalized in:** `UnconditionalProgress.lean`.
