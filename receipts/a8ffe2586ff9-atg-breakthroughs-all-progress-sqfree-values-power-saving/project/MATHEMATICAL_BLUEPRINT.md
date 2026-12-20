# Mathematical Blueprint: Five High-Leverage Breakthroughs Where ATG Works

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

## Path 2: Effective Finiteness of Powerful Terms & Perfect Powers in Ternary LRS
- **Problem:** Prove effective finiteness of $S_0$-powerful terms (and perfect powers $u_n = \pm y^m$, $m \ge 2$ varying) in non-degenerate ternary integer linear recurrence sequences $u_n$.
- **Classical Bottleneck:** Schmidt's Subspace Theorem is ineffective; Baker's method only handles binary recurrences (1 logarithm) and fails on 3-term dominant sums.
- **ATG Input:** Effective Truncated Vojta on $(\mathbb{P}^2, L_0 + L_1 + L_2 + L_3)$ at $\varepsilon = 1/4$ off a computable finite set of exceptional curves.
- **Mechanism:** Map the ternary recurrence orbit to $\mathbb{P}^2$ where $u_n = 0$ defines the fourth hyperplane $L_3$. Off exceptional curves, truncated Vojta yields $\frac{3}{4} h(x_n) \le \log \operatorname{rad}(u_n) + C_V$, whereas $S_0$-powerfulness forces $\log \operatorname{rad}(u_n) \le \frac{1}{2} \log |u_n| + O_{S_0}(1)$, creating a $\frac{1}{4}$ exponent surplus. On exceptional curves, Galois non-resonance of cubic discriminants reduces vanishing to a strictly dominant monomial ($\Delta > 0$, zero Baker) or a conjugate pair ($\Delta < 0$, 2-log Baker).
- **Formalized in:** `Path2_TernaryRecurrence.lean`.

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
