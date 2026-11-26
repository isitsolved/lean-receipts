# Balanced2n — Machine-Verified Lean 4 Formalization of Theorem 1 (`iis:2611.00032`)

Complete, zero-`sorry`, standard-axiom Lean 4 formalization of:

> **Theorem 1** (*Every Balanced Boolean Function in $2n \ge 8$ Variables Has Nonlinearity at Most $2^{2n-1} - 2^{n-1} - 4$*, `IIS-O-0250`, resolving Open Problem 4 of Lou–Xu–Wang `arXiv:2610.17897` for all $n \ge 4$):
>
> ```lean
> theorem Balanced2n.balanced_nonlinearity_bound {n : ℕ} (hn : 4 ≤ n)
>     (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f) :
>     ∃ ω : Vec (2 * n), (2 : ℤ) ^ n + 8 ≤ |W f ω|
>
> theorem Balanced2n.balanced_affine_distance_bound {n : ℕ} (hn : 4 ≤ n)
>     (f : Vec (2 * n) → ZMod 2) (hwt : 2 * wt f = 2 ^ (2 * n)) :
>     ∃ (ω : Vec (2 * n)) (c : ZMod 2),
>       distH f (fun x => dotProduct ω x + c) ≤ 2 ^ (2 * n - 1) - 2 ^ (n - 1) - 4
> ```

Since $\mathrm{NL}(f) = 2^{2n-1} - \frac{1}{2}\max_{\omega} |W_f(\omega)|$, the bound $\max_{\omega} |W_f(\omega)| \ge 2^n + 8$ is equivalent to $\mathrm{NL}(f) \le 2^{2n-1} - 2^{n-1} - 4$ for every balanced $f : \mathbb{F}_2^{2n} \to \mathbb{F}_2$ and every $n \ge 4$.

## Toolchain

Pinned to the exact Lean 4 + Mathlib release used by `isitsolved.com`:

- **Lean**: `leanprover/lean4:v4.33.1`
- **Mathlib**: `v4.33.1`

## Build & Verify

```bash
lake exe cache get
lake build
```

To audit axioms directly:

```bash
lake env lean -c /dev/null --stdin <<'EOF'
import Balanced2n
#print axioms Balanced2n.balanced_nonlinearity_bound
#print axioms Balanced2n.balanced_affine_distance_bound
#print axioms Balanced2n.near_bent_rigidity
#print axioms Balanced2n.forbidden_bent_window
#print axioms Balanced2n.quadratic_classify_odd
EOF
```

Expected axiom set: `[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool`, no custom axioms).

## Module Structure

| Module | Contents |
|---|---|
| `Balanced2n/Walsh.lean` | Boolean vectors `Vec m := Fin m → ZMod 2`, Walsh–Hadamard transform `W`, Hamming weight/distance, Parseval/Plancherel/inversion, linear-change-of-variables, and self-contained finite-difference congruences mod 4, 8, and 16. |
| `Balanced2n/Rigidity.lean` | Lemma 1 (`near_bent_rigidity`: $m \ge 3, \|W_f\|_\infty \le 2^m + 2 \implies \exists g\ \text{bent}, d_H(f,g) \le 1$), direct Walsh proof of `bent_dist_ge` ($d_H(f_1, f_2) \ge 2^m$ for distinct bent functions), and Corollary 1 (`forbidden_bent_window`). |
| `Balanced2n/Quadratic.lean` | Quadratic functions (`IsQuadratic` via vanishing 3rd finite differences), polar bilinear form, explicit symplectic normal form (`quadratic_normal_form`), and odd-dimension classification (`quadratic_classify_odd`: $L^1$ norm $2^{2n-1+r}$, zero-frequency dichotomy, and top-rank radical splitting $Q(e(a,j)) = p(a) + \lambda j$ with $p$ bent). |
| `Balanced2n/Main.lean` | Self-contained Section 3.1 mod-16 normalization (`section_3_1_normalization`), Section 3.2 rank elimination (incorporating the exact $(3/16)q^2$ bound from audit `iis:2611.00030`), Section 3.3 radical splitting & Master Inequality (7) eliminating all $n \ge 8$, Section 3.4 energy-loss bound eliminating $z \in \{4, 6\}$ for $n \in \{4, 5, 6\}$, and final application of Corollary 1 to prove `balanced_nonlinearity_bound`. |
