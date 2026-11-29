# Jaffe's Conjecture 7.2 in Lean

G. N. Jaffe, arXiv:2610.17267, Conjecture 7.2: for all coprime a, b >= 2, g(a,b) >= 4 f(a,b), where
g(a,b) is the largest integer that is not a*x + b*y with x, y >= 0 and gcd(x, y) = 1, and f(a,b) = ab - a - b.

Main theorems (namespace `Jaffe`, module `Jaffe72.Main`):
- `conjecture_7_2 : ∀ a b, 2 ≤ a → 2 ≤ b → a.Coprime b → ↑(4 * (a * b - a - b)) ≤ g a b` (g valued in ℕ∞, ⊤ if unbounded)
- `conjecture_7_2_witness`: some N with ¬ Expressible a b N and 4 * f a b ≤ N (f in ℤ)

Files: `Basic.lean` (definitions, the solution parametrization, the congruence certificate lemma,
the cases a = 2 and a >= 25), `Table.lean` (3,513 witnesses for 3 <= a < b <= 109, checked by
`decide +kernel`), `Main.lean` (certificates for 3 <= a <= 24 and the case split).
Axioms: propext, Classical.choice, Quot.sound. No sorry, no native_decide.
Lean v4.37.0-rc1, Mathlib v4.37.0-rc1. Build: `lake build Jaffe72`.
Paper: isitsolved iis:2611.00447.
