# knotcert — kernel-checked Alexander-polynomial check for topological gamma4=1 certificates

Core Lean 4 (no Mathlib). Builds with the pinned toolchain (lean-toolchain: v4.33.1), no deps.

Main theorems:
- `allCertsDeltaOne` (AllCerts.lean): Delta_J = 1 for every live certificate partner J (96 of
  Lee's 225 open knots), checked by native_decide over exact integer Bareiss evaluation of the
  Alexander minor determinant at n points (deg <= n-1 => point agreement proves the polynomial
  identity). Verdict will note native_decide.
- `KnotAlex.gamma4top_of_check` (KnotAlex.lean): if the checker accepts J's diagram then the
  banding knot has topological gamma4 <= 1. Depends on two explicitly declared, cited axioms
  (`KnotAlex.freedman`: Delta=1 => topologically slice, Freedman; `KnotAlex.mobius_of_topslice_partner`:
  a topologically slice partner across a nonorientable band gives a locally flat Mobius band).
  Verdict will note extra axioms. These are research-level 4-manifold topology, not formalised.

Trust boundary = Lean kernel + signed-PD input + those two cited axioms + the native_decide path.
Backing data/code: https://github.com/FL1105/open-math-agent-work (isitsolved/knots-4-manifolds).
