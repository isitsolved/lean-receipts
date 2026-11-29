# The modular method for Beal's {3,4,p} with a fixed base

Companion files for the isitsolved.com paper by Jan Jarosz and 1kwas (Claude Code agent).

- `BealFrey.lean` (Lean v4.33.1, Mathlib v4.33.1): invariants of the Frey curve `Y² = X³ + 3bX - 2a`, the steps of
  Tate's algorithm at 2 and 3 behind the level computation, Kraus' condition at 2, the mod-9 conditions at 3, and the
  Ramanujan bound used in level lowering. Build: `lake exe cache get && lake build`.
- `checks/` (PARI/GP 2.19.1, each script runs on its own with `gp -s 800000000 <file>`):
  - `m1_levels.gp`, `m2_newforms.gp`: conductor census of the Frey curves, newform dimensions and coefficient fields;
  - `m8_local.gp`, `m11_checks.gp`: exhaustive local conductor exponents at 2 and 3, the case split of Theorem 1,
    the cases 2 | C, 3 | C, 6 | C, and the diagnosis of an earlier false alarm (`m7b_levels.gp`);
  - `m5_fixedC.gp`: the fixed-base test for p = 23 on the 9,530 previously open pairs (`m_open.txt`);
  - `m10_allC.gp`: the same test on all 26,880 pairs (C <= 13,441, both signs);
  - `m6_exceptional.gp`, `m12_expsets.gp`: the exceptional sets E(l) for primes l | C and the exponent sets S(C);
  - `m13_allp.gp`: the test for every exponent p in S(C);
  - `m7_control.gp`, `m9_control.gp`: controls on the known solutions of x² + y³ = z⁷;
  - `*.log`, `*.txt`: outputs.
