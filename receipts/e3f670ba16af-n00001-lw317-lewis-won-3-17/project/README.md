# n00001_lean

Two Lean 4 + Mathlib projects on Lewis–Won rook placements on crossword grids (arXiv:2609.03081, §3.4).

* `N00001Lean`: the conjecture IIS-N-00001 (isitsolved.com). Main theorems `N00001.conjecture_N00001`,
  `N00001.crossing_unique`.
* `LW317`: **Lewis–Won Conjecture 3.17 for every n ≥ 4.** Every maximizer m of
  `LW n m = ∑_{k=1}^m (S(m,k) k^(n-2m) k!)^2` over `2m ≤ n` lies strictly between `m_*` and `m_*+2`,
  where `m_* > 0` solves `n = log(m_*+1)/log(1+1/m_*) + 2 m_*`.
  - `LW317.lewis_won_3_17`: the theorem for n ≥ 4.
  - `LW317.m_star_exists_unique`: m_* exists and is unique for n ≥ 3.
  - `LW317.lewis_won_3_17_fails_at_three`: at n = 3, m_* = 1 and m = 1 is the only maximizer.

  Proof outline: lower endpoint by a termwise comparison (`lower_step`); upper endpoint through the
  unique crossing of N00001 (`crossing_unique`), so one comparison per row suffices: the rows
  2 ≤ s ≤ 127 are checked exactly in the kernel (`finite_rows`, `decide +kernel` on Stirling rows,
  about 20 s), and the rows s ≥ 128 analytically at t = h(s-1) (`large_rows`).
  Axioms: propext, Classical.choice, Quot.sound. No sorry, no native_decide.

Build: `lake build` (toolchain in `lean-toolchain`).
