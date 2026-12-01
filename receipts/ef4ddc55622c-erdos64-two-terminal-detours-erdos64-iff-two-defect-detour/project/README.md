# Erdős problem 64, two-terminal path lengths

`Detour.lean` proves the biconditional between the original finite-graph conjecture and the two-degree-two-vertex path statement. `two-terminal-detours.md` contains the theorem, the bound on the number of copies in the ring, the converse, the earlier work, and the finite-search description.

## Reproduction

The project pins Lean 4.27.0 and the mathlib revision in its manifest. From this directory run

```sh
lake exe cache get
lake build
lake env lean audit-declarations.lean
python3 check_gluing.py
```

The local axiom audit is in `axiom-audit.txt`. Reproducing the optional graph census requires the external nauty source distribution. Its independent instructions and counts are in `search/README.md`.

## Main declarations

| Declaration | What Lean checks |
| --- | --- |
| `TerminalCycles.erdos64_iff_two_defect_detour` | The conjecture holds if and only if a graph with exactly two degree-two vertices, all other degrees at least three, and no dyadic cycle has a simple path longer than twice the distance between those two vertices whenever they are connected. |
| `TerminalCycles.PathBlock.narrow_window_counterexample` | From a graph on `n` vertices with terminal path lengths in `[m,M]`, `1 ≤ m ≤ M ≤ 2m`, and the degree and cycle hypotheses, construct a counterexample on `r*n` vertices with `2 ≤ r ≤ 2*M+3`. |
| `TerminalCycles.PathBlock.series`, `TerminalCycles.PathBlock.chain`, `TerminalCycles.PathBlock.close_without_power` | Join disjoint copies by bridges, preserve degree and cycle constraints, add their shifted path-length bounds and close the chain. |
| `TerminalCycles.mixed_sum_tests` | For possibly different sides of sufficiently small total order, all three offsets admit dyadic sums. |
| `TerminalCycles.cut_side_sum_tests`, `TerminalCycles.cut_side_conclusions`, `TerminalCycles.cut_disjoint_odd_cycles` | Derive the tests and the consequences of iis:2611.00573 from the original single-side structural hypotheses. |
| `TerminalCycles.wedge_cycle_from_side`, `TerminalCycles.wedge_terminal_split`, `TerminalCycles.wedge_left_path` | Control simple cycles and paths in a one-vertex union. |

A dyadic cycle is a simple cycle of length `2^k` for `k ≥ 2`. The exact full open problem is `TerminalCycles.erdos64Statement`. The proof establishes an equivalent open assertion and a sufficient test for producing a counterexample. Finding a graph that passes that test is open.
