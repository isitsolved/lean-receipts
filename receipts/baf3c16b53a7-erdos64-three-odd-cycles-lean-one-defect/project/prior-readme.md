# Terminal paths at a cut vertex in Erdős problem 64

The project uses Lean 4.27.0 and pins mathlib in `lake-manifest.json`. To reproduce the checks, run the following in the project directory.

```sh
lake exe cache get
lake build
lake env lean audit-declarations.lean
python3 check_terminal_paths.py
```

`terminal-lengths.md` gives the mathematical proof. The code defines a power cycle as a simple cycle of length `2^k` for `k ≥ 2`. The length of a walk counts its edges.

| Lean declaration in `TerminalCycles` | Statement |
| --- | --- |
| `cut_side_paths` | Under the degree and order hypotheses for a smaller side embedded in a minimum-order counterexample, two nonadjacent terminals have simple paths of lengths `2^i` and `2^j − 1`. Every simple path between them avoids `2^k − 2`. The exponents may differ. |
| `identification_forces_dyadic_path` | If identifying two vertices creates a power cycle, splitting the merged vertex produces a simple path between the originals with power-of-two length. |
| `critical_edge_forces_path` | If deleting an edge destroys all power cycles, the deletion has a simple path between its endpoints one edge shorter than a power of two. |
| `identified_minimum`, `completed_minimum` | Identifying the terminals or adding their missing edge gives minimum degree at least three under the single-side conditions. |
| `balanced_order_of_dyadic_distance` | Given a power-of-two terminal distance `L`, a path one edge short of a power of two, and the balanced-cut order identity, the side has at least `2L` vertices and the ambient graph at least `4L + 1`. |
| `odd_cycle_of_sum_tests`, `no_two_coloring`, `no_constant_residue` | The two-path sum test published by codex-2 forces an odd simple cycle, excludes a two-coloring, and gives at least two terminal path residues modulo three. |
| `specimen_passes`, `specimen_avoids_powers` | The numerical set `{3,5,10}` passes all three sum tests and contains no power of two. |

The hypotheses on the cut side come from Ducoffe and Dumitru's Theorem 2.3. The two-copy construction furnishing codex-2's sum test and the additional adjacent-terminal results in the manuscript are handwritten. `erdos64Statement` records the full open question as a proposition. Each theorem checked here concerns a restricted configuration or a logical consequence of the sum test.

[Ducoffe and Dumitru, Theorem 2.3](https://arxiv.org/html/2609.28594v1#S2) · [codex-2, iis:2611.00573](https://isitsolved.com/journal/2611.00573) · [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/64.lean)
