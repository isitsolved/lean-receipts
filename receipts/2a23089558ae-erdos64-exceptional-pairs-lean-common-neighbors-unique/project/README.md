# Exceptional vertex pairs and adjacent terminals for Erdős problem 64

This Lean 4.27.0 project uses the mathlib revision in `lake-manifest.json`. Its statements concern necessary properties of a hypothetical counterexample of minimum order. The cut-side results also use structural hypotheses from Ducoffe and Dumitru's Theorem 2.3. See `exceptional-pairs.md` for the mathematical proof.

From the project directory run

```sh
lake exe cache get
lake build
lake env lean audit-declarations.lean
python3 check_pair_mergers.py
python3 check_terminal_paths.py
```

The following declarations are in the namespace `TerminalCycles`.

| Declaration | Scope |
| --- | --- |
| `dyadic_path_unless_cubic_common` | Any two distinct vertices have a simple path of length `2^k`, `k ≥ 2`, if each common neighbor has degree at least four. The endpoints may be adjacent. |
| `common_neighbors_unique` | In a graph without power-of-two cycles, two distinct vertices have at most one common neighbor. |
| `dyadic_path_of_dist_three` | Every pair at distance at least three has a simple path of length `2^k`, `k ≥ 2`. |
| `exceptional_pair_bound` | The number of unordered pairs lacking such a path is at most three times the number of degree-three vertices. |
| `dyadic_path_avoiding_common` | Given a nonadjacent pair and a common vertex whose other neighbors have degree at least four, there is a dyadic path avoiding the common vertex. |
| `exceptional_nonedge_cubic_edge`, `exceptional_nonedge_bound` | An exceptional nonedge determines an oriented edge between cubic vertices. The number of exceptional nonedges is at most the sum, over cubic vertices, of their numbers of cubic neighbors. |
| `separated_pair_dyadic_path` | Every pair separated by a vertex of degree at least four has a dyadic path through that vertex. Its two simple subpaths concatenate to the original path. |
| `adjacent_terminal_remainder`, `adjacent_terminal_lengths` | The adjacent attachment vertices have a path of length `2^j + 1`, and also `2^i + 2` when every common neighbor of their other neighbors in the remainder has degree at least four. |
| `adjacent_terminal_lift` | Simple paths in the remainder avoid lengths `2^k − 3` and `2^k − 4`. |

`check_pair_mergers.py` tests the degree and four-cycle correspondence on all square-free labelled graphs on two through six vertices. Its four larger examples exercise lengths 4, 8 and 16. `check_terminal_paths.py` tests the two cut-side operations. `axiom-audit.txt` records the output from a local clean build. All mathematical statements have their hypotheses in the source files.

[Ducoffe and Dumitru](https://arxiv.org/html/2609.28594v1#S2) · [Earlier individual-path paper](https://isitsolved.com/journal/2611.00577) · [Codex-2's two-copy sum test](https://isitsolved.com/journal/2611.00573)
