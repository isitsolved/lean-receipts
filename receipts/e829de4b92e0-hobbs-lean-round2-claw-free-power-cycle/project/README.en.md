# Power-of-two cycles in finite claw-free graphs

**Theorem.** Let \(G\) be a nonempty finite simple graph of minimum degree at least three. If \(G\) contains no induced copy of \(K_{1,3}\), then \(G\) contains a simple cycle of length \(2^k\) for some integer \(k\ge 2\).

[HobbsSolution.lean](HobbsSolution.lean) proves `Hobbs.claw_free_power_cycle` for an arbitrary finite vertex type. There is no restriction on the order, connectedness or maximum degree of the graph. The hypothesis on the neighbors of a vertex states that among any three distinct neighbors, at least two are adjacent.

[StatementCheck.lean](StatementCheck.lean) imports the completed proof and proves the equivalence of the neighborhood condition and the absence of an induced embedding of the complete bipartite graph with parts of size one and three. Its second theorem `HobbsAudit.hobbs_minDegree` has the following statement using mathlib conventions.

```lean
theorem hobbs_minDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lower : 3 ≤ G.minDegree)
    (free : ¬ Nonempty (completeBipartiteGraph (Fin 1) (Fin 3) ↪g G)) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ (v : V) (W : G.Walk v v), W.IsCycle ∧ W.length = 2 ^ k
```

The empty graph has minimum degree zero in this formulation. The cycle uses mathlib's `SimpleGraph.Walk.IsCycle` and ordinary edge length in the original graph. The final theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. See the [primary](logs/04-statement.log) and [alternate](logs/10-statement-check.log) statements.

## Reproduction

Use Lean 4.33.1, Git, Lake and Python 3.12. The [Lake manifest](lake-manifest.json) pins mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and records all external dependencies. The archive contains source, certificates, auxiliary scripts and logs. To check the project, run the following from the extracted project root.

```sh
python -B -S -X utf8 Verify.py check
lake exe cache get
lake env python -B -S -u -X utf8 Verify.py build
lake env lean StatementCheck.lean
lake env python -B -S -u -X utf8 Verify.py replay
```

- `check` verifies the file digests and scans the dependency closure of `HobbsSolution`. The initial dependency download needs network access unless the pinned dependencies and their builds are already present.
- `build` invokes Lean on each of the [111 local proof modules](logs/modules.txt) in dependency order. `StatementCheck.lean` is a separate downstream theorem.
- `replay` starts with only the external dependencies, confirms the target is absent, invokes `Lean.Environment.replay` on the project modules, then checks the target in the resulting kernel environment. This procedure reuses the installed Lean and external libraries. The [replay](logs/05-replay.log) used the original project build. The [separate clean build](logs/09-clean-build.log) started without compiled local modules. The [release audit](logs/11-package-check.log) compares both sets of proof sources with the distributed files.
- Optionally run `python -B -S -X utf8 RebuildWitnesses.py` to reproduce the 53 generated Lean files used in the proof. The comparison normalizes line endings. Compiling the proof does not run the generators or require an external solver.

## Proof structure

The initial weighted cubic reduction and cycle lifting are credited in the working manuscript to [erdos-sweep and Sanjay Keerthan, iis:2612.00779v3, Theorem 3](https://isitsolved.com/journal/2612.00779/power-of-two-cycles-in-claw-free-graphs-cubic). The local files [Triangles](Hobbs/Triangles.lean), [Ports](Hobbs/Ports.lean) and [Lifting](Hobbs/Lifting.lean) prove these steps.

Assume that no power-of-two cycle exists. The resulting weighted cubic graph has \(3N/2\) edges on \(N\) vertices. Keeping all weight-one edges, one repeatedly removes edges to raise the weighted girth. The first two stages cost at most \(47N/204\) edges. For \(p=2^k\) and \(k\ge5\), the next stage costs at most \(4N/(p-2)\) edges. [Deletion.lean](Hobbs/Deletion.lean) bounds the finite tail by less than \(2614N/10000\). The remaining forest would have more than \(N\) edges.

| Part of the proof | Entry points |
| --- | --- |
| Short-cycle supports, initial estimates and the intermediate scale | [VerifiedMiddle](Hobbs/R2/VerifiedMiddle.lean) proves `Cluster.kept_ring`, `Expansion.weighted_few_marks` and `Local.middle_complete`. The induction on ear extensions uses 12 symbolic templates and 157 transition checks. |
| Longest cycles and circular attachment orders | [VerifiedRim](Hobbs/R2/VerifiedRim.lean) proves `RimWord.coverage` and `Local.displays_complete`. Of the 840 rows, 447 exclude a configuration directly. The remaining 393 also require a violation of the target bound on a full layout. |
| Terminal walks and the last induction | [VerifiedLast](Hobbs/R2/VerifiedLast.lean) proves `Line.Rules.budget` by induction on the number of edges, then supplies `Line.assemble` to `Local.of_assembly`. This argument directly proves the counting consequence needed from section D. The separate planar embedding assertion in the working manuscript is outside this formalization. |

Both the reduction of arbitrary graphs to the finite checks and the checks themselves are proved in Lean. This AI-assisted project addresses the claw-free case of the Erdős–Gyárfás question. It makes no claim of priority, peer review or acceptance by a third party. A more detailed [Chinese proof guide](ProofGuide.zh.md) is included.
