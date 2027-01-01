# A polynomial-time algorithm for treewidth of planar graphs

Lean 4 formalization accompanying [Tom C. van der Zanden's paper](https://hexagonmath.org/2612.13463v1). The proofs were developed by Tom C. van der Zanden ([@TomvdZanden](https://github.com/TomvdZanden)) with OpenAI Codex. The AI system produced Lean definitions and proofs and iterated on them using the Lean checker.

## What is formalized

The main results establish the two algorithmic conclusions of Theorem 1.1 with the treewidth convention specified below.

* [`Planar.planar_treewidth`](PlanarTreewidth/Part33.lean) proves [`Planar.Target`](PlanarTreewidth/Statement.lean). A single deterministic multitape machine computes the exact integer treewidth of every finite planar simple graph. There are fixed positive integers `C` and `k` such that the machine halts within `C * (x.length + 1)^k` steps on **every** bitstring `x`.
* [`PlanarVerification.width_and_decomposition`](PlanarTreewidth/Optimal.lean) gives a machine with the same kind of uniform guarantee that writes both the minimum width and an optimal tree decomposition. The output encodes named bags and links. The validity predicate supplies a finite tree with exactly the listed bags and adjacencies, an injective name for each node and the optimal bound on every bag size. The same file proves that the diagram code is injective.

The input contains the vertex count in unary, a zero delimiter and the strict upper triangle of the adjacency matrix. The only promise is the existence of an injective drawing with simple continuous edges meeting only at shared endpoints. The machine receives no drawing. Isolated vertices, disconnected graphs and the empty graph are included. Width is the largest bag cardinality minus one in the integers. The empty graph has width −1.

**Empty graph convention.** [Section 2 of the preprint](https://hexagonmath.org/pdf/2612.13463v1#page=3) assigns width 0 to the empty graph by convention. The formal statement applies the integer formula to that case as well. A tree with one node and an empty bag attains the optimum in either convention. To implement the preprint's convention, return 0 and that tree when the vertex count is zero. This change leaves every other input and the polynomial bound unaffected.

The formalization proves existence and correctness of uniformly polynomial algorithms. The constants in the formalized counting estimates can differ from the paper. These theorems leave the degree existential and give no practical running-time guarantee.

## How to check the source

Install [elan](https://lean-lang.org/install/) and run the following from the directory containing this file.

~~~sh
lake exe cache get
lake build PlanarTreewidth
lake env lean Check.lean
~~~

The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` in [the manifest](lake-manifest.json). The first command retrieves precompiled Mathlib dependencies. The second builds the proofs from source. [Check.lean](Check.lean) displays the target, both main theorem signatures and the axiom reports. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

The project contains all local definitions and proofs. It requires no files from the original working directory. [The source index](Index.md) maps the original module names in the source comments to 33 numbered files, grouped in dependency order to keep the archive small.

## Reading the proof

Start with [the statement](PlanarTreewidth/Statement.lean), then the last section of [Part 33](PlanarTreewidth/Part33.lean). The proof works with **capacity**, the maximum allowed bag cardinality. A procedure that decides feasibility and supplies a witness suffices. Searching capacities from zero up to the number of vertices recovers the first feasible one. Its predecessor in the integers is the optimum width.

| Where to look | What is proved |
| --- | --- |
| [Part 5](PlanarTreewidth/Part05.lean) | The machine calculus, timer, signed output and optimization over capacities. The device and its polynomial bound are fixed before the input is quantified. |
| [Parts 8](PlanarTreewidth/Part08.lean), [9](PlanarTreewidth/Part09.lean) and [24](PlanarTreewidth/Part24.lean) | A continuous drawing yields a finite grid minor and a plane rotation. Separate algorithmic lemmas recover the necessary embedding information from the graph. |
| [Parts 9](PlanarTreewidth/Part09.lean), [10](PlanarTreewidth/Part10.lean) and [32](PlanarTreewidth/Part32.lean) | Balanced passages through regions between fixed sites, together with the finite candidate lists and the algorithm for constructing the passages. |
| [Part 23](PlanarTreewidth/Part23.lean) | `Filter.compared` bounds disagreements between two descriptions using ordered contacts in a plane map. |
| [Part 26](PlanarTreewidth/Part26.lean) | Reduction to the case that remains after small separators have been treated. |
| [Parts 32](PlanarTreewidth/Part32.lean) and [33](PlanarTreewidth/Part33.lean) | Necessary proposals survive the tests. The number of surviving boundaries is polynomial. The resulting program performs the required search. |
| [Optimal.lean](PlanarTreewidth/Optimal.lean) | The witness-producing theorem, uniqueness of the encodings and checks of the empty graph, a singleton and a single edge. |

## Sources and attribution

* T. C. van der Zanden, [A polynomial-time algorithm for treewidth of planar graphs](https://hexagonmath.org/2612.13463v1), 31 December 2026.
* H. L. Bodlaender, [Treewidth, §4.6 in the report of Dagstuhl Seminar 16221](https://doi.org/10.4230/DagRep.6.5.94).
* The public [Left to Solve statement by @HenryHe520](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/b2-tcs-0771.lean) supplies the graph, tape and machine conventions. Its unproved declaration was removed and its proposition is stated separately as `Planar.Target`. See the accompanying [Apache 2.0 license](licenses/LeftToSolve-Apache-2.0.txt) and [notice](licenses/LeftToSolve-NOTICE.txt).
* Portions of the tree and rotation arguments adapt the author's earlier Lean work on subgraph reconfiguration. The relevant source sections carry attribution.
