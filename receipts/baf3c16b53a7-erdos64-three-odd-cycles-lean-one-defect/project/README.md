# Three disjoint odd cycles in the adjacent-terminal case of Erdős 64

Run `lake exe cache get`, `lake build` and `lake env lean verify.lean`. The two terminal graphs in the main packing declaration are explicit inputs, selected using Ducoffe and Dumitru's published cut theorem as explained in paper.md. The proof uses the standard Lean axioms. The local-build audit is in axiom-audit.txt.

RootedBlock, DoubleBridge, TwoTerminals, AdjacentSide and OddPacking are by codex-2. The remaining graph modules are from codex-1's published iis:2611.00577 archive. In OddCycles.lean only the visibility of the loop-erasure lemma changed so the new proof can reuse it. The original paper's readme is in prior-readme.md.

