# A smaller enclosing primitive Pythagorean triangle at step 95

At step 95, Huber’s greedy primitive right triangle has semiperimeter 10353. A different primitive right triangle of semiperimeter 10234 strictly encloses the preceding one.

Catalogue: IIS-L-18304 (https://isitsolved.com/longlist/IIS-L-18304)

Primary source: https://oeis.org/A379600

The written argument is in papers/HuberTriangles.pdf.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `HuberTriangle.source_conjecture_false`
