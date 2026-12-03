# Twelve doubling sequences describe Dobbelaere’s greedy fourth powers

Dobbelaere’s greedy fourth-power sequence satisfies a(n) = 2a(n−12) for every n > 25. Its terms consist of twelve explicitly determined odd seeds times powers of two.

Catalogue: IIS-L-22811 (https://isitsolved.com/longlist/IIS-L-22811)

Primary source: https://oeis.org/A321291

The written argument is in papers/Quartic.pdf.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `QuarticGreedy.greedy_explicit`
- `QuarticGreedy.greedy_doubling`
