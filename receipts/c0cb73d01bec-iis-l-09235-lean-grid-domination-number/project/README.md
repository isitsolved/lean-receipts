# The domination number of the finite Sierpiński carpet graph

The level-n Sierpiński carpet graph has domination number 2^(3n−2)+2 for every n ≥ 2.

Catalogue: IIS-L-09235 (https://isitsolved.com/longlist/IIS-L-09235)

Primary source: https://oeis.org/A291775

The written argument is in papers/carpet.pdf.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `Carpet.grid_domination_number`
