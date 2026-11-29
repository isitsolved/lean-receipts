# Every three-coloring of the nine-row triangular grid has a monochromatic equilateral triangle

Every 3-coloring of the 45 lattice points in the nine-row triangle contains a monochromatic equilateral triangle.

Catalogue: posed-1884 (https://isitsolved.com/posed#p1884)

Primary source: https://arxiv.org/html/2405.12321#Thmquestion2

The written argument is in papers/triangular.pdf.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `TriangularRamsey.no_proper_three_coloring`
