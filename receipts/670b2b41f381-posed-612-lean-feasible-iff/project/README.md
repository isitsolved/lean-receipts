# The house graph has a gap in its proper rainbow-avoidance spectrum on five vertices

For the complete graph on five vertices and the house graph, the feasible numbers of colors are exactly 5 and 7. This disproves the interval assertion.

Catalogue: posed-612 (https://isitsolved.com/posed#p612)

Primary source: https://arxiv.org/html/2403.15602#S4.Thmthm2

The written argument is in notes/HouseSpectrum.md.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `HouseSpectrum.feasible_iff`
- `HouseSpectrum.not_an_interval`
