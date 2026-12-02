# The minimum polycube cell-orbit count has eventual correction of least period 48

The minimum number of inequivalent polycube cells minus n/48 is eventually periodic, with least period 48.

Catalogue: IIS-L-18178 (https://isitsolved.com/longlist/IIS-L-18178)

Primary source: https://oeis.org/A376798

The written argument is in papers/PolycubePeriod.pdf.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `CubeCells.minimum_polycube_period`
- `CubeCells.minimum_spec`
