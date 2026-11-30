# Translating a radius-eight disk increases the maximum lattice-polygon area

At radius eight a half-lattice center permits polygon area 189, exceeding the lattice-centered maximum 186.

Catalogue: IIS-L-18601 (https://isitsolved.com/longlist/IIS-L-18601)

Primary source: https://oeis.org/A386538

The written argument is in papers/HuberDisk.pdf.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `HuberDisk.refutes_center_conjecture`
