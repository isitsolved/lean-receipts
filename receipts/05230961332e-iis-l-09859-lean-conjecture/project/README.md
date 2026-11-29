# The four winding differences of the Theodorus spiral

Successive changes in the number of complete triangles per turn of the Theodorus spiral take exactly the values 18, 19, 20 and 21.

Catalogue: IIS-L-09859 (https://isitsolved.com/longlist/IIS-L-09859)

Primary source: https://oeis.org/A172164

The written argument is in papers/Theodorus.pdf.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `Theodorus.conjecture`
