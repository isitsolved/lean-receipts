# The least missing value among bounded-start Lucas sequences

If Fₖ ≤ n < Fₖ₊₁, the smallest missing value in the Lucas sequences with bounded initial pair is (n+1)Fₖ₊₂ − FₖFₖ₊₁.

Catalogue: IIS-L-17075 (https://isitsolved.com/longlist/IIS-L-17075)

Primary source: https://oeis.org/A354414

The written argument is in papers/Katsumoto.pdf.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `Katsumoto.A354414`
- `Katsumoto.difference_iff`
