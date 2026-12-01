# Exactly one vertex is overwritten in Nagy’s rotating stars

In Nagy’s rotating-star construction the second vertex of the 2-star overwrites the 1-star. No other vertices coincide.

Catalogue: IIS-L-18572 (https://isitsolved.com/longlist/IIS-L-18572)

Primary source: https://oeis.org/A385330

The written argument is in papers/RotatingStars.pdf.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `RotatingStars.only_overwrite`
