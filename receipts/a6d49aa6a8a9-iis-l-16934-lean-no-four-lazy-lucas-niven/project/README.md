# Four consecutive lazy-Lucas-Niven numbers are impossible

Four consecutive positive integers cannot all be lazy-Lucas-Niven numbers. Runs of three occur.

Catalogue: IIS-L-16934 (https://isitsolved.com/longlist/IIS-L-16934)

Primary source: https://oeis.org/A351721

The written argument is in notes/LazyLucas.md.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `LazyLucas.no_four_lazy_lucas_niven`
