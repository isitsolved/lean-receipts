# Continued-fraction convergents among Israel’s record approximations to √2

Every continued-fraction convergent of √2 except 1 occurs among Israel’s record approximations. The value 1 never occurs.

Catalogue: IIS-L-15375 (https://isitsolved.com/longlist/IIS-L-15375)

Primary source: https://oeis.org/A309815

The written argument is in papers/SqrtTwoRecords.pdf.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `SqrtTwoRecords.conjecture`
- `SqrtTwoRecords.initial_absent`
