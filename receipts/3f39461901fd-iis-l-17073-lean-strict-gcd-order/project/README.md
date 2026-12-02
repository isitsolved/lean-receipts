# The divisor ordering of generalized ménage numbers

The generalized ménage counts increase strictly with the gcd of the displacement and the size, apart from the specified six-seat exception.

Catalogue: IIS-L-17073 (https://isitsolved.com/longlist/IIS-L-17073)

Primary source: https://oeis.org/A354408

The written argument is in notes/Menage.md.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `Menage.strict_gcd_order`
- `Menage.first_minimum`
- `Menage.exceptional_values`
