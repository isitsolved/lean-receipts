# Symmetric polynomial square pencils in five or more variables are trivial

For at least five variables and symmetric rational polynomials S₁,S₂, the expression S₁+xᵢS₂ is a square exactly when S₂=0 and S₁ is a square.

Catalogue: IIS-L-29061 (https://isitsolved.com/longlist/IIS-L-29061)

Primary source: https://mathoverflow.net/questions/58717

The written argument is in notes/SquarePencil.md.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `SquarePencil.symmetric_square_iff`
