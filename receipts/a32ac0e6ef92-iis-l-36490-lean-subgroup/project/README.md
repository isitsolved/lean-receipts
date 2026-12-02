# Axial lattice images for additive and multiplicative algebraic actions

Skutin’s union of normalized lattice images on an axis is a subgroup for an algebraic additive-group action. A six-dimensional multiplicative-group action gives a union containing 2 and 7 but missing 1. For the zero operator the stipulated least scale does not exist.

Catalogue: IIS-L-36490 (https://isitsolved.com/longlist/IIS-L-36490)

Primary source: https://mathoverflow.net/questions/383352

The written argument is in notes/Axial.md.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `Axial.AdditiveAction.subgroup`
- `Axial.Multiplicative.counterexample`
- `Axial.no_minimum_at_zero`
