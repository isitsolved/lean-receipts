# A uniform bound on chains of primitive sphere-radius quadruples

There is a uniform finite upper bound on simple shared-triple chains of primitive sphere-radius quadruples. This disproves arbitrarily long chains and rules out an infinite one.

Catalogue: IIS-L-18760 (https://isitsolved.com/longlist/IIS-L-18760)

Primary source: https://oeis.org/A390148

The written argument is in papers/HohnChains.pdf.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `HohnGraph.bounded_sphere_chains`
