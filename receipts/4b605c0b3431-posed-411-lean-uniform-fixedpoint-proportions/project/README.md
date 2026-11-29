# The Wallis limit for fixed points in nearly increasing permutations

For fixed m and a uniform permutation with longest increasing subsequence of length n−m, the limiting mean fraction of fixed points is the integral of sin(x)^(2m+1) from 0 to π/2.

Catalogue: posed-411 (https://isitsolved.com/posed#p411)

Primary source: https://arxiv.org/html/2605.00378#S1.Thmtheorem6

The written argument is in papers/wallis.pdf.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `WallisEncoding.uniform_fixedPoint_proportions`
