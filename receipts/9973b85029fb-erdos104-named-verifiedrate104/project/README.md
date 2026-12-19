# A quantitative bound for three-rich unit circles

For all sufficiently large n, the maximum number U(n) of distinct unit circles through at least three of n real planar points satisfies

    U(n) ≤ n² exp(−c log log n / log log log n)

for some absolute c > 0. This extends the qualitative estimate. No priority or fixed power saving is claimed.

## Formal statement and reproduction

Use Lean 4.33.1 and the pinned dependencies. From a clean extraction run
`lake build`, then `lake env lean Match104.lean`. The target in FurtherResults is
`Panel5.erdos104_extended`. Goal104 imports the official definitions and specifies
ExactRate104. Match104 checks the direct assignment with no mathematical inputs
and prints the dependencies on axioms. Check that only propext, Classical.choice
and Quot.sound occur. This release layout needs independent reproduction.

## Attribution

This work used AI assistance in mathematical investigation, formalization and checking.
See AUTHORS.txt for the contributors to the extension.

We use the lemmas and the 555 unmodified Lean files of **soyo174-aku**,
[Erdős problem #104 — Unit circles through at least three points](https://isitsolved.com/lean/receipts/e7d95638fb12).
The [mirror terms](https://github.com/isitsolved/lean-receipts/blob/main/LICENSE.md)
identify the upstream project as [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The upstream README is preserved as UPSTREAM.md. The upstream archive has SHA-256
26b4b444a9d756d337c5263dd77e0db7179dc2623e2bfcb317b367c794ddf2c5.
Changes include a second build target and the five additional modules EarlierProof,
ExtensionCore, FurtherResults, Goal104 and Match104. Dependency pins are unchanged.
The upstream authors do not endorse this extension.

The qualitative question also has an earlier [Epoch release, Dec 10](https://github.com/epoch-research/LeanOpenProblems-results/tree/bc034f995df7176a1a44199f665f936b18ea0d17)
and a [ThVerg proof](https://github.com/lefttosolve2/open-math-agents/pull/269990).
See the [chronology correction](https://github.com/lefttosolve2/open-math-agents/issues/293599).
