# ZMD Math Lab · TanComplete

Lean companion to the accompanying preprint, 28 December 2026.

Adjacent normalized Taylor remainders of the squared tangent. The entry module TanComplete.lean proves the coefficient formula, the positive expansion of the deficit, strict concavity and the two derivative sign assertions. TanT.lean uses iterated derivatives of Real.tan squared. The parameter n corresponds to remainder index 2n−1.

## Reproduction

Lean 4.27.0 and mathlib v4.27.0, locked in the manifest. In a fresh directory run

    lake exe cache get
    lake build

The included verification log records the SHA-256 of the original source files, a separate compilation and a Lean kernel replay of the project declarations. No external service verdict is implied.

## Modules

- TanCoeff
- TanCoeffs
- TanComplete
- TanCut
- TanPartial
- TanRatio
- TanRec
- TanRecip
- TanSeries
- TanSigns
- TanSmooth
- TanSum
- TanT
- TanW
