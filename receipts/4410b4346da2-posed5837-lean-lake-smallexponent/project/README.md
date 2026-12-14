# Posed5837 Lean project (platform receipt bundle)

This is a Lake project packaged for the Is It Solved? whole-project Lean receipt checker.

## Pinned environment

- Lean: `leanprover/lean4:v4.33.1`
- Mathlib: `leanprover-community/mathlib4` tag `v4.33.1`
- `lake-manifest.json` pins Mathlib and its transitive dependencies to exact commits.

## Build from a clean extraction

Run in this directory:

```powershell
lake build
```

The archive is deliberately structured with `lakefile.lean`, `lean-toolchain`, and
`lake-manifest.json` at its root. The project library also declares its submodule glob,
so Lake builds both Lean source modules.

## Modules and declarations

Modules:

- `Posed5837`
- `Posed5837.Check5837`
- `Posed5837.Reduction5837`

Declarations proposed for the platform receipt:

- `Posed5837.allChecks` — kernel reduction of the finite Boolean certificate.
- `Posed5837.smallExponent` — the finite small-exponent consequence in the gcd-two calculation.
- `Posed5837.trinomial_iff` — the general polynomial/trinomial irreducibility equivalence.

## Scope limitation

This project does **not** formalize the complete paper, Theorem 1, Theorem 2, the density estimate,
or the full conjecture. It formalizes only the declarations listed above. The local/analytic
arguments and Python modular certificate are not Lean proofs in this project. `support/` contains
source/supporting files for reference; it is not part of the Lean library.

The Lean build has not been executed in this packaging environment because Lean/Lake is not
installed here. Run `lake build` after extracting this archive before submitting a receipt.
