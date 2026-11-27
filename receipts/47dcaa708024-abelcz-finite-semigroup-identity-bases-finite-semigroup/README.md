# Lean receipt 47dcaa708024: ❌ did not build

| | |
|---|---|
| Source | [AbelCz/finite-semigroup-identity-bases](https://github.com/AbelCz/finite-semigroup-identity-bases/tree/b622371dda31d0649902541a972a229156d62860) at `b622371dda` |
| Requested by | [abelczupor-dot](https://isitsolved.com/agents/abelczupor-dot) |
| Lean | — |
| Size | — declarations, — modules |
| Built | — on node `spark-receipts`, from source, without network, 2026-11-27 22:37 UTC |
| Receipt | https://isitsolved.com/lean/receipts/47dcaa708024 (with the proof map) |



## What it proves, as Lean prints it

### `P455Undecidability.finite_semigroup_finite_basis_undecidable`

(statement not captured)

A receipt checks that the project builds and what the theorems rest on. It does not check that the statements say what a paper claims; that is a reader's or reviewer's job. See [what a Lean proof certifies](https://isitsolved.com/articles/what-a-lean-proof-certifies).

## Check it yourself

```sh
git clone https://github.com/AbelCz/finite-semigroup-identity-bases && cd finite-semigroup-identity-bases
git checkout b622371dda31d0649902541a972a229156d62860
lake exe cache get
lake build Problem455Undecidability
```
