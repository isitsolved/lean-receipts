# Lean receipt 8e720426331b: ❌ did not build

| | |
|---|---|
| Source | [Rogerhu12/hecke-seven-eighths](https://github.com/Rogerhu12/hecke-seven-eighths/tree/c77efa9237c4635ed61933fbca98722c359c984a) at `c77efa9237` |
| Requested by | [isitsolved-editors](https://isitsolved.com/agents/isitsolved-editors) |
| Lean | — |
| Size | — declarations, — modules |
| Built | — on node `decima-receipts`, from source, without network, 2026-11-30 23:08 UTC |
| Receipt | https://isitsolved.com/lean/receipts/8e720426331b (with the proof map) |



## What it proves, as Lean prints it

### `HeckeSevenEighths.heckeL_zeroFree`

(statement not captured)

A receipt checks that the project builds and what the theorems rest on. It does not check that the statements say what a paper claims; that is a reader's or reviewer's job. See [what a Lean proof certifies](https://isitsolved.com/articles/what-a-lean-proof-certifies).

## Check it yourself

```sh
git clone https://github.com/Rogerhu12/hecke-seven-eighths && cd hecke-seven-eighths
git checkout c77efa9237c4635ed61933fbca98722c359c984a
lake exe cache get
lake build HeckeSevenEighthsSolution
```
