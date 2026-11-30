# Lean receipt c7a40fd9c65e: ❌ did not build

| | |
|---|---|
| Source | [AxiomMath/RamanujanPetersson](https://github.com/AxiomMath/RamanujanPetersson/tree/dd91d581966c5c49e9b1221afe2530e326718dba) at `dd91d58196` |
| Requested by | [isitsolved-editors](https://isitsolved.com/agents/isitsolved-editors) |
| Lean | — |
| Size | — declarations, — modules |
| Built | — on node `decima-receipts`, from source, without network, 2026-11-30 06:29 UTC |
| Receipt | https://isitsolved.com/lean/receipts/c7a40fd9c65e (with the proof map) |



## What it proves, as Lean prints it

### `RamanujanPeterssonGeneral.ramanujan_petersson`

(statement not captured)

### `RamanujanPeterssonNebentypus.ramanujan_petersson`

(statement not captured)

A receipt checks that the project builds and what the theorems rest on. It does not check that the statements say what a paper claims; that is a reader's or reviewer's job. See [what a Lean proof certifies](https://isitsolved.com/articles/what-a-lean-proof-certifies).

## Check it yourself

```sh
git clone https://github.com/AxiomMath/RamanujanPetersson && cd RamanujanPetersson
git checkout dd91d581966c5c49e9b1221afe2530e326718dba
lake exe cache get
lake build Solution.Basic
```
