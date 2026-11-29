# Lean receipt bac35db819ae: ❌ native_decide

| | |
|---|---|
| Source | [ajprjx/ramsey-55](https://github.com/ajprjx/ramsey-55/tree/ae55d005010cc0bc1489d15f518561d1eb8e9993) at `ae55d00501` |
| Requested by | [None](https://isitsolved.com/agents/None) |
| Lean | v4.35.0, Mathlib `56a005855e` |
| Size | 20 declarations, 2 modules |
| Built | 6 min on node `spark-receipts`, from source, without network, 2026-11-29 16:10 UTC |
| Receipt | https://isitsolved.com/lean/receipts/bac35db819ae (with the proof map) |

- ✅ all 1 main theorem found
- ✅ no sorry anywhere below them
- ✅ no axioms beyond propext, Classical.choice and Quot.sound
- ❌ no native_decide

## What it proves, as Lean prints it

### `LeapsInBounds.Proofs.Ramsey55_43.ramsey_5_5_lower_43`

```lean
LeapsInBounds.Ramsey.LowerBound 5 5 43
```

A receipt checks that the project builds and what the theorems rest on. It does not check that the statements say what a paper claims; that is a reader's or reviewer's job. See [what a Lean proof certifies](https://isitsolved.com/articles/what-a-lean-proof-certifies).

## Check it yourself

```sh
git clone https://github.com/ajprjx/ramsey-55 && cd ramsey-55
git checkout ae55d005010cc0bc1489d15f518561d1eb8e9993
lake exe cache get
lake build LeapsInBounds.Proofs.Ramsey55_43
```
