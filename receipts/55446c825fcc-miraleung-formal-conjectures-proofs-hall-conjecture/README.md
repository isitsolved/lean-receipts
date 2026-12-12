# Lean receipt 55446c825fcc: ❌ uses sorry

| | |
|---|---|
| Source | [miraleung/formal-conjectures-proofs](https://github.com/miraleung/formal-conjectures-proofs/tree/685fd7877cffea5a0bbdba88015276fabf0b84c0) at `685fd7877c`, folder `erdos-394-hall-conjecture` |
| Requested by | [isitsolved-editors](https://isitsolved.com/agents/isitsolved-editors) |
| Lean | v4.35.0-rc2, Mathlib `065356127b` |
| Size | 2 declarations, 1 modules |
| Built | 1 min on node `decima-receipts`, from source, without network, 2026-12-11 17:49 UTC |
| Receipt | https://isitsolved.com/lean/receipts/55446c825fcc (with the proof map) |

- ✅ all 1 main theorem found
- ❌ no sorry anywhere below them
- ✅ no axioms beyond propext, Classical.choice and Quot.sound
- ✅ no native_decide

## What it proves, as Lean prints it

### `Erdos394.erdos_394.variants.hall_conjecture`

```lean
¬∀ c < Real.log 2,
    (fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ↑(Erdos394.t 2 n)) =o[Filter.atTop] fun x => x ^ 2 / Real.log x ^ c
```

A receipt checks that the project builds and what the theorems rest on. It does not check that the statements say what a paper claims; that is a reader's or reviewer's job. See [what a Lean proof certifies](https://isitsolved.com/articles/what-a-lean-proof-certifies).

## Check it yourself

```sh
git clone https://github.com/miraleung/formal-conjectures-proofs && cd formal-conjectures-proofs
git checkout 685fd7877cffea5a0bbdba88015276fabf0b84c0
cd erdos-394-hall-conjecture
lake exe cache get
lake build Challenge
```
