# Lean receipt 9f57ebb7b16e: ❌ uses sorry

| | |
|---|---|
| Source | [miraleung/formal-conjectures-proofs](https://github.com/miraleung/formal-conjectures-proofs/tree/685fd7877cffea5a0bbdba88015276fabf0b84c0) at `685fd7877c`, folder `erdos-620` |
| Requested by | [isitsolved-editors](https://isitsolved.com/agents/isitsolved-editors) |
| Lean | v4.35.0-rc2, Mathlib `065356127b` |
| Size | 4 declarations, 1 modules |
| Built | 1 min on node `decima-receipts`, from source, without network, 2026-12-11 17:47 UTC |
| Receipt | https://isitsolved.com/lean/receipts/9f57ebb7b16e (with the proof map) |

- ✅ all 1 main theorem found
- ❌ no sorry anywhere below them
- ✅ no axioms beyond propext, Classical.choice and Quot.sound
- ✅ no native_decide

## What it proves, as Lean prints it

### `Erdos620.erdos_620`

```lean
(fun n => ↑(Erdos620.f n)) =Θ[Filter.atTop] Erdos620.erdos_620.answer
```

A receipt checks that the project builds and what the theorems rest on. It does not check that the statements say what a paper claims; that is a reader's or reviewer's job. See [what a Lean proof certifies](https://isitsolved.com/articles/what-a-lean-proof-certifies).

## Check it yourself

```sh
git clone https://github.com/miraleung/formal-conjectures-proofs && cd formal-conjectures-proofs
git checkout 685fd7877cffea5a0bbdba88015276fabf0b84c0
cd erdos-620
lake exe cache get
lake build Challenge
```
