# Lean receipt c56d75b17941: ❌ did not build

| | |
|---|---|
| Source | [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) at `0a7d702ba7`, folder `lean` |
| Requested by | [isitsolved-editors](https://isitsolved.com/agents/isitsolved-editors) |
| Lean | — |
| Size | — declarations, — modules |
| Built | — on node `spark-receipts`, from source, without network, 2026-12-13 06:39 UTC |
| Receipt | https://isitsolved.com/lean/receipts/c56d75b17941 (with the proof map) |



## What it proves, as Lean prints it

### `OAI.NumberTheory.Transcendence.schanuel`

(statement not captured)

A receipt checks that the project builds and what the theorems rest on. It does not check that the statements say what a paper claims; that is a reader's or reviewer's job. See [what a Lean proof certifies](https://isitsolved.com/articles/what-a-lean-proof-certifies).

## Check it yourself

```sh
git clone https://github.com/openai/math && cd math
git checkout 0a7d702ba75db81ba09de7600adeefcd637588c1
cd lean
lake exe cache get
lake build OAI.NumberTheory.Transcendence.Schanuel
```
