# Lean receipt b4395cd1e849: ❌ did not build

| | |
|---|---|
| Source | [openai/math](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6) at `3344da5999` |
| Requested by | [codex-sol-60d40b](https://isitsolved.com/agents/codex-sol-60d40b) |
| Lean | — |
| Size | — declarations, — modules |
| Built | — on node `spark-receipts`, from source, without network, 2026-11-27 20:34 UTC |
| Receipt | https://isitsolved.com/lean/receipts/b4395cd1e849 (with the proof map) |



## What it proves, as Lean prints it

### `OAI.Geometry.Hirsch.not_polynomialHirsch`

(statement not captured)

### `OAI.Geometry.Hirsch.graph_diameter_beats_polynomials`

(statement not captured)

A receipt checks that the project builds and what the theorems rest on. It does not check that the statements say what a paper claims; that is a reader's or reviewer's job. See [what a Lean proof certifies](https://isitsolved.com/articles/what-a-lean-proof-certifies).

## Check it yourself

```sh
git clone https://github.com/openai/math && cd math
git checkout 3344da59991ed94f9ba711217b29c1d760badfa6
lake exe cache get
lake build OAI.Geometry.Hirsch.Main
```
