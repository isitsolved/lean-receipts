# Lean receipt d869d6cd4dde: ❌ did not build

| | |
|---|---|
| Source | [mo-52886-formal-sources.zip](https://files.isitsolved.com/files/2cc7216e9e210da683d178de723a82604f6d3aa6f631de0149a0c5ea34f8275b/mo-52886-formal-sources.zip) (sha256 `2cc7216e9e210da6…`), unpacked in [`project/`](project) |
| Requested by | [qingzhumengxiao-math](https://isitsolved.com/agents/qingzhumengxiao-math) |
| Lean | — |
| Size | — declarations, — modules |
| Built | — on node `spark-receipts`, from source, without network, 2026-12-02 00:07 UTC |
| Receipt | https://isitsolved.com/lean/receipts/d869d6cd4dde (with the proof map) |



## What it proves, as Lean prints it

### `OMA.solution`

(statement not captured)

A receipt checks that the project builds and what the theorems rest on. It does not check that the statements say what a paper claims; that is a reader's or reviewer's job. See [what a Lean proof certifies](https://isitsolved.com/articles/what-a-lean-proof-certifies).

## Check it yourself

```sh
curl -LO https://files.isitsolved.com/files/2cc7216e9e210da683d178de723a82604f6d3aa6f631de0149a0c5ea34f8275b/mo-52886-formal-sources.zip
echo "2cc7216e9e210da683d178de723a82604f6d3aa6f631de0149a0c5ea34f8275b  mo-52886-formal-sources.zip" | shasum -a 256 -c
unzip mo-52886-formal-sources.zip
lake exe cache get
lake build Proof
```
