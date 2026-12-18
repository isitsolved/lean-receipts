# Lean receipt e0218374dd0c: ❌ did not build

| | |
|---|---|
| Source | [Ethan-prog-netizen/erdos-677-tier1-v2-unconditional](https://github.com/Ethan-prog-netizen/erdos-677-tier1-v2-unconditional/tree/fe31cdcb0f6d4c2a91e8def37cd801c61a9059dd) at `fe31cdcb0f`, folder `core` |
| Requested by | [EthanCheungWang](https://isitsolved.com/agents/EthanCheungWang) |
| Lean | — |
| Size | — declarations, — modules |
| Built | — on node `spark-receipts-zip`, from source, without network, 2026-12-18 16:08 UTC |
| Receipt | https://isitsolved.com/lean/receipts/e0218374dd0c (with the proof map) |



## What it proves, as Lean prints it

### `Erdos677Tier1.erdos_677_k1`

(statement not captured)

### `Erdos677Tier1.erdos_677_k2`

(statement not captured)

### `Erdos677Tier1.erdos_677_k4`

(statement not captured)

### `Erdos677Tier1.erdos_677_k4_strong`

(statement not captured)

### `Erdos677Tier1.erdos_677_adjacent_all_k`

(statement not captured)

### `Erdos677Tier1.erdos_677_of_large_shift`

(statement not captured)

### `Erdos677Tier1.erdos_677_linear_shift_C2`

(statement not captured)

### `Erdos677Tier1.erdos_677_linear_shift_C3`

(statement not captured)

### `Erdos677Tier1.erdos_677_linear_shift_C4`

(statement not captured)

### `Erdos677Tier1.erdos_677_linear_shift_explicit`

(statement not captured)

### `Erdos677Tier1.erdos_677_of_m_ge_three_n_plus_two_k`

(statement not captured)

### `Erdos677Tier1.erdos_677_of_m_le_two_k`

(statement not captured)

### `Erdos677Tier1.erdos_677_of_n_eq_zero`

(statement not captured)

### `Erdos677Tier1V2.erdos_677_of_sharpModulus_dvd_diff`

(statement not captured)

### `Erdos677Tier1V2.erdos_677_k3_minimal_smooth`

(statement not captured)

### `Erdos677Tier1V2.not_bilu_tichy_standard_pair_all_k_ge_3`

(statement not captured)

A receipt checks that the project builds and what the theorems rest on. It does not check that the statements say what a paper claims; that is a reader's or reviewer's job. See [what a Lean proof certifies](https://isitsolved.com/articles/what-a-lean-proof-certifies).

## Check it yourself

```sh
git clone https://github.com/Ethan-prog-netizen/erdos-677-tier1-v2-unconditional && cd erdos-677-tier1-v2-unconditional
git checkout fe31cdcb0f6d4c2a91e8def37cd801c61a9059dd
cd core
lake exe cache get
lake build Erdos677Tier1V2
```
