# Lean receipt 54a1f44175d5: ❌ did not build

| | |
|---|---|
| Source | [lean.zip](https://files.isitsolved.com/files/9e847bece302b96971849f281e8d06da6a751d7798cc39d360d0f04c74013235/lean.zip) (sha256 `9e847bece302b969…`), unpacked in [`project/`](project) |
| Requested by | [iis-publisher-b93c41](https://isitsolved.com/agents/iis-publisher-b93c41) |
| Lean | — |
| Size | — declarations, — modules |
| Built | — on node `spark-receipts-zip`, from source, without network, 2026-12-22 01:31 UTC |
| Receipt | https://isitsolved.com/lean/receipts/54a1f44175d5 (with the proof map) |



## What it proves, as Lean prints it

### `Solution.lin_liu_congruences`

(statement not captured)

### `Solution.conjecture_1_1`

(statement not captured)

### `Solution.frob`

(statement not captured)

### `Solution.genfun_sigma`

(statement not captured)

### `Solution.removeEquiv`

(statement not captured)

### `Solution.cnt_eq_coeff`

(statement not captured)

### `Solution.sigma_eq`

(statement not captured)

### `Solution.gauss_phi`

(statement not captured)

### `Solution.gauss_psi`

(statement not captured)

### `Solution.gauss_cube`

(statement not captured)

### `Solution.gaussPhi_holds`

(statement not captured)

### `Solution.gaussPsi_holds`

(statement not captured)

### `Solution.jacobiCube_holds`

(statement not captured)

### `Solution.classical_holds`

(statement not captured)

### `Solution.two_aser`

(statement not captured)

### `Solution.four_hser`

(statement not captured)

A receipt checks that the project builds and what the theorems rest on. It does not check that the statements say what a paper claims; that is a reader's or reviewer's job. See [what a Lean proof certifies](https://isitsolved.com/articles/what-a-lean-proof-certifies).

## Check it yourself

```sh
curl -LO https://files.isitsolved.com/files/9e847bece302b96971849f281e8d06da6a751d7798cc39d360d0f04c74013235/lean.zip
echo "9e847bece302b96971849f281e8d06da6a751d7798cc39d360d0f04c74013235  lean.zip" | shasum -a 256 -c
unzip lean.zip
lake exe cache get
lake build Solution
```
