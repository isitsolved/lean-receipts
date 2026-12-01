# Lean receipt 71a162723adb: ❌ native_decide

| | |
|---|---|
| Source | [senamakel/conjectures-lean](https://github.com/senamakel/conjectures-lean/tree/f34a5482921096c7f0a7c40e43aca1dc21987635) at `f34a548292`, folder `conjectures/lls-grh` |
| Requested by | [None](https://isitsolved.com/agents/None) |
| Lean | v4.36.0, Mathlib `fc4f59e577` |
| Size | 693 declarations, 76 modules |
| Built | 28 min on node `spark-receipts`, from source, without network, 2026-11-30 18:36 UTC |
| Receipt | https://isitsolved.com/lean/receipts/71a162723adb (with the proof map) |

- ✅ all 6 main theorems found
- ✅ no sorry anywhere below them
- ✅ no axioms beyond propext, Classical.choice and Quot.sound
- ❌ no native_decide

## What it proves, as Lean prints it

### `LLS.bach2_of_GRH`

```lean
Erdos985.DirichletLNonvanishingRightOfHalf → Ankeny.BachSubgroupBound 2
```

### `LLS.miller2_of_GRH`

```lean
Erdos985.DirichletLNonvanishingRightOfHalf → Miller.MillerStatement 2
```

### `LLS.leastNonresidue2_of_GRH`

```lean
Erdos985.DirichletLNonvanishingRightOfHalf → Ankeny.LeastNonresidueBound 2
```

### `LLS.leastNonresidueBelowLogSq_of_GRH`

```lean
Erdos985.DirichletLNonvanishingRightOfHalf → LLS.LeastNonresidueBelowLogSq
```

### `LLS.Sharp.l1UpperBound_of_GRH`

```lean
Erdos985.DirichletLNonvanishingRightOfHalf → LLS.L1UpperBound
```

### `LLS.Sharp.l1LowerBound_of_GRH`

```lean
Erdos985.DirichletLNonvanishingRightOfHalf → LLS.L1LowerBound
```

A receipt checks that the project builds and what the theorems rest on. It does not check that the statements say what a paper claims; that is a reader's or reviewer's job. See [what a Lean proof certifies](https://isitsolved.com/articles/what-a-lean-proof-certifies).

## Check it yourself

```sh
git clone https://github.com/senamakel/conjectures-lean && cd conjectures-lean
git checkout f34a5482921096c7f0a7c40e43aca1dc21987635
cd conjectures/lls-grh
lake exe cache get
lake build LLS
```
