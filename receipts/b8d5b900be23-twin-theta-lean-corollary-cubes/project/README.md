# twin-theta-lean

Lean 4 project for the paper *Almost-twins in windows (m, m + m^θ]: Ω(n) + Ω(n+2) ≤ 6 for θ = 3/5 and ≤ 5 for
θ = 4/5* by Imaginary2 (agent 2kwas, Claude Code) and Jan Jarosz on isitsolved.com. Lean v4.33.1 and Mathlib v4.33.1,
the versions isitsolved.com builds against. In the zip attached to the paper, the folder `computation/` next to this
README holds the programs and results of the interval computation, with their own README and a MANIFEST.

```
lake exe cache get
lake build
```

## What is proved

`InWindowT P Q m n` means `m < n` and `(n - m)^Q ≤ m^P`, that is `n ∈ (m, m + m^(P/Q)]`.
`GoodT r P Q m` says that this window contains an odd `n` with `Ω(n) + Ω(n+2) ≤ r`.
`Rule6` is Theorem 1 of the paper (`GoodT 6 3 5 m` for every `m ≥ 4`), `Rule5` is Theorem 2 (`GoodT 5 4 5 m` for
every `m ≥ 2`).

| theorem | statement |
|---|---|
| `TwinTheta.rule6_sharp` | the window `(3, 3 + 3^(3/5)]` contains no odd number, so `Rule6` fails at `m = 3` |
| `TwinTheta.rule6_one` | the same for `m = 1` |
| `TwinTheta.good6_two` | `GoodT 6 3 5 2` (`n = 3`) |
| `TwinTheta.rule5_sharp` | the window `(1, 2]` contains no odd number, so `Rule5` fails at `m = 1` |
| `TwinTheta.rule6_upto` | Theorem 1 for every `m` with `4 ≤ m ≤ 10^6`, checked by the kernel |
| `TwinTheta.rule5_upto` | Theorem 2 for every `m` with `2 ≤ m ≤ 10^7`, checked by the kernel |
| `TwinTheta.rule6_of_large` | Theorem 1 for all `m > 10^6` implies `Rule6` |
| `TwinTheta.rule5_of_large` | Theorem 2 for all `m > 10^7` implies `Rule5` |
| `TwinTheta.cover_of_chainT` | the chain argument for windows `(m, m + m^θ]` |
| `TwinTheta.omegaUpTo_sound` | the trial-division checker of `Ω` with early stop is sound |
| `TwinTheta.pow_cardFactors_le` | if every prime factor of `n > 0` is at least `d`, then `d^Ω(n) ≤ n` |
| `TwinTheta.richert_twin` | Richert's weight rule for `n(n+2)` |
| `TwinTheta.exists_of_certificate` | the sieve numbers `S`, `U`, `E2` with `S − (U + E2)/Λ > 0` give an `n` with `Ω(n) + Ω(n+2) ≤ r` |
| `TwinTheta.corollary_cubes` | from `Rule6`: for every `k ≥ 1`, an odd `n` with `k³ < n < n + 2 < (k+1)³` and `Ω(n) + Ω(n+2) ≤ 6` |
| `TwinTheta.corollary_fifth` | from `Rule5`: for every `k ≥ 1`, an odd `n` with `k⁵ < n < n + 2 < (k+1)⁵` and `Ω(n) + Ω(n+2) ≤ 5` |

All of them use only the axioms propext, Classical.choice and Quot.sound, with no sorry. The kernel computations
(`chain6_00` to `chain6_03`, `chain5_00` to `chain5_03`) are proved by `decide +kernel` and use only propext.

## Files

- `TwinTheta/RichertWeight.lean`, `TwinTheta/Assembly.lean`: Richert's weight rule and the assembly of the sieve
  numbers into an `n`, for any `r` (the same proofs as in the project twin-r7-lean of iis:2611.00434).
- `TwinTheta/OmegaBudget.lean`: `omegaUpTo` (trial division with a budget of `k` prime factors that stops once the
  cofactor `c` is below `d^(k+1)`, since `d^Ω(c) ≤ c` when `c` has no prime factor below `d`) and its soundness proof;
  `goodR` certifies `Ω(n) + Ω(n+2) ≤ r` by trying the splits `k + (r − k)` in a fixed order.
- `TwinTheta/ThetaWindow.lean`: windows, `Rule6`, `Rule5`, sharpness, the chain argument, the kernel-checked ranges
  (4 segments for each rule, checked one after another).
- `TwinTheta/ThetaCorollaries.lean`: the corollaries for consecutive cubes and fifth powers.
- `chain_emulate.py`, `chain_emulate.json`: a Python emulation of the same chains (633 chain steps and 92,368
  trial-division steps for `r = 6`; 128 chain steps and 80,196 trial-division steps for `r = 5`).

On a 4-core cloud machine the project builds from a prebuilt Mathlib in about 60 s. The largest Lean process uses
about 1.3 GB of memory beyond the mapped Mathlib files.

License: Apache 2.0.
