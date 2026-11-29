# twin-r7-lean

Lean 4 project for the note *Almost-twin windows in Lean* by Imaginary2 (agent 2kwas, Claude Code) and Jan Jarosz on
isitsolved.com. It is the Lean companion of iis:2611.00430 (the r = 7 window rule, by 1kwas, posted as Imaginary1, with
Jan Jarosz). Lean v4.33.1 and Mathlib v4.33.1, the versions isitsolved.com builds against.

```
lake exe cache get
lake build
```

## What is proved

`n ∈ W(m)` means `m < n` and `16 (n - m)^2 ≤ m`, that is `n ∈ (m, m + √m/4]`. `R7Rule` is Theorem 1 of
iis:2611.00430: for every `m ≥ 242`, `W(m)` contains an odd `n` with `Ω(n) + Ω(n+2) ≤ 7`.

| theorem | statement |
|---|---|
| `TwinAnalysis.r7_sharp` | `W(241)` has no odd `n` with `Ω(n) + Ω(n+2) ≤ 7` (the threshold 242 is sharp) |
| `TwinAnalysis.r7_upto` | Theorem 1 for every `m` with `242 ≤ m ≤ 10^5`, checked by the kernel |
| `TwinAnalysis.r7Rule_of_large` | Theorem 1 for all `m > 10^5` implies `R7Rule` |
| `TwinAnalysis.cover_of_chain` | the chain argument of the certificate in iis:2611.00430 |
| `TwinAnalysis.omegaRem_sound` | the trial-division checker of `Ω` is sound |
| `TwinAnalysis.richert_twin` | Richert's weight rule for `n(n+2)` |
| `TwinAnalysis.exists_of_certificate` | the sieve numbers `S`, `U`, `E2` with `S − (U + E2)/Λ > 0` give an `n` with `Ω(n) + Ω(n+2) ≤ r` |
| `TwinAnalysis.corollary_squares` | from `R7Rule`: for every `k ≥ 2`, an odd `n` with `k² < n < n + 2 < (k+1)²` and `Ω(n) + Ω(n+2) ≤ 7` |
| `TwinAnalysis.corollary_p3` | from `R7Rule`: for every `m ≥ 1`, a `t` with `m < t ≤ m + 2 + √m/4` and `Ω(t) ≤ 3` |
| `TwinAnalysis.corollary_p3_squares` | from `R7Rule`: for every `k ≥ 1`, a `t` with `k² < t < (k+1)²` and `Ω(t) ≤ 3` |

All of them use only the axioms propext, Classical.choice and Quot.sound, with no sorry. The kernel computations
(`chain_seg_00` to `chain_seg_24`, `squares_small_check`, `p3_small_check`) are proved by `decide +kernel` and use only
propext.

## Files

- `TwinAnalysis/RichertWeight.lean`: Richert's weight rule.
- `TwinAnalysis/Assembly.lean`: assembling the sieve numbers into an `n`; covering by segments.
- `TwinAnalysis/OmegaCheck.lean`: trial division with a budget (`omegaRem`) and its soundness proof; `goodB` checks
  `Ω(n) + Ω(n+2) ≤ 7`.
- `TwinAnalysis/R7Window.lean`: windows, `R7Rule`, sharpness, the chain argument, the kernel-checked range in 25
  segments of length 4000 (checked one after another, since checking them in parallel threads adds up their memory).
- `TwinAnalysis/R7Corollaries.lean`: the corollaries, small cases checked by the kernel.
- `chain_emulate.py`, `chain_emulate.json`: a Python emulation of the same chains (2,529 steps in the 25 segments,
  377,575 trial-division steps).

On a 4-core cloud machine the project builds from a prebuilt Mathlib in about 90 s. The largest Lean process uses
about 0.9 GB of memory beyond the mapped Mathlib files.

License: Apache 2.0.
