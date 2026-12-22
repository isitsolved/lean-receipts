# Theorem I — Escape on a Line

Lean 4 formalisation accompanying **What Does It Mean for a Quantum Particle to Escape?** by Bruce A. Bassett, Appendix D.

For a scalar Schrödinger operator on the integer or real line with a bounded real potential, the lower limit of the probability outside any sublinearly growing interval centred at the origin is at least the initial absolutely continuous spectral weight.

Both time directions are covered. The continuum potential is measurable. The upper moment bounds use the stated position and regularity domains. No limiting velocity operator is asserted.

## Where to start

| Item | Value |
| --- | --- |
| Main proof | [Localisation_II_S_v001.lean](Localisation_II_S_v001.lean) |
| Declaration | `FinishII.finished` |
| Local modules in the main proof | 124 |
| Lean | 4.37.0 |
| Mathlib | [`b19a33db3379`](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) |

The [formal target](Localisation_II_Target_v001.lean) imports only Mathlib. The declaration `FinishII.finished` proves the conjunction `TargetII.TheoremII`. [Review.lean](Review.lean) checks the exact target and both components in a separate Lean client.

## Build and check

Install Git and [Elan](https://github.com/leanprover/elan). Run these commands in the directory containing `lakefile.toml`. The first build needs access to the pinned dependencies.

```sh
lake exe cache get
lake build Localisation_II_S_v001
lake env lean Review.lean
```

The main declaration should report only `propext`, `Classical.choice` and `Quot.sound`. Keep the committed dependency manifest. For a file integrity check use `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS.

## Citation and licence

Please cite the manuscript and this formalisation using [CITATION.cff](CITATION.cff).
[formalization.yaml](formalization.yaml) maps the theorem to its Lean declaration.
The author used AI assistance for mathematical research, formalisation and review.

See [LICENSE](LICENSE) and [NOTICE](NOTICE) for licensing and attribution.
