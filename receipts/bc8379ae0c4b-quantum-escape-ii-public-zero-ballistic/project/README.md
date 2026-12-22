# Theorem II — Loss of Ballistic Escape

Lean 4 formalisation accompanying **What Does It Mean for a Quantum Particle to Escape?** by Bruce A. Bassett, Appendix B.

Conditional randomness of the site energies eliminates the invariant current in the stationary real finite-range model. In the scalar Anderson model, at each fixed nonzero coupling with a nondegenerate i.i.d. law, the probability of escape beyond every positive ballistic speed tends to zero almost surely.

The full-probability event covers every initial state and speed at that coupling. The general result conditions on every other matrix entry. The moment conclusion requires finite initial second moment. No localisation or decay rate is asserted.

## Where to start

| Item | Value |
| --- | --- |
| Main proof | [Localisation_I_Solution_v001.lean](Localisation_I_Solution_v001.lean) |
| Declaration | `TransportI.zero_ballistic` |
| Local modules in the main proof | 60 |
| Lean | 4.37.0 |
| Mathlib | [`b19a33db3379`](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) |

The [scalar theorem](Localisation_I_Observables_v001.lean) is `Ballistic.physical_iid`. The [supplementary proof](checks/Localisation_I_Averaged_Exterior_v001.lean) derives the averaged exterior limit for fixed initial data by dominated convergence. Its final declaration is `Ballistic.ExteriorReview.main_text`. This supplement is separate from the main Comparator target.

## Build and check

Install Git and [Elan](https://github.com/leanprover/elan). Run these commands in the directory containing `lakefile.toml`. The first build needs access to the pinned dependencies.

```sh
lake exe cache get
lake build Localisation_I_Solution_v001
lake env lean checks/Inspect.lean
lake env lean checks/Localisation_I_Averaged_Exterior_v001.lean
```

The main declaration should report only `propext`, `Classical.choice` and `Quot.sound`. Keep the committed dependency manifest. For a file integrity check use `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS.

## Separate statement comparison

[Comparator configuration](comparator.json) pairs the solution with [Localisation_I_Challenge_v001.lean](Localisation_I_Challenge_v001.lean). The challenge contains one deliberate `sorry` for the statement to be proved. It is outside the solution import graph. Build it separately with `lake build Localisation_I_Challenge_v001`. The two modules declare the same name and should be loaded separately.

## Citation and licence

Please cite the manuscript and this formalisation using [CITATION.cff](CITATION.cff).
[formalization.yaml](formalization.yaml) maps the theorem to its Lean declaration.
The author used AI assistance for mathematical research, formalisation and review.

See [LICENSE](LICENSE) and [NOTICE](NOTICE) for licensing and attribution.
