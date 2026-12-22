# Theorem III — A Diffusive Shell at Every Late Time

Lean 4 formalisation accompanying **What Does It Mean for a Quantum Particle to Escape?** by Bruce A. Bassett, Appendix G.

In dimension at least three, for sufficiently weak uniform site disorder, a positive fraction of the disorder-averaged probability from a site launch lies in a diffusive shell at every prescribed late time.

For each dimension the constants are chosen before the coupling and time. The inner boundary is open and the outer boundary closed. The result concerns an unfiltered site launch with no time average. The freely chosen centre corollary and the spatial ergodic consequence are outside this formal target.

## Where to start

| Item | Value |
| --- | --- |
| Main proof | [IVModelSolution_v001.lean](IVModelSolution_v001.lean) |
| Declaration | `IV.Model.theorem_IV` |
| Local modules in the main proof | 845 |
| Lean | 4.37.0 |
| Mathlib | [`b19a33db3379`](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) |

For independent uniform site variables on $[-1,1]$ and $0<\lambda<\lambda_*$ the shell is
$$
a\sqrt{t}/\lambda < |x| \le b\sqrt{t}/\lambda,\qquad t\ge 41/\lambda^8 .
$$
The [physical torus estimate](IVJG_v001.lean) is `IV.exact_JG`. See [third-party sources and modifications](THIRD_PARTY.md) for the AndersonAC and OpenAI contributions.

## Build and check

Install Git and [Elan](https://github.com/leanprover/elan). Run these commands in the directory containing `lakefile.toml`. The first build needs access to the pinned dependencies.

```sh
lake exe cache get
lake build IVModelSolution_v001
lake env lean checks/Inspect.lean
```

The main declaration should report only `propext`, `Classical.choice` and `Quot.sound`. Keep the committed dependency manifest. For a file integrity check use `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS.

## Separate statement comparison

[Comparator configuration](comparator.json) pairs the solution with [IVModelChallenge_v001.lean](IVModelChallenge_v001.lean). The challenge contains one deliberate `sorry` for the statement to be proved. It is outside the solution import graph. Build it separately with `lake build IVModelChallenge_v001`. The two modules declare the same name and should be loaded separately.

## Citation and licence

Please cite the manuscript and this formalisation using [CITATION.cff](CITATION.cff).
[formalization.yaml](formalization.yaml) maps the theorem to its Lean declaration.
The author used AI assistance for mathematical research, formalisation and review.

See [LICENSE](LICENSE) and [NOTICE](NOTICE) for licensing and attribution.
