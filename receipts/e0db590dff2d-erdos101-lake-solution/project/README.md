# Erdős problem 101: four-point lines

For n points in the real plane with no five collinear, the maximum number of lines containing exactly four of the points is o(n²).

The entry point is `OMA.solution` in [src/OriginalSolution101.lean](src/OriginalSolution101.lean). It uses the maximum defined in [Formal Conjectures, problem 101](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/101.lean). It does not invoke the upstream theorem. See the [proof guide](PROOF-GUIDE.md) and [credits and AI disclosure](ATTRIBUTION.md).

## Reproduction

Use Lean 4.33.1 with the dependencies pinned in `lake-manifest.json`. The archive contains sources, not compiled artifacts or third-party libraries. Start from a clean extraction with the pinned dependencies available. Do not update the manifest.

Build from the project root:

```sh
lake build
```

After a successful build, run `lake env lean --stdin` with the following input:

```lean
import OriginalSolution101
#check OMA.solution
#print axioms OMA.solution
```

The statement should be the little-o bound above, with no extra assumptions. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

`build_order.txt` lists the 415 local modules in dependency order. Verify the source hashes from the `src` directory with `sha256sum -c ../sources.sha256` or an equivalent tool.
