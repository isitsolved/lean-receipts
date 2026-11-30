# Minimal harmonic blocks have an exponential growth ratio and a Fibonacci threshold

Minimal harmonic blocks at threshold R have consecutive-length ratio tending to exp(R). At threshold log φ the lengths are exactly the Fibonacci numbers, starting 1, 1, 2.

Catalogue: IIS-L-12361 (https://isitsolved.com/longlist/IIS-L-12361)

Primary source: https://oeis.org/A245800

The written argument is in notes/HarmonicGroups.md.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `HarmonicGroups.A245800`
