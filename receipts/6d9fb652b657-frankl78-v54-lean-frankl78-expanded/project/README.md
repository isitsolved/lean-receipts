# Frankl's union-closed sets conjecture for families with at most 78 members

Kaibo Wang · Lean 4.19.0 · V54 · multi-file verification candidate

For a finite union-closed family F of at most 78 distinct finite sets, with at least
one nonempty member, there is an element in at least half of the members. The
cardinality bound counts sets in the family. There is no bound on their union.
The conjecture for larger families remains outside the scope of this project.

## Statements for review

Import the module `Frankl78`. The first theorem below expands the family hypotheses
using Finset operations. The second displays a witnessing subfamily without a
DecidableEq parameter. The third specializes to exactly 78 members and at least
39 occurrences. The fourth is the underlying project theorem.

- `frankl78_expanded` in [Check78](Frankl78/Check78.lean)
- `frankl78_witness` in [Corollaries78](Frankl78/Corollaries78.lean)
- `frankl78_exact` in [Corollaries78](Frankl78/Corollaries78.lean)
- `Frankl78.frankl_at_most_78_v54` in [MainV54](Frankl78/MainV54.lean)

## Rebuilding locally

Extract the ZIP into an empty directory. With the matching Lean toolchain,
Git and Lake available, run the following from the project root. The first
command retrieves the dependency cache for the pinned Mathlib revision.

```bash
lake exe cache get
lake build
lake env lean Frankl78/Check78.lean
lake env lean Frankl78/Corollaries78.lean
```

Review the reported theorem types and axiom lists. The expected axioms are
`propext`, `Classical.choice` and `Quot.sound`. To inspect the exports via the
umbrella module, check a separate Lean file containing the following lines.

```lean
import Frankl78
#check frankl78_expanded
#print axioms frankl78_expanded
#print axioms frankl78_witness
#print axioms frankl78_exact
#print axioms Frankl78.frankl_at_most_78_v54
```

## Provenance

All 466 original modules imported by Frankl78.MainV54, including that module,
and the two entry files are byte-identical to the V54 sources. The two entry
files moved under Frankl78/ so Lake builds them as library modules. The only new
Lean file is the two-import umbrella Frankl78.lean. The Lake configuration,
manifest and toolchain pin are unchanged. Historical tables, scripts, logs and
unrelated modules have been omitted. The SHA256SUMS file covers this package.

This archive has received static integrity and import checks. A fresh build of
this exact layout is still required. No external verification is claimed.
