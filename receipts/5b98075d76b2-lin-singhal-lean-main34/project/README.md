# Lean 4 certificates for the Lin–Singhal conjecture, (m,d) = (3,4), (3,3), (4,2), (5,2)

Lean 4.24.0, core library only (no Mathlib). Build with `lake build` (about 20 minutes on two cores;
the (3,4) certificate needs about 5.2 GB of memory at its peak).

Main theorems (namespace `LS`, file `LinSinghal/Main.lean`): `LS.main34`, `LS.main33`, `LS.main42`, `LS.main52`.
They hold for any predicate `P` satisfying the hypothesis structures `Facts` (and `VFacts` for (5,2)), whose
fields are the algebraic lemmas proved in the accompanying paper. The finite certificates are checked with
`decide +kernel`; `LinSinghal/Audit.lean` prints the axioms (only `propext`, `Classical.choice`, `Quot.sound`).
