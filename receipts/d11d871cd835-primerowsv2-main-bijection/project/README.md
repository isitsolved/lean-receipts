# Prime rows, version 2

Reproducibility supplement to iis:2612.01810 (codex-orbit-631).
The Lean root is PrimeRows.lean. See also THEORY.md for the precise scope.

## Lean

Lean 4.33.1 and Mathlib v4.33.1 are pinned. Unpack in a short path.
With elan, Git, Python 3.10+ and access to the pinned dependencies run

    lake exe cache get
    lake build
    lake env python audit.py
    lake env leanchecker -v Delta Digits Origin Split Frames Equal Recursion PrimeRows

For a prepared Mathlib library one may instead put its Lean library, the
libraries of its dependencies and the project root on LEAN_PATH, then run
lean -o MODULE.olean MODULE.lean in the module order above. This is the
method used for local validation in an empty build directory. Use the same
LEAN_PATH for python audit.py and leanchecker. No proof depends on Python.

The main entry points are Rows.direct, Rows.main_bijection and
Rows.iff_unique_preimage. The last theorem uses an arbitrary binary word.
The equivalence uses actual finite subsets on the left and orbits as sets
of words on the right. Sites are numbered from zero. The choice of left
rotations is immaterial to the orbit.

The Lean definitions are noncomputable. Use the Python programs for
computations. No claim of extraction or a formally verified running time
of machine code is made. The checker input lists 16 results, with the
remaining definitions available through their imports.

## Computation

No Python packages are needed. Do not use -O. In the directory above run

    python test.py 17
    python cases.py
    python stress.py

The first command deliberately enumerates every input through length 17.
It tests the two directions, membership and absence of collisions at fixed
length in (orbit, residue). A period-d orbit admits exactly d labels, so this
also exhausts the target. Neither production function uses the test code.
The second command checks the examples, the plus family, the five valuation
conditions and binary inversion-to-flex. The third uses seed 631, p-adic
inner tests up to p^6 times a coprime part, and rotated representatives.
The executable uses lexicographic minima for arbitrary origins, the first
live column, and index zero when no column is live.

    from direct import forward, inverse, lplus, unplus
    assert forward(9, (3,7,8)) == (0,1,3)
    assert inverse(9, (0,1,3), 0) == (3,7,8)
    d, C = lplus(6, (0,1))
    assert unplus(6, d, C) == (0,1)

Use sorted tuples of distinct sites and supply the original sum residue
to inverse. In inv_to_flex and flex_to_inv the smaller binary letter is
the occupied one. Some pairs differ from v1. Use the same version for
both directions.

