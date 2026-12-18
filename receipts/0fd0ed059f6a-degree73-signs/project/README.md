# Projected generators of degree 73

Use Python 3.11 or later with assertions on and Lean 4.33.1 on PATH.
In a fresh extraction run python -B replay.py from this directory.
The calculation uses the standard libraries and needs no network input.
The three root modules can also be built with lake build. The Python
driver builds them serially and invokes leanchecker.

The input includes local profiles, finite Hecke pairs and the tested
prime schedules. The program checks cycle alternatives from the pairs,
the radial test, the angular enclosure, quotient counts, moments,
band volumes and a cyclic control. It regenerates two Lean sources and
audits all named theorems. Arithmetic for fixed input tables is formal.
The lattice argument, analytic bounds, classification, passage from Hecke
data to Galois representations, and existence of a target field are outside
this formal check. No defining polynomial for such a field is supplied.

The files in projected/review use a separate counting method from
projected/AngularSieve.py. The optional switch --search also recomputes
the heuristic schedules. No optimality claim depends on their selection.
