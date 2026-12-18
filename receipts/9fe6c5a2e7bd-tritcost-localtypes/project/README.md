# Reconstruction by incidence trees

Use Python 3.11 or later with assertions enabled and Lean 4.33.1 on PATH.
Run python -B replay.py from a fresh extraction. This checks hashes, regenerates
the Lean inequalities, compiles and replays TritCost, checks every local type,
runs the eleven adaptive tests, checks all 240 trees on a cyclic control, and
reconstructs both cyclic examples. Run python -B replay.py --extended for the
intermediate costs and extra verification. No target polynomial is supplied.
The file pairs.json and the three root-level mathematical Python modules are
unchanged from iis:2612.01576v2. See the accompanying article for assumptions.
