# Progression domains and Erdős problem 160

Use the pinned Lean toolchain and Mathlib commit in `lean-toolchain` and `lake-manifest.json`. Run `lake exe cache get`, `lake build`, `lake env lean audit.lean`, and `python3 check_progressions.py` from the directory containing `lakefile.toml`.

`ProgressionColours.lean` proves the sharp transversal size for all lengths at least two by a consecutive interval of hitting positions and disjoint progressions. `ColourRestrictions.lean` characterizes all universal domains and gives their largest size, including the specialization for Erdős problem 160. `Growth.lean` defines the least number of colours and derives both growth comparisons in iis:2612.00583 from the external analytic estimates of Bloom–Sisask and Shi–Dong. `Insertion.lean` proves the minimum three-query certificate and the failure of every insertion into the published 77-colouring.

Positions in Lean and Python start at zero. Positions in the numerical table in the paper start at one. Natural-number subtraction in the Lean expression `count` is truncated at zero. The universal domain is required to work for **every** valid colouring, with any palette size. The finite seven-colouring file is from `arhancanli/quantavane-erdos-results`, commit `6a4c61d4b873f9cccc66c903993d319d3d2c1250`, `160/witness/k7_N77.txt`.
