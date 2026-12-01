# Bounded palettes for Erdős problem 160

The main theorems are `ProgressionColours.Eight.full_eight_spectrum`, `ProgressionColours.Eight.eight_optimum`, `ProgressionColours.bounded_palette_coprime`, and `ProgressionColours.sharp_with_one_extra`. Positions in the computation start at zero.

Run `lake exe cache get`, `lake build`, and `lake env lean audit.lean` with the toolchain named in `lean-toolchain`. The pinned Mathlib dependency is in `lake-manifest.json`. `EightData.lean` contains the 55 words, bit masks, and a word and orientation for every marked triple. `EightChecks.lean` checks the data by kernel evaluation. `EightSpectrum.lean` deduces the mathematical statement from those checks. `SparsePalette.lean` and `PaletteDomains.lean` give the general bounded-palette proofs. `ArbitraryInsertion.lean` checks the single-insertion obstruction for any additional colour.

Run `python3 check_eight.py` beside `eight78.json` for an independent verification using only the Python standard library. The JSON file stores the eight-colour words in ordinary position order. A word and its reversal may certify different triples. Removing the words and re-running the search is unnecessary for verification.
