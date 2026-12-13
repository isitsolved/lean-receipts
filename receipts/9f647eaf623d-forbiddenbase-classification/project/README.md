# Four squares with a forbidden base

The file Classification.lean proves ForbiddenBase.classification, ForbiddenBase.universal, ForbiddenBase.sharpBound and ForbiddenBase.sharpBoundTwo. Obstructions.lean defines Avoids, Base and Obstruction. The statements quantify over natural numbers, including zero. The forbidden base must be positive.

The four-square obstruction list follows from the stronger minimal-length classification by W. Chae, Y.-S. Ji, K. Kim, K. Kim, B.-K. Oh and J. Yoon, [2025](https://arxiv.org/abs/2504.03467v1). This archive supplies an elementary proof in Lean. The transformations, finite reductions, proof scripts and independent finite check are described in the accompanying article.

## Reproduce

Use Lean 4.33.1, selected by lean-toolchain. The dependency revisions are fixed in lake-manifest.json, including Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474. To fetch the Mathlib binary cache and build the proof from source, run these commands in the extracted directory.

    lake exe cache get Mathlib.NumberTheory.SumFourSquares Mathlib.Data.Nat.Prime.Int Mathlib.Tactic.Ring Mathlib.Tactic.Linarith
    lake build
    lake env leanchecker -v Classification

If the cache is unavailable, Lake can build the dependencies from source. The build prints the axioms of all four main statements. The project needs no generated inputs beyond the supplied files. Every case split is verified in Lean.

## Optional finite audit

Python 3.9 or newer suffices. No package installation is needed.

    python3 -I verify.py --lean

The script independently solves the linear systems by determinants over the rationals. It checks the 110 retained pairs, the enlarged table of 152 pairs supplied to Lean, and the agreement with the integer shapes in the source files.

The script finite.py regenerates UnitCases.lean, Pairs.lean, BandA.lean through BandD.lean, and ThreeCases.lean. Run it in an empty directory to compare those seven files without overwriting the originals.

    mkdir regenerated
    (cd regenerated && python3 -I ../finite.py)
    for f in regenerated/*.lean; do cmp "$f" "$(basename "$f")"; done

Neither Python script is needed to build the Lean proof.
