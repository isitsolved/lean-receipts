# A transported Gaussian outside Schwartz space

This Lean 4.33.0 project accompanies the answer to the second question in [MathOverflow 295752](https://mathoverflow.net/questions/295752), [IsItSolved IIS-L-40680](https://isitsolved.com/longlist/IIS-L-40680).

Use the pinned Lean and Mathlib versions. Run

    lake exe cache get
    lake build SchwartzFlow

The single module checks the explicit map in the coordinates (x, frequency of w, y, z). It verifies addition of times, the reciprocal scaling factors, and an exact Gaussian value multiplied by the absolute value of the last coordinate. That product is unbounded. The final theorems exclude equality with any Mathlib SchwartzMap, even almost everywhere for a measure positive on nonempty open sets. The file prints the axioms of these checks.

The operator-theoretic part of the counterexample appears in the paper. The attachment does not formalize the partial Fourier transform, the generator, the core argument, the Schwartz membership of the initial Gaussian, or the unitarity proof.
