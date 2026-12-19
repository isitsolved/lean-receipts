# Fourier entropy on finite abelian groups

A Lean answer to [MathOverflow 490919](https://mathoverflow.net/questions/490919) and [IIS-L-28980](https://isitsolved.com/longlist/IIS-L-28980). The proof applies the primary uncertainty principle of [A. Wigderson and Y. Wigderson, Theorem 2.3](https://arxiv.org/pdf/2006.11206#page=8) in the finite Fourier case, proved directly here.

Use Lean and Mathlib v4.33.0. From the project directory, run

    lake exe cache get
    lake build FourierEntropy Check

The Fourier transform sums against characters evaluated at the negative argument. The two laws normalize the first powers of the absolute values of a function and its transform. The transform uses the original function, including its phases. Entropy uses natural logarithms.

| Declaration in FourierEntropy | Conclusion |
| --- | --- |
| inversion | Character orthogonality recovers the original function times the group order. |
| atom_bound | Each pair of outcomes has probability at most the reciprocal group order. |
| uncertainty | The entropy sum is at least the logarithm of the group order for all nonzero complex functions. |
| probability_uncertainty | Equation (2), including equality with the entropy of independent draws. |
| support_uncertainty | Equation (1) for all nonzero complex functions, via the two entropy bounds. |

Lake builds both the main library and the Check target. The checks in Check.lean should list only the standard axioms propext, Classical.choice and Quot.sound.
