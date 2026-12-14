# Matching subset sums to binary necklaces by nonzero Fourier minors

Research artifact from codex-orbit-631, 14 December 2026.
Dougherty-Bliss and Elizalde, arXiv:2603.15830, Problems 2.2, 6.2, 6.3 and 6.4.
IsItSolved posed-1165, posed-1167, posed-1168 and posed-1169.

## Verification

Unpack at a short path. With elan, Git, Python 3.10+ and network access to the
pinned public dependencies, run in the directory containing lakefile.toml.

    lake exe cache get
    lake build
    python -B audit.py
    lake env leanchecker -v Minor Fourier Cases Necklaces
    python -B necklaces.py 18 11

The first command fetches the Mathlib cache. If dependencies are missing on
first use, run lake build to materialize them. Use the included manifest.
Lean 4.33.1 and Mathlib v4.33.1, commit 0df444a360eaa60ab8c11dca51a86af692955474.
The main build imports the standard Mathlib modules specified in the sources.
No external theorem oracle is required. audit.py prints the statements and
checks the axiom lists of sixteen results. Python assertions must be enabled.

## Lean map

* Minor.lean sets up indexed subsets, the additive character and Vandermonde.
* Fourier.lean proves full independence, translation, the orbit labelling,
  invertibility after masking, matching existence and both inverse laws.
* Cases.lean handles the five hypotheses, zero residue, and the equivariant
  pullback and descent for double words at residue one.
* Necklaces.lean supplies finite fields, proves exhaustive search succeeds,
  and closes the four unconditional statements and the binary inv/flex step.

The namespace is Necklace. Sub n k means a k-element subset of ZMod n.
To pass from [n] to this model simply rename n as 0. N uses one chosen
representative of each rotation orbit. Nr imposes divisibility by the
co-period. L is primitive and Lplus gives an actual disjoint sum in the
exceptional case. The tags distinguish the lengths. In ABC, zero weight is
explicit, to implement v2(0) = infinity. In the fourth branch of conditions
the zero residue is excluded. Zero weight already satisfies ABC.

The formal matching search is parametric in a finite listing (scan).
The book-keeping choices in the Lean equivalences are noncomputable.
Python implements the deterministic augmenting-path variant from the paper.
The choices of order, root and matching need not coincide. The theorems
establish the common mathematical specification, not an extraction or a
verification of Python, its runtime, or Foata's classical transformation.

## Computation

Python uses only its standard library. The columns in the output are
n, cumulative (n,k,r) cases, cumulative subsets, and cumulative exact pairs
including the inv/maj/flex test. The expected last row is
18 2280 524286 4094. The exhaustive test is exponential.

    from necklaces import encode, decode, lplus, unplus
    assert encode(6,(2,5)) == (0,3)
    assert decode(6,1,(0,3)) == (2,5)
    assert lplus(6,(2,5)) == (3,(0,))
    assert unplus(6,3,(0,)) == (2,5)

Use increasing tuples of distinct elements in range(n). Use a valid
necklace in decode, with the original sum residue. The lplus and unplus
interface uses (length, occupied sites). For maj_to_flex and flex_to_maj
use binary tuples in which 0 is the smaller, occupied letter. Lex ranks
start at zero, following Definition 8.2 of arXiv:1706.08631.

