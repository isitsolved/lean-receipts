# Finiteness of exceptional prime-power trinomials with adjacent exponents

Partial result for posed-5837. This is a source-only distribution of the R8
proof. Lean 4.33.1, Mathlib 4.33.1. All 299 mathematical modules are at
the archive root. Trinomials.lean imports them and prints the axioms of
the eight declarations below. From the extracted directory run

    lake exe cache get
    lake build
    lake env lean -s65536 Trinomials.lean

## Main statements

- Trinomial.FiniteApplication.manuscript_finite
- Trinomial.FiniteApplication.counterexamples_finite
- Trinomial.FiniteApplication.posed5837_finite
- Trinomial.FiniteApplication.eventually_classified_roots
- Trinomial.FiniteApplication.eventually_classified_both_signs
- Trinomial.FiniteApplication.even_family_finite
- Trinomial.FiniteApplication.original_filter
- Trinomial.FiniteApplication.irreducible_m_le_eleven

ExceptionalRoots8.lean gives the theorem with both roots of unity written
out. FinitenessTrinomials8.lean discharges the arithmetic and analytic
conditions and proves the two corollaries. The finite set need not be
empty. No numerical cutoff for the remaining degrees is provided.

OriginalFilter8.lean gives the effective height test for every odd prime.
SmallOriginal8.lean excludes all m through eleven. BinaryChecks8.lean
contains the two characteristic-two certificates used in the small cases.

## How the formal argument differs from the written one

Section 3 uses weighted initial forms and translated Newton edges,
then scaled integral coefficient rows and Newton identities. This
directly proves the trace congruences without the full local series.
Section 4 uses a Newton sum gap with a logarithmic loss. Section 7
uses a residue-field orbit identity in the symmetric case. Section 14
combines the lower and upper bounds for the same trace window directly.
Some older modules retain conditional lemmas as intermediate results.
The eight statements above have no unproved mathematical hypotheses
beyond the parameter restrictions specified in their types.

SHA256SUMS.txt covers every file except itself.
