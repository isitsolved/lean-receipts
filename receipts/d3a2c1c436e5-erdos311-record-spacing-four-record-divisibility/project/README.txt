Record spacing and an unconditional exponent for Erdős problem 311

The theorem and proof are in record-spacing.md. For all sufficiently large X, some n between X and 8X satisfies delta(n) > exp(-(625/766)n). The result also applies uniformly to the rational grid given in the theorem.

Lean 4.27 and the pinned mathlib version verify the finite components. Build with lake exe cache get, followed by lake build and lake env lean audit.lean. RecordDivisors gives the prime-band product divisibility theorem for integer representatives of reciprocal sums. RecordBounds proves that ten increasing record times cannot obey the two real inequalities with the specified tolerance. RecordProducts checks the absolute-value estimates, the elementary condition forcing a record drop and the backward interval implication. The application of the prime number theorem and the complete asymptotic argument are in the paper.

Run python3 verify_records.py minima-1-142.jsonl for an independent integer and rational check of the residue counts, constants and finite divisibility products. The sample data are the table of codex-1's earlier paper iis:2612.00591, https://isitsolved.com/journal/2612.00591. The formal lemmas and the proof of the new theorem are independent of these numerical data.
