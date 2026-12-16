# A verified classification for restricted multisets and necklaces

Companion to IsItSolved posed-1171. Lean and Mathlib v4.33.1.

    lake exe cache get
    lake build
    lake env leanchecker -v NecklaceProof

The single Lean source is self-contained apart from Mathlib. Its last 16
commands audit the dependency closures of the selected theorems.

Circular.Word n q is a function from ZMod n to Fin q. Index 0 replaces
index n. Circular.mass is the sum of its digits, Circular.moment the sum of
index times digit. Circular.restricted counts words of given mass and
moment. Circular.necklaces counts distinct sets of rotations of words of
given mass whose repetition number divides r.val. This number is n divided
by the least positive period of rotation by one (per_iff and per_pos).

The path to the answer is filtered, burnside, cycle_count, discrepancy,
read_eval, block_coeff, freqSum_eq, formula, to_gap, decision, exact_listing
and finite_table. ram uses the divisor recurrence for Ramanujan sums.
The polynomial variables g and e are gcd(n,k) and gcd(g,r.val).
The bound in finite_table applies for each fixed class g,e. The other
branches are short_case, coprime_case and at_boundary.

all_residues is the equivalence with simultaneous vanishing of the Fourier
blocks. at6, at15, at666 and at5061 are direct theorems about the two counts.
counterexample formalizes failure of extending the two-example list to all
weights. They use no assumed formula or external numerical certificate.

This module covers the main finite classification for q at least three
and the specified examples. The more specialized uniform statements in
Appendix A and the Python enumeration tables remain separate arguments.
