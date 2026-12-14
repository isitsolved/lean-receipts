# Two commuting bijections on decorated partial matchings

IsItSolved posed-165. Solution to Problem 4.9 of Younggwang Cho.
https://arxiv.org/html/2611.30684#S4.Thmthm9

This package contains a standalone Lean 4.33.1 proof with Std only, and an
independent implementation in Python 3.10+. Unzip into an empty directory.
Run the following from the root of the extracted project.

    lake build
    python -B audit.py
    lake env leanchecker -v --fresh Cho
    lake env leanchecker -v Wire Rails Paths Point Bridge Turn Commute Matching Weights Sites Count Cho
    python -B matchings.py 9

The declaration audit prints sixteen statements with axiom dependencies and
runs an example. The last two Lean commands can take several minutes.
For a shorter smoke test use python -B matchings.py 6. Keep assertions on.
No computation on a bounded set of sizes is used in the proof.

## Entry points

Open Count.lean for Cho.problem49, the two coefficient identities. Weights.lean
defines the two actual maps S and R on Match n k, proves involutivity and
commutation, and evaluates their weights. Validity is a separate predicate,
with no mention of a path. Vertices are indexed from 0 to n-1. The list stores
the last position first. A dot records a vertex which is not a right endpoint.
An edge j a b at position i records (j,i) and the two decoration bits. earlier
requires j<i and pins lists both endpoints of every edge, with no repeats in
a valid object. The complement of pins is free, the fixed points. In a prefix,
free also contains left endpoints still awaiting their closes. Above counts
the free vertices strictly between the two endpoints, exactly the crossings
charged to the edge that closes now. scoreFrom counts shifts from later dots.
No algebraic moment identity is assumed.

* Wire proves finite cancellation using forward and reverse walks. Pool is a
  finite cover. Only its length bounds the fuel, with no sorting of weight classes.
* Rails links two systems of intervals by a weight-preserving map of unit cells.
* Paths defines H n k. The auxiliary index of a Tile is the rank from the right
  for an undecorated left endpoint, and the rank from the left for a decorated one.
  Tile.rank always gives the rank from the right. Path lists are reversed.
* Point contains pull and push (the pointed bijection) and point_weight.
* Bridge implements the change of last-step weights by joining intervals.
* Turn constructs the symmetry by induction on size and a decoration budget.
  Commute makes it commute with reciprocity using complementary weight levels.
* Matching gives the inverse codes. Weights transports the constructions.
* Sites proves the coordinatewise multivariate complement, the support lemma
  and a same-path swap when the two exponents agree at each closing.
* Count gives duplicate-free enumeration, all joint coefficients, and
  reciprocity restricted to any Boolean predicate on the path.
* Cho proves the exact one-decoration test fixed_criterion using the rank sums
  of the path, and the ordered two-palette refinement. The multiplication of
  factors in the manuscript is expressed via counts or exponent lists in Lean.

## Python conventions

In matchings.py an input is a tuple of edges (left,right,a,b) in increasing
order of right endpoint, with zero-based vertex labels. An absent vertex is fixed.
Histories are chronological. A down step stores the actual right rank and two
bits. Use decode(sym(encode(n,edges))) or decode(dual_path(encode(n,edges))).
The bridge routine has a reverse flag and follows the cells in either direction.
The memoized implementation avoids materializing Lean's finite fuel bounds.
It enumerates the independent edge model for tests and checks both maps, their
weights, both round trips of the bridge, the independent rank reversal, and
commutation. In the example for n=5 with edges ((0,2,1,0),(1,4,0,0)),
S gives ((0,3,0,1),(1,4,0,0)). The q exponent stays 3.

