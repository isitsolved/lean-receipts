# What the endpoint proves

Fix a positive length n. A binary word is a function from ZMod n to Bool.
A site is occupied when its value is true. Weight is the sum of those bits.
Residue is the sum of occupied sites in ZMod n. The step turn 1 sends the
bit at i+1 to i. Period is Function.minimalPeriod for this step and
copies is n divided by period. The orbit of x is the set of all its turns.

Rows.iff_unique_preimage proves, for every word x and naturals k,r, that

    wt x = k and r ≡ choose(k,2) (mod n / minimalPeriod (turn 1) x)

is equivalent to existence of exactly one k-subset of ZMod n with sum r
whose recursively constructed image has a turn equal to x. The unique
quantity is the subset. Multiple turns can coincide. All residue representatives
are allowed. Rows.main_bijection proves bijectivity for the explicit forward
map in Rows.direct_rule. Rows.inverse_forward and Rows.forward_inverse
are its two round trips.

## Dependency map

* Delta and Digits prove the difference-table identities and uniqueness of
  the origin at the highest nonconstant difference.
* Origin packages normalized low digits, uses the high digits to recurse
  on d/p, and proves injectivity up to rotation at fixed sum. The carrier
  for the inner recursion is Engine. The equal-row bridge retains a single
  allowed constant when p divides d and the low sum vanishes.
* Split proves recovery for the gcd-based phase digits and the column
  pivot. It defines bit weights, periods, and input coordinates.
* Frames proves the projection and exceptional lift equation, and handles
  unequal types with a trivial cyclic stabilizer. The arbitrary cyclic
  origins used in the proof depend only on the corresponding orbit.
* Equal verifies gap integration, the carry through row zero, the constant
  stabilizer correction including p=2, and the equal-type branch.
* Recursion builds Codec by strong recursion at the least prime divisor.
  It proves the orbit injection and the stabilizer test in each branch.
  It assigns distinct turns to admissible residues, making the all-residue
  map an injection of the finite word type into itself. Finiteness supplies
  surjectivity. No previously known enumerative identity or global matching
  is used. Choice supplies the inverse of this bijection.
* PrimeRows translates to finite subsets and sets of rotations. It proves
  the exact recursive step and a local reconstruction theorem. LocalData
  records row types and labels, recursive decoding of the rows and a
  reassembled input. The glue function chooses only among pairs of cyclic
  offsets for the row origin and the pivot. For every eligible output,
  peel_step supplies such data, inverse_step identifies the reconstructed
  input with the inverse, and local_unique identifies the row types and
  the cyclic class of their labels. The executable decodes phase and digit
  data explicitly. There is no global search over subsets in the algorithm.

## Cost boundary

Rows.budget_bound proves the recurrence estimate for any local cost bounded
by n² B(n), with B monotone. The result is at most 2 n² B(n) for the full
tree. Estimating the costs of primitive operations and showing that the
executable realizes the stated bound are separate mathematical arguments.
The proof of the bijection is unconditional and does not use this hypothesis.
The concrete Python tie choices and their agreement with a chosen realization
of the abstract maps have not been formally verified.

