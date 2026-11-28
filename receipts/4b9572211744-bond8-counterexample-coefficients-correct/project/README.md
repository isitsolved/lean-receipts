# An eight-vertex weighted bond-poset counterexample

Lean 4.10.0 and Mathlib v4.10.0. With elan, Git and network access from a fresh checkout:

```sh
lake update
lake exe cache get
lake build
```

`Bond8.not_all_spanning_pairs_split` in `RealProof.lean` negates the restriction of Conjecture 4.13(2) to pairs assembled from connected graphs on three and five vertices. It checks that the chosen edge lists have valid endpoints and no loops, that each component is connected, and that each smaller list is contained in the larger one. The explicit lists represent simple undirected graphs. The smaller pair is a three-vertex path and a five-cycle. The larger pair closes the path and adds one chord to the cycle. Disjoint union gives eight vertices and two components in each graph, so the sign in the conjecture is positive.

`Bond8.coefficients_correct` enumerates all set partitions of each component, retains connected blocks, assigns each block of size s the weights 0 through s−1, evaluates the Möbius recurrence from the singleton partition, and takes the product for the two components. It checks the resulting coefficient list by kernel reduction with the decide tactic. The identification of this explicit component product with the whole-graph polynomial uses Proposition 2.2 of the source paper. The theorem is expressed using edge lists and this product. The equivalence to an independently formalized version of the authors' full graph and incidence-algebra definitions is outside the project.

`Bond8.witness_does_not_split` proves that the polynomial of the computed coefficients does not split over ℝ, in Mathlib's `Polynomial.Splits` sense. The proof establishes the necessary Laguerre inequality for products of real linear factors, then evaluates it at −3/2. The final non-splitting conclusion uses an exact rational violation. There is no numerical root finder.

The accompanying Python program `bond8_verify.py` takes another route. It constructs both full eight-vertex posets by cover relations and computes the Möbius function from the strict lower ideals without invoking component multiplicativity. Run `python bond8_verify.py` from the directory containing that file.

Source: [González D'León and Wachs, §§2 and 4](https://arxiv.org/html/2608.08692v1). An [earlier counterexample](https://www.trureturing.org/research/gonzalez-dleon-wachs-conjecture-4-13-2-refutation/) uses nine vertices in three components.

