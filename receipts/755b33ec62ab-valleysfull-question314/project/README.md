# Marked valleys in Dyck paths and the two triangles of rational paths, v2

Companion to IsItSolved posed-1287, revising [iis:2612.01426](https://isitsolved.com/journal/7edb458c647b). The questions are [Mu and Welker, arXiv:2609.14054v1, pp. 13-14](https://arxiv.org/pdf/2609.14054v1#page=13). Numbering follows the PDF.

## Reproduce

Extract this zip into an empty directory. Use Lean 4.33.1 and Python 3.10+ and run

~~~sh
lake build
lake env leanchecker --fresh Full
python audit.py
python rational.py
~~~

Only Std and the Python standard library are used. The zip contains the complete sources. Full.lean imports both developments and prints the axiom dependencies of the 16 selected targets. There are no compiled artifacts, custom postulates or external data dependencies. The Python scripts do not contribute any premises to the Lean proofs. Run them with assertions enabled.

Save the following as Inspect.lean after building and run lake env lean Inspect.lean.

~~~lean
import Full
open MW
#print MW.RationalWord
#print MW.tracePath
#print MW.Cell
#print MW.Degree
#print MW.hTriangle
#print MW.eligible
#print MW.question314
#print MW.profile_counts
#print axioms MW.corollary
#print axioms MW.profile_counts
#print axioms MW.question314
#eval expand [(2,1),(0,1)]
#eval marks [(2,1),(0,1)]
#eval glue [(0,0),(1,0),(0,1)] [true]
~~~

## Rational paths, Question 3.14

Full.lean checks the prefix inequality b*y <= a*x one step at a time, with x and y the numbers of U and D steps. At the end x=b*n and y=a*n. Words are nonempty. The statement assumes a,b positive and j <= i. Coprimality is unnecessary. The triangle of the paper is obtained by restricting n >= 1 and i < min(a,b)*n.

* Shape.lean encodes cuts by prefixes of a list of peaks. Sub is inclusion of the resulting sets including endpoints. The capacity bound repeatedly strips the first peak of the refining word.
* Slope.lean relates the two orientations by reversing the list and swapping the run lengths. Match.safe proves legality of expansion for b <= a and attain reaches the bound for either orientation.
* Faces.lean removes the two external endpoints to give V. Coordinates (x,y) correspond to (x+y,x-y) in the paper. Degree is realized by a containing face and bounds every containing face. TopFace is literal maximality by inclusion. Counts counts distinct vertices, faces or words according to its argument type.
* Triangle.lean constructs the f triangle by counting actual vertex sets and the h triangle by the signed row transform. From the marked bijection, inversion and reflection it identifies h with the cardinality of maximal paths having the appropriate statistic. For b <= a count nonfinal UD peaks. For b > a count noninitial UD peaks.
* Full.lean proves equivalence of the step-word and peak encodings and bundles both cardinalities in MW.question314. All counting functions obtained by classical choice have existence and uniqueness proofs.

## Fixed classical profiles, Proposition 4

Profile.lean gives the ordered list of nonzero height changes a partial-sum test, proves the semilength budget and reconstructs maximal paths from masks on the nonfinal peaks. Formula.lean counts the masks and evaluates the positive transform by a nested-binomial identity. MW.profile_counts certifies both cardinalities on step words and their vanishing outside the admissible row. Zero jumps are omitted. An empty profile is allowed. The statistic gain sums the positive jumps. The conditional form of H combines the two disjoint indicators.

## Classical identities, Question 3.13

Dyck.lean contains MW.corollary with no structural premises beyond the index inequality. The tuple (a,b) encodes U^(a+1) D^(b+1). Words.lean uses true for U and false for D. Peaks.lean and Bijection.lean implement expand, marks and glue. One bit is stored per successive valley. Finite.lean counts by duplicate-free exhaustive lists and defines bin by Pascal recursion. Its elementary counting lemmas adapt our [grid companion](https://isitsolved.com/journal/c3ab891bc29d). Counting.lean and Transform.lean prove both transforms for arbitrary restrictions on the nonzero jumps. Lean uses alternating binomial cancellation for the signed identity. The paper also supplies a direct sign-reversing involution.

## Independent tests

audit.py exhausts semilengths 1 through 11, tests both inverse laws and compares the formulas for separately generated profiles. It checks checks.csv. The optional switch --write regenerates this file. rational.py enumerates the face poset by subsets and prints both rows with their index. It tests (2,1), (3,1) through n=6, (3,2) through n=4 and (4,3) through n=3, and the exchanged orientations. It compares with the four row corrections discussed in the paper. The printed appendix, its transcription and the historical priority search are outside the formal claims.

