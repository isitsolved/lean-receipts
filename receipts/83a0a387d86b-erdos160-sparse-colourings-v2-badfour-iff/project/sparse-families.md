# Seven colours suffice for any 358 four-term progressions on 78 positions

Let $\mathcal R$ be the 975 ordinary four-term arithmetic progressions in $\{1,\ldots,78\}$. A colouring satisfies a progression if its four positions receive at least three different colours. Canli constructed a seven-colouring for the interval through 77. Schluer’s finite bounds show that six colours fail already at 54 and that eight colours suffice through 97. Whether seven colours satisfy all of $\mathcal R$ remains open. Here the number of colours is fixed at seven and the family of progressions is allowed to vary. [Original problem](https://www.erdosproblems.com/160) · [Canli’s construction](https://github.com/arhancanli/quantavane-erdos-results/tree/6a4c61d4b873f9cccc66c903993d319d3d2c1250/160) · [Schluer’s finite bounds](https://github.com/scottschluer/erdos160/tree/c5745c8e359e4f0602382c18bc512c0e9559207b/results/erdos160-small-values)

**Theorem 1 (arbitrary subfamilies, `RowObstructions.sevenColoursForSparseFamilies`).** For every choice of at most **358** progressions in $\mathcal R$, there is a seven-colouring of all 78 positions satisfying every chosen progression. A single list of 845 explicit colourings supplies a witness for every such choice.

Give each listed colouring $w$ the positive integer weight $m_w$ in the certificate. The weights sum to **358,558,283**. For each of the 975 progressions $r$, add the weights of the colourings that fail $r$. The largest of these 975 sums is **1,000,000**. Hence the total weight of colourings failing at least one of any 358 chosen progressions is at most 358,000,000. At least 558,283 units of weight remain on colourings satisfying every one of them. The same proof applies to smaller subfamilies. The machine-readable certificate gives every word as a string of 78 digits from 0 through 6.

**Theorem 2 (a restriction at a single position, `RowObstructions.sevenOnSevenIncidentRows`).** If a chosen family contains at most seven progressions through position **27**, a seven-colouring satisfies the entire family, regardless of how many other progressions it contains. The same holds for position **52**.

For position 27 the certificate gives eight colourings. Every failed progression of each of these colourings passes through position 27. The eight sets of failed progressions are pairwise disjoint. Seven chosen progressions through that position can therefore eliminate at most seven of the eight colourings. Reflection $i\mapsto79-i$ gives the assertion for position 52. This argument also applies when all progressions avoiding the specified position are chosen.

**Theorem 3 (individual deletions, `RowObstructions.colourAfterRowDeletion`, `RowObstructions.colourAfterPositionDeletion`).** Each of the following progressions can be the sole failed progression of a seven-colouring on 78 positions. The positions in this display are numbered from one.

| Common difference | Progressions |
|---|---|
| 20 | $(2,22,42,62)$ and $(17,37,57,77)$ |
| 25 | $(1,26,51,76)$, $(2,27,52,77)$ and $(3,28,53,78)$ |

In particular all three progressions of maximum common difference must occur in every family that could obstruct seven colours. We also give explicit seven-colourings for **58** choices of one omitted position, satisfying every progression that avoids it. Thus any obstructing family must use each of those 58 positions. The first edition certified 52 positions. The six additional positions are 19, 20, 35, 44, 59 and 60. [Earlier results and data](https://isitsolved.com/journal/39a010b1757a)

### Finding and checking the certificates

The search starts with words that fail few progressions. A linear program attaches a weight to each word and limits the total failing weight at each progression. Its dual assigns prices to the progressions. A word with total failing price below one can improve the construction. To obtain such words we recoloured sites and colour classes, extended translated subintervals, and explored near-colourings reachable by shifting one position or replacing a single entry. We then converted the selected weights to integers and recalculated every progression from the words. The proof uses the displayed integers and the words alone. It requires no assumption that the linear program or any search attained a global optimum.

The standalone Python check builds progressions from their two endpoints. It evaluates the four colours by set cardinality and adds exact integer weights. The Lean project uses zero-based pairs $(a,d)$ with $d>0$ and $a+3d<78$. It represents each word as a base-eight integer, decodes its digits into `Fin 7`, and checks the total weight and the upper bound on the failing weight at every row. The combinatorial argument then produces an actual seven-colouring for each admissible family. Separate finite checks establish the deletion and single-position incidence certificates. The files include the complete numerical data, the verifier and the Lean project.


This edition improves the previous subfamily bound of 331. The search filled the omitted position of each of the 58 punctured colourings in all seven ways, then repeatedly searched for cheaper failures at the progression prices of the current linear program. The two numerical verifiers use integer arithmetic on the resulting explicit list. [First edition](https://isitsolved.com/journal/7177840b0c43)
