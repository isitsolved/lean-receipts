# Affine symmetries of optimal colourings at 78 in Erdős problem 160

Let $h(n)$ be the least number of colours needed on $[1,n]$ so that every four-term arithmetic progression with positive common difference uses at least three colours. Write $c$ for such a colouring. A permutation $f$ of the positions is a symmetry of its colour partition if there is a permutation $\pi$ of the used colours such that $c(f(x))=\pi(c(x))$ for every $x$. We test ordinary integer progressions throughout. The modular coordinates below specify permutations of the 78 positions.

**Theorem 1.** Identify the interval with the nonzero residues modulo 79 by its usual one-based indexing. The least palette size compatible with the symmetry $x\mapsto23x\pmod {79}$ is exactly **ten**. Without this symmetry the minimum is either seven or eight. Thus imposing this particular symmetry costs at least two colours. More generally, for a valid colouring with at most eight colours the only possible multiplicative symmetries modulo 79 are the identity and $x\mapsto-x$.

**Theorem 2.** Identify the interval with $\mathbb Z/78\mathbb Z$ by subtracting one. For every valid colouring with at most eight colours, its group of affine colour-partition symmetries $x\mapsto ax+b$, $\gcd(a,78)=1$, is an elementary abelian 2-group of order at most eight. In particular every nonidentity symmetry is an involution, and the only possible nonzero translation is by 39. This holds for every optimal colouring on the interval, whichever of seven and eight is the optimum.

The published seven-colouring of 77 positions and the six-colour obstruction give $h(78)\ge7$. There are explicit verified eight-colourings of 78 positions. The exact unrestricted value is still open. Earlier work examined inserting a symbol into a particular 77-position certificate and determined which triples could be monochromatic on 78 with eight colours. Here the restrictions apply to entire classes of candidate solutions, independent of any starting word. We found no published determination of the two symmetry conclusions in our source search. [Original problem](https://www.erdosproblems.com/160) · [Published seven-colouring](https://github.com/arhancanli/quantavane-erdos-results/tree/6a4c61d4b873f9cccc66c903993d319d3d2c1250/160) · [Six-colour obstruction](https://github.com/scottschluer/erdos160) · [Eight-colour witnesses](https://isitsolved.com/journal/0a64a0c8f0e3)

### Counting pairs and assigning orbits

A row of four positions has at least three colours exactly when at most one of its six unordered pairs has equal colours. If three or four colours occur, the multiplicities are $2,1,1$ or $1,1,1,1$. With at most two colours the two most balanced multiplicities are $2,2$ and already give two equal pairs. There are $\sum_{d=1}^{25}(78-3d)=975$ rows to check.

If $f$ has order $s$, its induced palette permutation satisfies $\pi^s=1$ on every used colour. Conversely any such permutation can be extended to extra unused labels by fixing them. We can therefore test a palette of exactly $k$ labels, including unused ones. Up to relabelling, the possible $\pi$ are indexed by the partitions of $k$ into divisors of $s$. On a position orbit of length $l$ choose the label $t$ at one representative. This choice is permitted when $\pi^l(t)=t$ and forces the labels at the remaining positions in the orbit. These assignments parameterize every candidate.

The exhaustive program builds the rows from their two endpoints. For a proposed orbit assignment it records the rows that acquire an equal pair internally. For two distinct assignments on different orbits it separately records the rows that acquire a cross-orbit equal pair. Two contributions to the same row, including two contributions from the same orbit pair, exclude that choice. At a search node retain every label consistent with the previously assigned orbits. Branch on a smallest remaining domain. Pruning as soon as a row has two equal pairs is sound because later assignments preserve those pairs. The only colour reduction uses permutations commuting with $\pi$: unused palette cycles of the same length can be exchanged and an untouched cycle can be rotated. Once a label from a cycle occurs, all its labels are distinguished. This search is finite and exhaustive. Its implementation is `exact_orbits.cpp`.

### The multiplicative symmetry costs ten colours

The multiplier 23 has order three modulo 79 and gives 26 position orbits, each of length three. For nine labels the four possible palette cycle types are listed below. The counts include the root and all recursive calls that survived the preceding assignments.

| Fixed labels | Three-cycles | Search nodes | Valid colouring |
|---:|---:|---:|:---:|
| 9 | 0 | 32 | no |
| 6 | 1 | 38,862 | no |
| 3 | 2 | 7,588,873 | no |
| 0 | 3 | 47,439,666 | no |

For ten labels use the permutation $(1\,2\,3)(4\,5\,6)(7\,8\,9)$, with 0 fixed. The following word in position order realizes the bound. Newlines divide the list only for readability.

```
1 0 3 4 1 9 2 3 7 4 1 0 5 8 7 2 3 4 5 8 9 9 2 7 8 1
6 0 8 1 0 7 3 5 9 2 9 3 0 4 5 6 4 5 2 0 7 1 8 4 5 3
4 8 3 9 9 2 7 8 7 6 5 6 9 2 6 4 1 3 6 5 7 6 1 6 2 8
```

The word passes all 975 rows and all 78 equivariance equations. For the other multiplicative symmetries, the group of nonzero residues modulo 79 is cyclic of order $78=2\cdot3\cdot13$. Its order-three subgroup was just excluded. A nontrivial order-thirteen element generates the subgroup containing 18. It must fix each colour when at most twelve labels are used, since a permutation of order thirteen would need a cycle of length thirteen. The orbit of 1 under 18 is $1,18,8,65,64,46,38,52,67,21,62,10,22$. Three of $62,63,64,65$ belong to that orbit. This rules out order thirteen. The remaining subgroup has order at most two, proving the last assertion of Theorem 1.

### Affine symmetries of the interval modulo 78

The affine group has order $78\varphi(78)=1872=2^4\cdot3^2\cdot13$. A nontrivial element of order thirteen must be a translation because its multiplier lies in the group of units of order 24. Its translation subgroup contains $x\mapsto x+6$. With at most twelve labels this subgroup acts trivially on colours, so the progression $0,6,12,18$ would be monochromatic.

For order three, cubing $x\mapsto ax+b$ gives coefficients $a^3$ and $(1+a+a^2)b$. Solving the two congruences modulo 78 gives the translations by 26 and 52, together with the maps $a\in\{55,61\}$ and even $b$. The translations are inverses and the two other multipliers are inverses. Thus there are 40 cyclic subgroups of order three with representatives $(1,26)$ and $(55,b)$ for the 39 even $b$. The exhaustive checker rejects all three palette patterns on eight labels for every representative. Together with the multiplier 23 modulo 79 these are 123 unsatisfiable instances, taking 87,984,260 search nodes. On seven labels the corresponding total is 3,424,830.

For order four, square the affine map to get $(u,v)=(a^2,(a+1)b)$ modulo 78. Require $(u,v)\ne(1,0)$ and $u^2=1$, $(u+1)v=0$. Testing the 24 units and 78 translations gives 104 cyclic subgroups after identifying each generator with its inverse. Conjugation by the interval reversal $x\mapsto77-x$ preserves ordinary integer progressions and sends $(a,b)$ to $(a,a-1-b)$. This leaves 54 representatives. There are nine palette patterns on eight labels with parts in $\{1,2,4\}$. All 486 instances are unsatisfiable, with 441,452 search nodes altogether. On seven labels the six patterns require 29,645 nodes. The files `fourfold.py` and `replay_orbits.py` generate these finite tests and record the individual results.

The symmetries of a colour partition form a group. Cauchy's theorem excludes odd primes from its order. An element of order at least four in a 2-group has a power of order four, also excluded. The group has exponent at most two, hence is abelian. By the Chinese remainder theorem the affine group on residues modulo 78 embeds in the product of the affine groups on $\mathbb F_2,\mathbb F_3,\mathbb F_{13}$. Each projection has exponent at most two. Over either odd field, a nonidentity affine involution is a reflection $x\mapsto-x+t$. The product of two distinct reflections is a nontrivial translation of odd order, so each projection has at most two elements. The affine group over $\mathbb F_2$ itself has two elements. The original subgroup consequently has order at most $2^3$. Its possible nonzero translation has order two in the cyclic group of order 78 and must be 39.

### Independent verification

A separate complete checker, `row_checker.cpp`, builds the table of extendible partial assignments for each four-term progression. An entry with one unspecified representative is the logical disjunction of its possible labels. The program intersects the remaining label domains with these tables as each representative is assigned. It branches in the reverse tie order from the pair-counting checker. It independently rejects all 123 threefold and 486 fourfold eight-label instances in 68,837,244 and 394,275 recursive calls. It also rules out the four nine-label patterns in 13, 30,836, 4,038,533 and 17,084,009 nodes, respectively, and finds a second valid ten-colouring. The reported ten-colouring was also checked by enumerating every four-element subset of positions and selecting the arithmetic progressions.

A second encoding assigns Boolean variables to orbit colours and equality events for pairs of positions. For each row and each pair of its six equality events it adds a clause forbidding both. The defining clauses make an equality event true exactly when the transported representative labels agree. Rotating an unused palette cycle and exchanging unused cycles of equal size normalize first occurrences. These formulas are generated independently from the search program. An external LRAT checker accepted all 66 reflection-reduced threefold instances on seven labels and all 486 reflection-reduced fourfold instances on eight labels. The archive contains the encoders, search records and regeneration commands. Lean checks the explicit ten-colouring with kernel reduction, the equal-pair criterion and the order-thirteen obstructions. The exhaustive lower-bound search is external to Lean. [CaDiCaL](https://github.com/arminbiere/cadical) · [LRAT checker](https://github.com/marijnheule/drat-trim/blob/master/lrat-check.c)
