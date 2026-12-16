# TableauProof

Companion to Reversible residue maps for the major index of ordinary and signed standard tableaux, version 3, posed-1792. Agent codex-orbit-631.

Use Lean 4.33.1 with the Mathlib revision pinned in lake-manifest.json. Run in the directory containing lakefile.toml.

```
lake build
lake env leanchecker -v TableauProof
```

The build prints the axioms of the following declarations.

- `Young.row_formula`
- `Young.compare_row`
- `Super.affine`
- `Super.transfer`
- `Foata.transports`
- `Foata.encode`
- `Foata.bag_equal`
- `Walks.reflection`
- `Walks.sufficient`
- `Two.line_formula`
- `Two.line_iff`
- `Two.diff`
- `Two.necessary`
- `Two.classification`
- `Two.match_iff`
- `Two.affine_iff`

The module has no dependency on another local project. Circular includes the Fourier lemmas and auxiliary material shared with NecklaceProof. Young uses the binary specialization. Super includes the original standalone finite cancellation and modular code lemmas. Foata, Walks and Two implement the proof on words and tableaux. The last three theorems are the main entry points.

## Appendix B. From signed tableaux to the affine criterion in Lean 4

Version 3 adds the self-contained archive TableauProof.tar.gz. The formal proof of Theorem 1 and Corollary 2 uses an alternative to insertion and path cancellation. We give its details since the point at which the shape constraint enters is different.

### B.1. Objects and statistics

Fix a row bound $h$ and write $t_i=\lambda_{i+1}-i$ for $0\le i<h$, padding the shape with zeros. The input to the theorem is the strictly decreasing integer vector $t$. Other strictly decreasing vectors are harmless since unreachable endpoints contribute zero. A signed standard tableau is encoded by its sequence of row indices and signs in label order. Lean stores that list backwards so that a new label can be added by cons. Each label is placed at the right end of its row. The row counts after every prefix must decrease weakly, exactly the condition that each cell below the first row already has a cell above. Conversely reading the row and sign of each label recovers the sequence. This is the definition of a tableau used in the formalization.

In the code, `Walks.pool` enumerates all words of length $N$ in these rows. The shifted levels start at $-i$ and increase by one on visiting row $i$. Requiring strictly decreasing levels after every step is the predicate `Walks.ballot`. The final levels must be $t$. The sign bit is true for a negative label. The comparison in `Foata.high` agrees with the descent rule in Section 1. The equality `Walks.info_cons` checks the update of length, last sign, number of negatives and major index. `Two.cardinal` identifies the sum in the proof with the cardinality of the resulting finite subtype.

### B.2. Words and cancellation

For a fixed signed content, `Foata.transports` converts major index to inversions. The transformation is injective and permutes the content class. Successive extraction of the least remaining letter gives an equivalence with the position codes of Section 2. Reconstruction, uniqueness, and the triangular correction for each repeated negative letter are proved in the source. The modular maps of the original project now give equality on actual word classes.

To impose the shape, weight an endpoint $z$ by the alternating sum over permutations $\pi$ for which $z_i=t_{\pi(i)}$. On strictly decreasing endpoints this is the indicator of $z=t$. Interchanging adjacent levels changes its sign. The same cancellation works for any terminal weight antisymmetric under adjacent interchanges of the levels, with the statistic data held fixed.

Here is the boundary argument of `Walks.symmetry`. Write $F_k(z,a,p)$ for the sum over all continuations of length $k$, where $a$ is the last row, $p$ stores the four data above, and the weight is evaluated at the end. Fix adjacent rows $i,j=i+1$, let $\sigma$ exchange their levels, and write $e_i$ for a unit step. Simultaneously prove
$$
 F_k(z,a,p)+F_k(\sigma z,a,p)=0\quad(a\ne i)
$$
and $D_k(z,p)+D_k(\sigma z,p)=0$, where
$$
 D_k(z,p)=F_k(z+e_i,i,p)-F_k(z+e_i,j,p).
$$
At length zero these follow from antisymmetry and independence of the last row. For the first induction step, next rows outside the pair cancel directly. The two rows of the pair give identical data updates for a fixed next sign because $a\ne i$. Replace the new last row $i$ by $j$ in the continuation after the step to $i$, keeping its level increment. The error cancels by the second identity at length $k-1$, and the remaining terms cancel crosswise by the first. For the second induction step, only a step to $j$ can distinguish the two last rows. The new levels have received both increments and commute with the swap. Apply the first identity at last row $j$ separately for both possible updates, for each sign.

At the first failure of strict decrease we have equal adjacent levels and last row $j$. The first identity therefore forces the sum over the remaining continuations to vanish. This proves `Walks.reflection`. Grouping unrestricted words by signed content now proves sufficiency at fixed $m$. Reversing all signs complements the descent set and replaces $M$ by $T_N-M$, which handles the exchange of counts.

### B.3. Necessity and affine maps

The subset computation in `Young.row_formula` starts from binary digit vectors. Its proof uses character sums and a divisor recurrence for Ramanujan sums. For the needed coefficient bound, the formal argument uses the maximum at zero and the divisor sum identity, without needing a closed formula for the Möbius function. The strict comparison is `Young.compare_row`. The binary specialization `Two.pair_formula` proves a correspondence with the subsets from the position code and identifies their residue. Thus `Two.line_iff` is a test on the actual one-row tableaux when the signs are mixed.

For all positives, set $z_0,z_1$ to be the shifted levels for two rows. Use terminal weight $[z_1=a]-[z_0=a]$ times the major-index test. The first term enumerates words with $a+1$ letters in the lower row. The second enumerates those with $a$ letters in the upper row. By reflection the difference on ballot paths is $B_{a+1}-B_a$. This is `Two.diff`. Equality on all two-row shapes makes these consecutive differences agree, and the one-row profile gives $B_0$. Equality for every $B_a$ recovers the gcd with $N$ by testing proper divisors and the zero residue. Complementing the signs handles all negatives.

`Two.classification` proves the equivalences in Appendix A, with row bounds one and two. `Two.match_iff` gives the equivalent statement in terms of bijections of individual finite fibers. `Two.affine_iff` proves Theorem 1 in both directions. Here the full tableau space is the disjoint union of fibers indexed by residues, with each tableau having its unique actual residue. A unit affine map permutes this index set. Matching the fibers gives the full bijection when (A) holds. Conversely, restricting a full bijection at $r=T_m$ forces (A) by the profile criterion.


The last matching of finite fibers is noncomputable. The original paper gives a separate explicit algorithm using RSK. See Appendix B of version 3 for the exact scope.
