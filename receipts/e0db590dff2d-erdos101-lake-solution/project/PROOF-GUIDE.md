# Erdős #101: a reading guide to the Lean proof

Let \(L(n)\) be the maximum number of lines containing exactly four points in a real planar \(n\)-point set with no five collinear. The conclusion is \(L(n)=o(n^2)\). No fixed power saving is asserted.

The entry point is **OMA.solution**, whose proof term is

```lean
Erdos101Adapter.geometry_frontier CapCurveTail101.tail
  (CapTraceMean101.physical CapChordGoal101.goal)
```

The two arguments are proved geometric bounds. To see why both are needed, start with the contradiction in steps 1, 5 and 6, then read steps 2–4 for their proofs.

## 1. Turn a dense counterexample into a recurrent incidence pattern

Negating little-o yields arbitrarily large configurations with at least \(\delta n^2\) four-point lines for one \(\delta>0\). Call each ordered four-point incidence a **mark**. Two points occur together in at most one mark. In a dual chart a point \((x,y)\) gives the line \(b=y-mx\), so each mark is a concurrence of four lines.

Select four separated roles and rich cells with room around the marked region. Shifted dyadic grids control how the angular distributions of crossing pairs change with scale. Rigidity of the corresponding position tests, including boundary estimates, gives uniform integrability of pixel counts: large occupancies cannot hide a fixed proportion of the mass. This matters because a limit taken at a typical pixel could otherwise see no marks.

Average translates of the finite boards and take a stationary limit of their **incidence records**. Each finite observation still has real witnesses; taking a limit of point coordinates alone would not preserve distinctness. Pruning and geometric contraction give a connected sample generated from a finite seed. In windows of radius \(D\) it has \(O(D)\) identities and \(\Omega(D^2)\) marks. Any two-coloring with both colors on a fixed positive fraction of \(D\) inner identities has \(\Omega(D^2)\) mixed marks. The constants may depend on that fraction.

*Read:* Erdos101Density, CapSupply101, CapWhole101, CapProcess101, CapChosen101.Sample.

## 2. Exclude concentration on real curves

For fixed \(d\ge2\) and sufficiently large \(n\), any nonzero homogeneous polynomial of degree 1 through \(d\) vanishes on at least two slots of at most \(n^2/d^5\) marks. The estimate is uniform in the polynomial. If such incidences are dense, grid and path counting pass to a dense restriction with regular, nonflat curve data for all four slots. For each triple, a differential web identity then holds outside a sparse exception. The four triple identities cannot hold together: their sums would force each of the four nonzero individual terms to vanish.

*Read:* CapForceRole101.all_ready, CapFreeCount101.web, CapRecordBound101.clash, CapCurveTail101.tail.

## 3. Exclude additive labels on the real incidences

Even auxiliary labels in \(\mathbb C^2\), injective within their respective roles, cannot obey \(f(A)+g(B)=h(C)\) on a positive-density family. A finite character and bin argument removes collisions and fixes the carry. Density Hales–Jewett yields many translated grids with one common step. In the real configuration, the eight-out-of-nine cubic rule propagates through a grid. Overlap and interpolation recover a common nonzero cubic meeting two slots of a positive proportion of marks. This contradicts step 2. Real witnesses are essential; the assertion is not about arbitrary linear hypergraphs.

*Read:* CapChar101, CapHJDense101, CapHJGrid101, CapChasles101, CapShadow101, CapNoAdd101.noDense.

## 4. Exclude the auxiliary affine pattern

The second geometric bound controls restrictions and reorderings in which three auxiliary positions satisfy \(C=(1-r)A+rB\) and the fourth records their direction. A fixed ratio is already additive. The remaining case leads to a function-field window. Rank and specialization give a coordinate-height bound controlled by the mean ratio height. The determinant argument gives the opposite estimate, with an arbitrarily small factor, provided certain double incidences are sparse.

Failure of that sparsity produces dense complex chords with bounded-degree endpoint curves and few slopes. Tangent identities force a dense restriction onto one conic. Thinness rules out a pair of lines. In suitable coordinates a chord gives either a sum or a product of endpoint labels determined injectively by its slope. In the product case splitting into two principal-logarithm ranges makes the equation additive without a wrap-around error. Step 3 rules out both cases.

*Read:* CapTriBound101.low_windows, CapAuxHeight101.threshold, CapChordDual101.conics, CapChordLabels101.labels, CapTraceMean101.physical.

## 5. Pass from closed walks to one number field

A step on a mark carries a nonzero scalar coefficient; coefficients multiply along walks. The finite seed gives a finitely generated field model. Using both geometric bounds, determinant and valuation estimates allow an arbitrarily small fraction of marks to be removed in large windows so that every remaining closed walk has algebraic gain. Recurrence rules out a fixed nonalgebraic walk: too many of its translates would need to meet the deleted marks. Rescaling along paths now puts the relevant rows in a finite-dimensional space over one number field.

*Read:* CapFieldCuts101.cuts, CapEvery101, CapGlobalGauge101, CapCoordinates101.Frame.

## 6. Make the gains finite and obtain the contradiction

Residue hyperplane estimates and robust mixing make lattice normalizations compatible across nearby windows. Recurrence supplies quadratically many good centers together, with a shared normalization **per window and per sufficiently late finite place**. At the finitely many exceptional places, including the Archimedean ones, vertex corrections telescope along short walks. After trimming, the normalized coefficients have bounded height. Northcott finiteness leaves a fixed finite palette in the number field.

A common coefficient pattern survives on a dense subfamily. Adding a coordinate makes those marks mixed for one linear test, contradicting the mixed-mark bound derived from step 4. This eliminates the original positive-density sequence.

*Read:* CapJoint101, CapLatticeEscape101, CapTransferTape101.Many, CapContrastLog101.sparse, CapAbsPlaces101.northcott, CapAnchorForms101.actual_mixed, CapTerminalGauge101.from_recurrence.
