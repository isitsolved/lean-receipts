# Parallel filling on odd squares

Reproduce at the root of this archive. Lean 4.33.1 with Std, Python 3.10+
with standard library only. Use assertions. No network calls in the proofs
or simulations. The pinned toolchain must be installed.

    lake build
    lake env leanchecker --fresh Kernel
    python audit.py

The checker can spend several minutes replaying imports. Kernel.lean
imports the proof and prints the dependencies of all sixteen target
declarations. The expected axioms are a subset of propext, Classical.choice
and Quot.sound. receipt-template.json records names for IsItSolved.
To request a receipt set its zip field to the archive's SHA-256.

## Mathematical conventions

Let n=k+1 be the number of seeds on a (2n-1)-square. For m=n-2 the
quantity in the spectrum and count statements is the elapsed number of
synchronous rounds. Start at time zero. Seed sets are predicates of two
integer coordinates. The eight update clauses plus persistence are listed
in Wave.Step. Wave.bounded explains the equivalence to a finite board.

* Wave.lean proves isolation for a separated square (cap_step), the
  one-round bound in opposite quadrants and reflection invariance.
* Join.lean proves the sharp time law. A Row is a list of adjacent blocks
  ordered along the rising diagonal, with their maximum internal time.
  The list has a slowest component. Ready means the two main diagonal
  corners finish last. The clock theorem fills a row with at least two
  components and returns a reflected Ready block and an unreflected Exact
  time, thus permitting alternating signs.
* Times.lean encodes unsigned trees by Shape. tip is a singleton. cat
  concatenates two nonempty lists of siblings. node makes a parent with
  those lists as children, then reflects vertically for use in a parent.
  board chooses the sign at the root. Rebracketing cat changes no cells.
  Theorems parallel and extremes concern the actual synchronous dynamics.
* Spectrum.lean proves an exact finite subset-sum criterion and, for
  n>=8, the eight missing times. The special case n=1 is a single seed
  already full and is outside the root-node statements.
* Counts.lean lists actual sets, proves absence of duplicates and exact
  membership in terms of elapsed time. The lists have lengths 2 and 2^k.

The link from minimum-cardinality spanning sets to separable plots is
the result of iis:2612.01423v4 (receipt 5488227a1366). Its definitions
are not imported here. The paper explains the correspondence between
that model and Shape, including flattening, reflection, and the change
of coordinates. The asymptotic analysis is in the paper.

## Exact computational certificates

audit.py uses numerical permutation tuples in increasing x order with
ranks starting at zero. Rank i at position j means seed (2j,2i).
It recalculates and compares all three CSVs byte for byte. To explicitly
regenerate the files in a working copy use python audit.py --write.

* times.csv contains the positive frequencies on labelled squares
  for 2<=n<=48. summary.csv includes support size, extrema, their
  multiplicities, and the sums of elapsed times and their squares.
  Both use the ordered-forest recursion, checked against the large
  Schroeder counts and the independent subset-sum support.
* direct.csv records comparisons for 2<=n<=9 between a bitset simulator,
  recursive decomposition and all predicted frequencies, including
  exact extremal sets. The SHA-256 for each n uses lexicographic rows
  of n ranks followed by the time, in ASCII CSV with LF and no header.
  For n<=6 the code additionally tests every permutation by a separate
  coordinate-set simulator, including those that fail.

