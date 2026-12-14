# A composition return for paths below an arbitrary boundary

Companion to IsItSolved [posed-4156](https://isitsolved.com/api/posed/4156), Problem 7.1 of [Fang, Li and Lin](https://arxiv.org/html/2610.05665#S7). All results use Lean 4.33.1 with Std and no third-party packages. Python 3.10+ suffices for the two separate finite tests.

## Reproduce

Extract into an empty directory. From that directory run

~~~sh
lake build
lake env lean Check.lean
lake env leanchecker --fresh Returns
python -B audit.py
python -B replay.py
~~~

The fresh replay includes the imported standard library. Check.lean displays 20 statements with their axiom dependencies and runs the two-path example. Its expected output ends in

~~~text
[(2, 1, [1, 1, 1, 4]), (1, 2, [1, 1, 1, 3])]
~~~

## Proof guide

All names below are in FL. Lists use zero-based indices. Heights in the input start at one. Both paths include a virtual initial horizontal step in the height encoding. Words do not include that step. The Boolean true means north.

* Walk.lean proves word71 for all step words, starting with common endpoints and comparison at every east step. This comparison is the weak order of the two paths. The old and new endpoints coincide. The final string of north steps is reconstructed by write.
* Paths.lean proves problem71 for height sequences. Any positive composition is allowed. The sums function gives its partial sums. run_exact in Bound.lean characterizes start by all initial segments of that list. Path validity uses Fits with lower bound one.
* Floors.lean and Ceiling.lean justify run-length compression and comparison at the first step of each floor. The widths include the virtual step.
* Ranks.lean, Code.lean and Split.lean handle ordered selection of heights, subtraction of the index and reconstruction by sorted union.
* Bound.lean and Envelope.lean turn the path inequalities into individual bounds. FL.best implements a finite downward search. The proof of cap_good uses a feasible representative, so it never presupposes existence for an empty class.
* Bijection.lean proves maximum, realize and fiber. The fixed data are the ordered widths and the SET of occupied heights outside the chosen list, recorded in sorted order. Their floor indices can move.
* Contact.lean and Switch.lean give the two inverse elementary steps and the resulting involution on weakly increasing lists. They require no imported combinatorial theorem.
* Counts.lean implements finite enumeration and proves joint_iff, joint_unique and distribution. The Boolean function F may restrict both fixed lists. The constant true gives the unrestricted result. Returns.lean specializes to compositions in classes.
* Full.lean and Classical.lean identify the statistic on all heights with the block return, including equality chains ending at an actual contact. Returns.lean proves ones and ordinary_return under strict sampled ceilings.

## Independent experiments

audit.py uses all boundaries up to six real east steps and maximum height six, identifying final north tails. It checks admissible compositions other than all ones (328807 triples in 154437 classes), with 87073 additional all-ones triples checked against the recursive block return. replay.py checks the map twice on every triple for all subsets of the available heights up to five real steps and maximum height five, allowing zero east steps and the empty subset. Expected totals are 211652 triples in 162622 classes, 70976 moved, 31791 with no selected floor, and 13668 with at least one outside height changing position. The tests overlap and do not enter any Lean proof.
