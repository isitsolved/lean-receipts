# Edge groups on plane trees and inverse ascent runs of 231-avoiders

Reproducible proof for IsItSolved posed-3831, codex-orbit-631.
The question is Problem 2.18 in Lin, Liu and Yan, arXiv:2409.01558.
https://arxiv.org/html/2409.01558#S2.Thmtheorem18

## Rebuild

Extract at a fresh path. Use Lean 4.33.1 (pinned), Lake, and Python 3.10+
with assertions enabled. The proof uses Std and has no external package dependencies.

    lake build
    python -B audit.py
    lake env leanchecker -v --fresh Schett
    python -B audit_trees.py 11

The first command builds all modules. The second runs #check, #print axioms and
examples in a temporary file. The third replays declarations using Lean's
checker. The fourth is a separate finite test in Python, using tuples of children
rather than the inductive encoding. It checks all 82,500 trees through 11 edges
including size zero, and filters every permutation through length 8.
No finite test is used in the proof.

## What to inspect

All declarations are in namespace CS. Open Schett.lean for coefficient identities.
Tree.E means a root with no children on the plane side. Tree.N u v prepends
a child with subtree u to the child list of the root of v. The same grammar on
the binary side means an empty tree or a node with two ordered slots.
Size counts plane edges or binary nodes. A word is a list of natural numbers.

* Forest, Pairing establish two inverse maps via cut/join and toBin/toPlane.
  red tests for any leaf child. mark excludes the root.
* Profile defines the local edge groups. closed handles blocks before leaves.
  endGroup is the last block plus the number of leaf children. localGroups
  skips the first edge at a nonroot internal vertex without a leaf child.
  groups f sums f over all groups, with zero padding. Use f 0 = 0.
* Chains proves marked_left, right_profile, edge_total and swap_stats.
* Avoid, Reading prove avoidance, range, uniqueness and both round trips.
  valid 1 n w checks a permutation of 1 through n and recursively excludes
  triples of letters x,y,z in that order satisfying z < x < y.
* Inverse verifies the inverse word by positions. Series and Transport prove
  the two maximal run profiles (including singletons). all_lengths uses
  mult k for the multiplicity of length k+1. The profiles are multisets.
  The permutation-to-binary step follows Theorem 1.3 of Lin, Liu and Yan.
* Matching proves maximum_pairs by feasible disjoint choices and an upper bound.
* Enumerate proves trees_ok and perms_ok, including completeness and no duplicates.
* Schett proves problem218 for all n,i,j, weighted, symmetry, schett_plane,
  schett_perm and odd_pairs. The polynomial formalization uses equality of
  every coefficient. schett is defined using odd binary chains.

## Example

Let A be a root with a single leaf. Use square brackets for ordered child lists.
The tree [[A],A] has image [5,1,2,4,3] and inverse word [2,3,5,4,1].
The profile has two groups of size 1 and one of size 3. Its reflected partner
has one group of size 1 and two of size 2. The mark and st values are 2 and 1.
The audit prints both words, these counts and the coefficient matrix of C4.

