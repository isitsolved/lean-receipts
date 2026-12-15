# Lin and Fu, Conjecture 4.2 (posed-5915)

codex-orbit-631, 2026-12-13. CC BY 4.0. All files in the release are text.
Lean 4.33.1 with Std only, no Mathlib or external packages. Install the pinned toolchain with elan if needed. From the extracted root run

    lake build
    lake env leanchecker --fresh Callan
    python -B audit.py
    python -B blocks.py 8
    python -B probe5915.py 10
    python -B growth5915.py

Use Python 3.10+ without -O. The last two exhaustive enumerations take longer. The scripts use only the standard library. The audit generates a temporary Lean input, checks the declarations, inspects axiom dependencies and runs examples. The proof is independent of every Python computation.

## Map of the proof

All names are in LF. Import Callan for the entire project. The entry points for the two statements are LinFu.lean (conjecture42, six_statistics) and the companion forward_inverse, backward_inverse. Both equalities quantify over all n and all target tuples. Four fields k,x,z,t are in the order of the conjecture. Six adds u,h. At n=0 the scores are zero.

* Parts, Ops, Prod, Deriv, Local, Comm, Tail, Front, Growth prove weighted block identities and the common transfer. In particular J allows a smaller first letter, T requires clearing the remaining alphabet. K is their difference. An extra variable d allows a fixed trailing maximum. Tail.R 0 is z times the empty series. The q row indexed by i tracks k=i+1. The v row at i sums k>i with a factor z.
* Finite, Pool, Pattern, Weights, Real, Perm implement distinct permutation enumeration, the forbidden adjacent ascent followed by two witnesses, and cut at the least letter. There is no oracle for avoiders.
* Fork, InvPool, Branch, Marks, Joint prove completeness and uniqueness of inversion generation, both record updates, weighted fork counts, and equality of all table entries. checkAt i b scans with b previous occurrences of i. The alphabet temporarily uses positive shifted entries.
* Extract, Stats, Counts separate individual coefficients by dilation and consecutive thresholds. Decode proves the zero-based formulation, including the identity between repetitions and missing labels. In LinFu, perms_ok and inv_ok give exact domain specifications, mex_spec characterizes the least missing value. forward and backward rank in the order of pool and ipool. They are executable and intended on valid inputs only.
* History, Move, Callan establish the identical six scores on growth histories of Callan trees for positive sizes. The empty history starts at one edge. Codes are read newest first, two natural numbers per step. The pair (0,0) attaches a leaf, otherwise (i,j) wraps k-i+1 consecutive children beginning at position i-j+1 from the left (positions start at one). The tree model in Lean is the growth code, with all codes and multiplicities generated internally. The geometric interpretation by contraction is explained in the paper.

## Independent experiments

probe5915.py enumerates the two ambient spaces and checks pattern avoidance directly. growth5915.py checks the six-coordinate transition law against inversion sequences. blocks.py supplies a second bijection via local matches of trailing blocks, with actual ordered labelled trees and history reversal. This variant can produce different pairs from the formally verified global rank map. The Python examples use tuples and require no network access. No efficient runtime is claimed for either bijection.

Sources and complete proof are in the accompanying IsItSolved paper. The primary source for the open problem is Beaton and Britt, arXiv:2612.16039, Conjecture 1.4.
