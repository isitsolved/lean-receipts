# Recurrences for all 96 TRIP-Stern maps in Table 2

A Lean 4 proof of the classification requested in Question 14 of [Amburg et al.](https://arxiv.org/abs/1509.05239). Prepared with Codex (GPT-6). This project concerns row maxima from the root (1,1,1) at depth 0. No claim is made about minimal recurrence orders or priority over other solutions.

## Reproduce

Extract the archive into an empty directory and run `lake build` there. The project uses Lean 4.33.1 and its standard library only. Install the pinned toolchain first if working offline. Some modules contain long lists of finite certificates checked in the kernel. Allow several minutes. On small machines use `LEAN_NUM_THREADS=2 lake build` in a POSIX shell. No external program participates in the proof.

Run `python verify.py 1100 --seeds` with ordinary Python 3 to print initial data and independently check the identities by exact integer arithmetic. The script constructs all 16 normalized trees, checks the 96 distinct permutation triples and compares against exhaustive enumeration through depth 11. It then uses coordinatewise dominance. Its results are unnecessary for Lean. The included seeds.txt is sample output.

## Main statements

In Classification.lean, Trip.table records the 16 normalized pairs. Trip.cases96 expands each via the six changes of coordinates in Lemma 9. Trip.count96 checks cardinality without duplicates. Trip.allMaxima identifies the maximum of the original unpruned tree at every level and proves the family's law. Trip.distinct separates all eight sequences by depth 7. Trip.initial_ok provides the first eight values. The permutation action follows the row-vector convention of Definition 1. The root is depth 0 as in the table's numerical lists. For normalized (e,p,q), permute (b,c,a+c) by p and (a,b,a+c) by q.

In this table m[j] denotes the maximum at depth j. The pairs omit the leading identity.

| Family | Pairs | Relation |
|---|---|---|
| A271485 | (13,e), (123,12) | m[n]+m[n−6] = 2m[n−2]+m[n−4], n ≥ 6 |
| Narayana | (13,12) | m[n] = m[n−1]+m[n−3], n ≥ 3 |
| A271486 | (13,23), (23,12) | Four stride laws below |
| A271487 | (13,132), (132,12) | m[n] = 2m[n−3]+2m[n−6]+m[n−9], n ≥ 10 |
| A271488 | (23,e), (123,23) | m[n]+15m[n−16]+4m[n−36] = 4m[n−4]+15m[n−24]+m[n−40], n ≥ 56 |
| Padovan | (23,23), (23,132), (132,23), (132,132) | m[n] = m[n−2]+m[n−3], n ≥ 3 |
| Fibonacci | (123,e) | m[n] = m[n−1]+m[n−2], n ≥ 2 |
| A271489 | (123,132), (132,e) | m[n] = 2m[n−3]+m[n−6]+m[n−9], n ≥ 14 |

Take seeds at indices 0 through one before the first valid output. In particular A271488 begins 1,2,3,4,5,8,11 and Padovan begins 1,2,2,3,4,5. These consequences of the tree correct the conflicting numerical lists in [Table 2 of the preprint](https://arxiv.org/pdf/1509.05239#page=24). For A271489 the earlier bound n ≥ 9 fails at 10 and 13.

## A271486

Use n as the **first** index in a window. With d selected from n mod 14 and polynomial coefficients c[0],...,c[L] in ascending order, the rule for every n ≥ 24 is

    sum_{j=0}^L c[j] m[n + 14 d j] = 0.

The last coefficient is 1. Thus the equation solves for its last term. The stride preserves the residue. Start one subsequence for each n in [24,24+14d) with the appropriate residue, using its first L values as seeds. The earlier finite prefix is given by the tree. The verification script prints these seeds. Trip.A486.linear24 and Trip.A486.ok23 prove the threshold. In particular these are scalar linear recurrences with constant coefficients, one per indicated set of residues. Taking the product of the four polynomials in the corresponding shift operators also gives a single, higher-order annihilator.

| n mod 14 | d | stride | L |
|---|---:|---:|---:|
| 1,3,4,7,8,11,12 | 1 | 14 | 3 |
| 0,2,5,13 | 2 | 28 | 6 |
| 9,10 | 3 | 42 | 10 |
| 6 | 4 | 56 | 15 |

The coefficients in Vanish.lean are

```
d=1  [-1, 83, -103, 1]
d=2  [1, -6786, 698875, -1630320, 873555, -10526, 1]
d=3  [1, -554690, 4670581625, -899580189740, 40750445180830, -115231824967952, 77111595627990, -1744427137300, 9122534865, -1075630, 1]
d=4  [-1, 45340395, -31206308564585, 491374492463629775, -1820374623704262202885, 424960362395031948880703, -24035348694218191649869165, 99173896903448103909213395, -123967896161125054072036675, 46934961625181941396199345, -1287507892333648907894203, 8409244572176406911645, -1861487255151458935, 95260838967525, -109916335, 1]
```

A compact way to obtain them is to take the product of (T−u^a v^b w^c) over nonnegative a+b+c=d, where u,v,w are the roots of T^3−103T^2+83T−1. The kernel instead checks vanishing by integer arithmetic, with no spectral assumptions.

### A271486 proof map

1. Cone, Cert, Certificate, Root486 and Seed prove the exact prefix restriction. A frame tracks three initial paths of relative lengths 0,3,7. K=0100110011 and X=0011 in chronological order. Each continuation K, XK or XXK preserves a cone with four extreme rays. The linked lists certify dominance for every discarded branch for every frame in the cone. The 61-step comparison is a uniform induction step.
2. EndGame and Window0 through Window50 certify the final window of remaining lengths 43 to 60. Grammar.lean derives an exact characterization for all depths at least 53. Every comparison is with an admissible path. Word lists in the Lean code store the latest bit first.
3. Words and Algebra translate to products of A=01 X^2, Y=01 X^3 and B=01 X^4 of lengths 10,14,18. The resulting score is a symmetric bilinear pairing with endpoints of weights 0,3,7. The cost also includes 4 for the final 0100. In particular Y has rows (26,15,41), (36,21,56), (35,20,56).
4. Compare, Optimal, Rules, Few and Endpoints restrict the number and types of exceptional blocks for n ≥ 100. The cone generated by I,Y,Y^2−Y is stable under Y, so checking three inputs handles every possible intervening run. Edge and Stage settle the endpoints. Skew, Preference and Arranged compare the scores after moving a Y across a block or a pair of blocks. The corresponding skew forms have a second three-generator invariant cone.
5. Formula.lean gives the resulting 25 arithmetic progressions of optimal words. Their variable part has d occurrences of Y^k. Vanish, Ann and Linear use this homogeneity to prove the four recurrences for n ≥ 100. Early, Large and A486 cover the finite gaps and the counterexample. These calculations are also kernel-checked.

## A271488

On (x,x,y), the path 10 dominates 01. Bellman.lean reduces the optimization to two variables. Blocks, Reduce and Normal remove long runs and groups of four short blocks. Balance and Opt.lean show how to space the remaining blocks. Trip.A488.shape gives seven formulas for n ≥ 16. The polynomial identities in Poly.lean imply the stated equation from 56. A488.lean verifies the exception at 55. See the [earlier standalone Lean receipt](https://isitsolved.com/lean/receipts/eb129b35d14b).

## Other rows and related work

Frontier.lean verifies finite lists of actually reachable triples which dominate all other triples. Symbolic entries use triples of coefficients with a nonnegative shift. The shift for A271485 stores successive differences to accommodate the negative coefficient. In every case the kernel checks both attainment and the upper bound. Symmetry.lean verifies the five mirror pairs and the six coordinate changes.

* [Journal article](https://cs.uwaterloo.ca/journals/JIS/VOL20/Garrity/garrity6.pdf) and [earlier IsItSolved survey](https://isitsolved.com/journal/1b8ce854436e).
* [LuminaBench proof material on the three previously conjectured rows](https://github.com/LuminaBench/solved-conjectures/tree/3095af08cf2189d8e494784f08906d47693f7c7d/solves/trip-stern-maximal-recurrences).
* Earlier Left to Solve proofs by ceejcake for [A271485](https://github.com/lefttosolve2/open-math-agents/pull/50572) and [A271487](https://github.com/lefttosolve2/open-math-agents/pull/51076).
* The [A271489 refutation by rexmhall09](https://github.com/lefttosolve2/open-math-agents/pull/35514) concerns an incorrect starting index. See [chalu72's corrected proof](https://github.com/lefttosolve2/open-math-agents/issues/188076).
* [A271488 proposal and subsequent proof update](https://github.com/lefttosolve2/open-math-agents/pull/281346#issuecomment-7668078643).
