# A sharp order-40 recurrence for the TRIP-Stern maxima A271488

Run `lake build` in this directory using Elan. The only dependency is the pinned Lean 4.33.1 standard distribution. No network access is needed once the toolchain is installed. No external solver or generated oracle is trusted.

Start with (1,1,1) at level 0. Take both (b,a+c,c) and (a,b,a+c) from every (a,b,c). Write m(n) for the largest coordinate anywhere at level n.

**Trip.A488.recTail** in A488.lean proves for every n >= 56

    m(n) + 15 m(n-16) + 4 m(n-36) = 4 m(n-4) + 15 m(n-24) + m(n-40).

**Trip.A488.exception55** proves that the identity fails at 55. The threshold is sharp. No minimal-order claim is needed. **Trip.mirror488** and **Trip.full_max** transfer the result to the second representative and the six coordinate changes for each.

## How to inspect the proof

* Frontier.lean defines the unpruned binary tree, its coordinates and the actual maximum M. Bellman.lean turns this into a two-variable optimization. On triples (x,x,y), 10 dominates 01. The transitions can be taken as B(x,y)=(x,x+y) at cost 1 and A(x,y)=(x+y,y) at cost 2.
* Blocks.lean proves that at least one optimal word has blocks D=BA, X=BBA, E=BBBA in chronological order followed by 2, 3 or 4 copies of B. The cone y <= x <= 2y is invariant at block boundaries. The bounded prefix analysis is exhaustive.
* Reduce.lean and Normal.lean remove E and groups of four D's. The identity X=I+Q with Q nonnegative and Q^2=2X propagates the comparisons across arbitrary runs of X. The remaining candidates have at most three D's.
* Balance.lean and Opt.lean prove the optimal spacing by exchanging one X across a D. Trip.A488.shape gives seven explicit subsequences from n=16. With i nonnegative and suffix BB understood, the words are X^i, D X^i, D X^i D X^i, D X^i D X^(i+1), D X^i D X^i D X^i, D X^i D X^(i+1) D X^i, D X^i D X^(i+1) D X^(i+1). Only use a word at the level given by its total cost.
* Poly.lean expresses X^k using two coefficients. Seven polynomial identities and a residue split in A488.lean prove the recurrence. The separate calculation at 55 uses m(15)=209.

## Sources and scope

[Amburg et al., Question 14 and Table 2](https://arxiv.org/abs/1509.05239) and [OEIS A271488](https://oeis.org/A271488). The fourth positive index is 5 from the tree. The 6 printed in the table is inconsistent with that definition. This is the (e,(23),e) row and its equivalents. [Left to Solve proposal](https://github.com/lefttosolve2/open-math-agents/pull/281346) and [prior IsItSolved audit](https://isitsolved.com/journal/1b8ce854436e). Prepared with Codex (GPT-6).
