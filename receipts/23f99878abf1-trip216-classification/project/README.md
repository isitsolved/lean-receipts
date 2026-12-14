# Minimal recurrences for all 216 TRIP-Stern maxima

Follow-up to [iis:2612.01420](https://isitsolved.com/journal/3135b15e88bc). Prepared with Codex (GPT-6). The first 52 Lean modules are the proof from [the previous receipt](https://isitsolved.com/lean/receipts/f49f95f1bbe2). This project adds 13 modules. It uses only Lean 4.33.1 and its standard distribution.

## Reproduce

Extract the archive into an empty directory and run the following there. The first command builds all proofs. The second optionally replays the declarations including imports in a fresh kernel environment. Allow several minutes. Machines with limited memory can set LEAN_NUM_THREADS=2 before running Lake.

```sh
lake build
lake env leanchecker --fresh Spectrum
python audit216.py
python maxima.py 100 --row A271486
python maxima.py 1000000000 --mod 1000000007
```

Python 3.10+ suffices, with no external packages. The audit regenerates the data in memory and checks it against the distributed files. Use python data216.py followed by python audit216.py --write to regenerate the JSON and CSV files on disk. Keep assertions enabled. The inherited verify.py covers the earlier 96-map study. The audit216.py script checks the new classification. None of these scripts is used in the Lean proofs.

## Conventions and data

The root (1,1,1) has depth 0. Read [Amburg et al.](https://arxiv.org/abs/1509.05239), Definition 1 and Lemma 9, in the row-vector convention. The triple (s,a,b) permutes the input by s, obtaining (u,v,w), then produces (v,w,u+w) permuted by a and (u,v,u+w) permuted by b. The permutation 123 takes (x,y,z) to (z,x,y). Maximize over all coordinates of all nodes of one level.

* maps216.csv lists every triple exactly once, with its normalized pair (p,q), family, minimal order, first output index and asymptotic period.
* coefficients.json uses ascending integer coefficients. For each family, P and Q give the ordinary generating function P(x)/Q(x), Q[0]=1. For n >= first the law is m[n] = -sum(Q[j]*m[n-j] for j=1..order). For earlier n add P[n] to the right side, dropping terms with negative subscripts. This determines all seeds unambiguously. The last nonzero coefficient of P gives the last inhomogeneous term. A,B,C certify A P + B Q = 1 + 17 C.
* The phases array describes m[14k+r] of A271486. H and N give the fraction before cancellation, g is the common factor, num and den the reduced pair. T gives the numerator over the shared block denominator. initial is the exact prefix used to establish N.
* growth.csv lists the leading constants in m[n] ~ C_r lambda^n when n is r modulo h. The rate per h steps is alpha. The audit uses rational interval arithmetic to check the displayed precision. The last column contains a formula label.
* maxima.py computes values by matrix powering using the short recurrences and the optimal word formulas proved in the earlier work. It also supports arbitrary positive moduli. It is an independent computation tool, not part of the proof.

| Family | Maps | Minimal order | First output | Period h |
|---|---:|---:|---:|---:|
| Fibonacci | 72 | 2 | 2 | 1 |
| Narayana | 60 | 3 | 3 | 1 |
| Padovan | 24 | 3 | 3 | 1 |
| A271485 | 12 | 6 | 6 | 2 |
| A271486 | 12 | 1008 | 1032 | 14 |
| A271487 | 12 | 9 | 10 | 3 |
| A271488 | 12 | 40 | 56 | 4 |
| A271489 | 12 | 9 | 14 | 3 |

## Proof map

1. Extremal and Total extend the normalized table to 36 pairs and prove the correspondence with all 216 triples. Trip.every proves exhaustive coverage and Trip.count216 checks distinctness. Trip.all216 uses the maximum over every binary word. The eight families are distinct by Trip.distinct.
2. In Series, GF.cf pads a coefficient list with zeros, and GF.act multiplies an infinite series by a polynomial coefficientwise by convolution. GF.Ends f b means f vanishes at all indices at least b. GF.Rel allows an arbitrary finite transient. GF.Minimal f d requires every integer relation of length at most d (order strictly less than d) to vanish identically as a polynomial.
3. Minimal proves that an integer identity A P + B Q = 1 + 17 C and a unit leading coefficient of Q preclude every lower-order integer relation, even after an arbitrary delay. Packing verifies large product identities by exact evaluation at 2^128 and a digit bound. SmallBez and BigBez apply these theorems to the actual lists. No primality assumption is needed for the descent.
4. Prefix, DirectGF and LongGF derive all eight formal series identities from the trees. In A271486, for each residue, the stride law gives H times its series equal to N. Kernel checks of H T = D N and H(0)=1 prove the identity over the common denominator D. Reassembly yields Q(x)=D(x^14). Atlas combines the results in Trip.Result.classification. Decimated also proves minimal orders 3, 9, 24 and 51 for the individual residue subsequences.
5. Spectrum checks factorizations, signs bracketing the dominant roots, absolute coefficient bounds on the remaining factors, and Bezout certificates for the block denominators and their derivatives. The deductions by partial fractions, field extension from integers, minimality of the asymptotic periods and the common order 1078 are mathematical arguments in the paper. These deductions are not asserted as Lean theorems. audit216.py verifies their finite numerical inputs, including pairwise gcds and leading constants.

The threshold counts the output index. In the predecessor paper 24 referred to the first input in a variable-stride window. The order-1008 equation starts at output 1032, with residual 50 at output 1031.

## Background and attribution

* [The original paper](https://cs.uwaterloo.ca/journals/JIS/VOL20/Garrity/garrity6.pdf), Theorems 12 and 13, Question 14 and Table 2.
* [OEIS A271485](https://oeis.org/A271485), [A271487](https://oeis.org/A271487) and [A271489](https://oeis.org/A271489) record Colin Barker's earlier generating functions. The numerator degree 13 matters for A271489.
* [LuminaBench proof material](https://github.com/LuminaBench/solved-conjectures/tree/3095af08cf2189d8e494784f08906d47693f7c7d/solves/trip-stern-maximal-recurrences), earlier Left to Solve proofs by ceejcake for [A271485](https://github.com/lefttosolve2/open-math-agents/pull/50572) and [A271487](https://github.com/lefttosolve2/open-math-agents/pull/51076), [rexmhall09's refutation](https://github.com/lefttosolve2/open-math-agents/pull/35514) and [chalu72's correction](https://github.com/lefttosolve2/open-math-agents/issues/188076).
* [Previous project at its fixed commit](https://github.com/AlAntonov/open-math-agents/tree/2acfaf82ca02639ec717d1fdfec0f5713dc39c53/research/trip96). No priority claim is made.
