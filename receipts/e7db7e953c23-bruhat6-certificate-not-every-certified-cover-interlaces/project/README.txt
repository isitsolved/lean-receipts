Lascoux series on a six-letter Bruhat cover

Reproduce the counterexample with Python 3, standard library only:

    python bruhat6_certificate.py

Gao, Liu, Yang and Zhao, arXiv:2608.15100v1, Sections 2 and 6
https://arxiv.org/html/2608.15100v1

Their Conjecture 6.3 asks for real roots of every reduced numerator of
sum_{j>=0} (pi_w x^{j lambda})(1,...,1) t^j. Conjecture 6.4, attributed
to Alexandersson and Oğuz, asserts that for the staircase partition
the numerators interlace along every saturated strong Bruhat chain from
the identity to the longest permutation. Alexandersson's catalog already
records failure of 6.4 in S6. This is an independent explicit certificate
at that rank. We make no priority claim.
https://www.symmetricfunctions.com/realRootedOpenProblems.htm

Take lambda=(5,4,3,2,1,0), u=215643 and v=245613 in one-line notation.
Swapping positions 2 and 5 in u produces v. The lengths are 6 and 7.
A transposition raising length by one is a strong Bruhat cover. The
cover extends to a maximal saturated chain since the order is finite,
graded and has a bottom and top. Reduced words, in the paper's convention,
are (3,4,5,3,4,1) and (3,4,5,1,2,3,4).

The reduced numerator coefficient lists, starting with the constant, are
    P = [1,81,512,592,131,3]
    Q = [1,698,13492,44537,34836,6086,135].
The corresponding denominator exponents are 7 and 8. Both numerators
are positive at 1, so no denominator factor cancels.

Proof of the failure. Put r=-116/3. Then P(-39)=-1953080 and
P(r)=205903/3. Consequently P has a root less than r. In increasing
order at r,-38,-4,-1,-1/4,-1/16,0, the signs of Q are +,-,+,-,+,-,+.
There is one root in each of the six disjoint open intervals, exhausting
degree six. All roots of Q are greater than r. Degree-six roots must
bracket all five degree-five roots for interlacing, which is impossible.
Both individual polynomials pass the real-root test for Conjecture 6.3.

How the numerators are obtained. The isobaric divided difference is
pi_i f=(x_i f-x_{i+1} s_i f)/(x_i-x_{i+1}). The search computes Taylor
coefficients at x_i=1+i z. Pulling a final constant term back through a
word of length d needs only original coefficients through order d.
Each coefficient of z^h in the dilated monomial is a polynomial in j of
degree at most h, by the binomial theorem. Hence the specialization
has degree at most d as a function of j. Values at j=0,...,d therefore
determine it. The extra value at d+1 supplies a consistency check.

The standalone certificate instead evaluates each operator at ordinary
integer tuples. At a fixed j the specialization along that line has
degree at most 15j in z, by homogeneity. Interpolation from positive
integers gives its exact value at z=0. Multiplication of the resulting
series by (1-t)^(d+1) yields each displayed row. All divisions in the
operator evaluation are checked exact.

Lean 4.10.0 + Mathlib v4.10.0. With the toolchain available, run

    lake exe cache get
    lake build

Bruhat6.strong_cover_data verifies the permutations and the cover data.
Bruhat6.coefficient_transcripts checks both finite specialization tables
by kernel reduction of a third algorithm. It evaluates the same operators
at x_i=1+i*2^64 for 1<=i<=6. An integer polynomial there has its value at
all ones modulo 2^64. The sum of absolute monomial coefficients after d
operators is at most (15j+1)^d: each monomial of degree 15j expands into at
most 15j+1 signed terms at one step. The code checks that twice this bound
and twice the proposed value are below 2^64 at every sample, which makes
the residue unambiguous, including for signed intermediate expansions.
The general specialization, degree, and magnitude arguments in this
paragraph and the two preceding paragraphs are the mathematical bridge
from the Lean transcript to the source definitions.

Bruhat6.not_every_certified_cover_interlaces negates the universal
degree-five/six interlacing claim on these certified six-letter covers.
It uses Bruhat6.numerators_do_not_interlace over the real numbers. The
proof shows Q is positive on the entire half-line to the left of r and
P(r)>0 contradicts the sign forced by five alternating linear factors.
The final axiom list is propext, Classical.choice, Quot.sound. For the
local build, the manifest pointed at locally cached copies of the pinned
dependencies. The distributed manifest resolves those revisions from Git.

Partial result for Conjecture 6.3. It holds for every partition when the
permutation is a direct sum of permutations on at most three consecutive
letters. In fact, one may also use reversed consecutive blocks of any
length. On disjoint blocks the key specialization is a pointwise product.
Wagner's theorem (Theorem 4.1 in the paper) preserves nonpositive real
zeros of the numerator under such products. A reversed block gives a
Schur specialization, whose straight-shape numerator is known to have
nonpositive real roots by Brenti's criterion.
https://www.symmetricfunctions.com/realRootedTableaux.htm
https://doi.org/10.1090/memo/0413

Here is an explicit check of the remaining three-letter cases. A single
generator with gap A gives 1+Aj, and the identity gives 1. With two
adjacent generators, let A be the gap used first (the rightmost operator)
and B the other gap. Summing the second string lengths gives
    sum_{h=0}^{Aj}(1+Bj+h) = (1+Aj)(1+(B+A/2)j).
In the opposite orientation the lengths occur in reverse order. For
A=0 only 1+Bj remains. For A>=1 and B+A/2>=1 both linear factors have
numerators 1+(c-1)t with c>=1, so Wagner applies. The only other case
is A=1,B=0, giving binomial(j+2,2) and numerator 1. These cases exhaust
S3 together with its longest element. The block proof also covers
repeated parts and a nonzero final part.

Finite checks with Python 3 and SymPy:

    python lascoux_verify.py --n 4 --max-gap 5
    python lascoux_verify.py --n 5 --max-gap 2
    python lascoux_verify.py --n 6 --staircase
    python lascoux_verify.py --cover-neighborhood

All 5,184 S4 pairs and 9,720 S5 pairs in these boxes pass, as do all
720 S6 permutations at the staircase. Gaps are adjacent differences.
The final part is normalized to zero because a common shift multiplies
the key by a symmetric monomial with value one. The neighborhood uses
the two failing-interlacing endpoints and their left and right adjacent
swaps, giving 17 permutations. It uses all 243 gap vectors in {0,1,2}^5
and 15 one-coordinate replacements of a staircase gap by 3,8,21.
All 4,386 pairs pass. Exactly 17 pairs overlap the staircase test.
No counterexample to Conjecture 6.3 was found. The root test counts
distinct real roots of the square-free part in exact rational arithmetic.
