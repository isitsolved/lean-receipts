Ahmed Gaber's Conjecture 3.5 and restrictions on a counterexample

Gaber defines S_l(n) as the sum of the divisors d of n for which every
prime exponent of d is at least l. The divisor 1 qualifies. For every
integer l>=2 the conjecture asserts S_l(n) != 2n for all n>=1.
https://arxiv.org/html/2611.32068v1#S3

Results. There are no counterexamples through 10^14 for any l. At
arbitrary size an odd counterexample needs at least five distinct prime
divisors. Every counterexample needs at least three active primes, where
active means an exponent at least l. Further, 2^a p^l q^l is excluded
for all a and distinct odd primes p,q. The general problem remains open.

For an active p^(l+d), its contribution to S_l(n)/n is
    G(p,d) + p^(-l-d),    G(p,d) = sum_{j=0}^d p^(-j).
For an inactive p^a the contribution is p^(-a). Local factors multiply.
The active factor is strictly increasing in d, decreasing in l at fixed
d, decreasing in p, and strictly below p/(p-1). Its increase at
d -> d+1 equals p^(-l-d-1)(p^l-p+1)>0.

At most two active primes. With fewer than two the product is below 2.
Two active primes have product below 3, so a nontrivial inactive part
precludes equality. Two odd primes have product below 15/8. Write a
remaining candidate as 2^a q^b with both exponents active. Put
C=2^l-1 and T=2^(a+1). Then S_l(2^a)=T-C is odd and coprime to T,
and S_l(q^b) is 1 modulo q. Since their product must be T*q^b, one
must have T-C=q^b and S_l(q^b)=T. Consequently S_l(q^b)-q^b=C.
The left side is 1 when b=l and at least 1+q^l when b>l. Neither can
equal 2^l-1.

Odd numbers with up to four primes. An inactive prime would divide
the abundancy by at least 3, while even four distinct active odd primes
give a ratio strictly below (3/2)(5/4)(7/6)(11/10)<3. Thus take every
prime active. If the third prime r>=32, even allowing a fourth prime
r gives the upper bound (3/2)(5/4)(32/31)^2<2. Otherwise the first
three primes are at most 31. For each triple multiply its three limiting
factors by s/(s-1) for the next prime s. Only nine triples can exceed 2:
   (3,5,r), r=7,11,13,17,19,23,29, and (3,7,r), r=11,13.
This reduction covers three-prime candidates too.

Here is the finite certificate for unbounded exponents. Clip l and each
d to 5, with a top bucket meaning every value from 5 onward. For a
triple multiply the local endpoint bounds. With fixed d and l ranging
to infinity the lower limit is G(p,d). With d ranging to infinity the
upper limit is p/(p-1). The remaining endpoints are obtained by
monotonicity. Each resulting closed interval lies wholly above or below
2. Among the intervals below 2 the largest upper endpoint is
U=7408357892/3706003125. Hence an actual fourth prime s must satisfy
s < 2/(2-U), so s<=2031. The fourth prime can only increase the
abundancy, which eliminates triples already above 2.

For those four-prime supports, the Python checker first clips all five
parameters at 5. It refines only unresolved boxes, clipping at 8,12,18
in turn. After the successive cutoffs there are 4376,1148,9,0 boxes
still containing 2. The tests use exact rational numbers; unbounded
buckets are conservative closed intervals. A separate Lean checker
subdivides boxes in a different order and groups consecutive possible
fourth primes. Its split tree gives only the axis to divide; the checker
computes each rational bound afresh using natural-number arithmetic.
The public theorem Powerful.odd_support_certificate checks the triple
gap (also excluding s>=2032) and all nine trees. The finite arithmetic
uses native_decide and its printed axiom is Lean.ofReduceBool. The proof
that the interval bounds include every source integer is given above.
The Lean theorem is a certificate for this partial result.

Another unbounded family. Suppose n=2^a p^l q^l, p<q odd primes.
The preceding bounds dispose of inactive 2. For active 2 put P=p^l,
Q=q^l, C=2^l-1, T=2^(a+1). Equality would imply
    T(P+Q+1)=C(P+1)(Q+1).
Since P+Q+1 is odd, T is the exact power of two dividing (P+1)(Q+1).
For even l each factor is 2 modulo 8, giving T=4, impossible for
active a>=l. For odd l>=3 the odd-length alternating quotient shows
v2(p^l+1)=v2(p+1). Thus T<2pq using p+1<=4p/3 and q+1<=4q/3.
But T>=C(P+1)/2, giving q>(7/4)p^(l-1). Also Q divides
(T-C)(P+1), so q^(l-1)<2p(P+1)<(9/4)p^(l+1).
For all l>=3 this gives q<(3/2)p^2, a contradiction.

Bounded exhaustive search. Write n=cr with c the product of all its
active prime powers and r coprime to c with all exponents below l.
Then S_l(n)=S_l(c). For each c there is exactly one possible r, namely
S_l(c)/(2c). Check integrality, coprimality, the exponent condition and
n<=10^14. Three distinct active primes imply 30^l<=10^14, leaving
l=2,...,9. The numbers of cores examined including 1 are respectively
21663503, 198767, 21661, 5770, 2326, 1172, 689, 453. A second census
uses the unique form c=a^l times a product of distinct p^(l+r) with
1<=r<l. A prime in that product may also divide a. The censuses agree.
Small checks compare the prime-power algorithm with the literal sum
over admissible divisors through 256 and with Gaber's 12 and 144 examples.

A modification of the near-equality pure powers of 2 fixes an odd active
core m with S=S_l(m). For equality after multiplication by 2^a, a>=l,
one must have 2^(a+1)(S-m)=(2^l-1)S. As S-m must be odd when S is even,
the largest power of two dividing S fixes a uniquely. We tested every
pair of distinct odd primes <=199, each exponent l,...,l+19, for
l=2,...,16 (396000 odd cores per l), and every triple of distinct odd
primes <=43, exponents l,...,l+9, for l=2,...,12 (286000 per l).
None admits an active 2-completion. These searches overlap the bounded
search and impose no upper bound on a.

Reproduce the arbitrary-size odd-support result, Python 3 standard library:

    python powerful_odd_support.py

The finite searches and independent count run with:

    python powerful_perfect.py --bound 100000000000000
    python powerful_core_counts.py
    python powerful_completion.py

The Lean 4.10.0 project has no external dependencies. Run:

    lake build

For l=2 the restricted divisor sum was catalogued before this preprint.
https://oeis.org/A183097
