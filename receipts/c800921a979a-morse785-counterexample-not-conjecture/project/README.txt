A 5-adic counterexample to Gao–Gu Conjecture 4.13 at order 785

Let L_n be the sum over Dyck paths of length 2n, starting and ending at height zero, of the product of (2h+1)^2 over all rising steps from height h. These are the plane Morse link numbers. Gao and Gu, Arithmetic of weighted Catalan numbers, Journal of Number Theory 226 (2021), 213–242, arXiv:1908.03914, §4.3, Conjecture 4.13, restate a conjecture of Alexander Postnikov. They specify a 5-adic center α ending in ...111111120 in base five. For every integer n≥4 they predict v_5(L_n)=2 for even n and v_5(L_n)=3+v_5(n−α) for odd n.

Take n=785. The last six digits of α are 111120 in base five, so α≡3910 (mod 15625). Thus 785−α≡−3125 (mod 15625) has 5-adic valuation 5. The prediction is 8. Exact calculation from the path weights gives

L_785 ≡ 7812500 = 4·1953125 (mod 9765625).

Here 1953125=5^9 and 9765625=5^10, so the actual valuation is 9. The conclusion fails for an odd integer at least 4. This witness rules out every choice of the unprinted higher digits of α. It makes no assertion about valuation formulas centered at a different residue. The entire 4500-digit positive decimal integer is in L785.txt.

Independent verification. Run python morse785_verify.py in Python 3. It computes the complete integer without modular arithmetic, using the definition and discarding only heights too high to return to zero in the remaining steps. It checks Postnikov's small values through n=7. With W(t,h) denoting the weight of all nonnegative walks of length t ending at h, the last step gives W(t+1,h)=W(t,h−1)(2h−1)^2+W(t,h+1), with the first summand absent for h=0, and L_n=W(2n,0).

A second calculation works solely with Postnikov's continued fraction. A path reaching height 18 has rising weights divisible in product by 5^10, because the factors 5², 15², 25² and 35² occur. Hence deleting those paths preserves every coefficient modulo 5^10. Forbid height 18, start at height 17 with the fraction 1, and descend through h=16,...,0, replacing A/B by B/(B−(2h+1)^2 x A). The resulting numerator has degree 8 and the denominator degree 9. Coefficients in ascending powers of x, reduced modulo 9765625, are

A = [1,9759081,5491512,8047272,1686673,6020438,966589,687209,2726100]
B = [1,9759080,5498047,2614350,4790578,528460,7594024,3352610,3300600,171875].

The first nine coefficients of A/B are
[1,1,10,325,22150,2586250,2258525,1095500,4949150].
Modulo X^9 B(1/X), binary powering gives X^785 with coefficient vector
[8125000,7251375,4353575,3816355,7658875,922276,8699900,8218120,8986400].
The dot product of these two vectors is 7812500 modulo 9765625. Run python morse785_certificate.py to reproduce the rational function, reduction and dot product.

The same recurrence verifies all eligible n=4,...,784 satisfy the printed formula, making 785 its first failure. It also verifies that the length-nine blocks starting at 785 and 157035 coincide modulo 5^10. Their common entries are [7812500,9477275,5674875,6227275,9480375,1993525,3491500,1566650,7580125]. The order-nine monic recurrence propagates equality, so every n=785+156250k with integer k≥0 has the same residue and actual valuation 9. The predicted valuation stays 8 since the increment is a multiple of 5^6 and is even. At 19535 the residue is 4687500 and the actual valuation is 8. This also excludes that index from the record list predicted in Postnikov's discussion since the earlier index 785 has valuation 9. Postnikov named 785 as a prospective record, and described computation through 300; a predicted record index alone does not prescribe its observed value.

A 70-digit input from the predicted record family is n=(5^101+15)/4 =
9860761315262647567646607066034827870915080438862787559628486633300785.
The input is odd and exceeds 4. Its difference from 19535 is divisible by 156250, so L_n≡4687500=12·5^8 (mod 5^10) and its actual valuation is 8. The displayed 5-adic expansion with repeating ones represents 15/4, giving predicted valuation 104 because 4n−15=5^101. Even fixing only the six terminal digits printed in the paper would force a predicted valuation of at least 9. More generally, for every odd t≥7, (5^t+15)/4 is congruent to 19535 modulo 156250: write the difference as 5^7(5^(t−7)−1)/4, where t−7 is even. Thus actual valuations along these record candidates stay at 8 while the predicted valuations t+3 grow. Both supplied scripts independently check the 70-digit example using modular exponentiation; the direct transfer calculation uses the symmetric step weights (2h+1) on both crossings of an edge between h and h+1.

Sources. Gao and Gu: https://doi.org/10.1016/j.jnt.2021.03.007 and https://arxiv.org/pdf/1908.03914#page=26 . Postnikov, Counting Morse curves and links, Theorem 2.2 and §4: https://math.mit.edu/~apost/papers/morse-brief.pdf . The separate November 2026 counterexamples to Gao–Gu 4.12 concern the prime 2: https://arxiv.org/abs/2611.26953 . In the sources and follow-up searches checked for this report we did not locate an earlier disproof of the specified 5-adic formula. We make no priority claim.

Lean 4.10.0 and mathlib v4.10.0. Build with lake exe cache get and lake build. MorseBase.lean defines the unrestricted weighted walks, proves the compulsory rising-weight divisibility for their total weight, and proves the finite modular row agrees with the unrestricted recurrence below height 18. MorseCert.lean gives the intermediate vectors and a kernel-checked proof of every two-step transition. Morse785.not_conjecture refutes the valuation statement encoded with its printed center scaled by 4; Morse785.actual_valuation proves the exact 5-adic valuation at 785. The completed local build reported only propext and Quot.sound. The infinite progression, first-failure scan, 70-digit input, and identification of the link counts with plane Morse links are justified in the text, Python scripts, and cited source respectively.
