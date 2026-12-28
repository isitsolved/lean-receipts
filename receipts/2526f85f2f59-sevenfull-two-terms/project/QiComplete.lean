import QiGeneral
import QiUnique
import QiNinth
import QiStrict
import QiLocation

/-!
# The normalized remainder conjectures of Qi, Nos. 6–9

These modules cover the four questions in §12.7.1.6–9 of
F. Qi, Theory of Normalized Remainders in Taylor Series Expansions
(arXiv:2512.15797v4, p. 385).

* QiSix handles the explicit eighth-derivative obstruction at n = 0.
  QiGeneral uses the derivative recurrence of the arcsine quotient to
  show that for each n and all q ≥ 216(n+2)², a negative logarithmic
  derivative appears by order 32(n+2)²+4, even on a right neighborhood
  of zero. Its remainder R q d uses d = n+1.
* QiArc identifies the normalized arctangent remainder with a rational
  integral. It proves strict logarithmic concavity on (0,1), a unique
  inflection point beyond 1, and positivity of the derivative of the
  consecutive ratio on the positive axis.
* QiSine obtains the strict concavity of the consecutive arcsine ratio
  from a Stieltjes integral on the unit square, with a strictly negative
  second derivative everywhere on (-1,1).
* QiReal treats arbitrary real a > 0. The parameter of the transformed
  integral is m = 2a. For the original integral it locates the unique
  inflection within 54/a² of 1 + 1/(2a) for a ≥ 150.
-/

#print axioms QiSix.eighth_formula
#print axioms QiSix.negative_near
#print axioms QiGeneral.r_exact
#print axioms QiGeneral.arbitrary_truncation
#print axioms QiGeneral.not_LAM
#print axioms QiArc.A_exact
#print axioms QiArc.seventh_conjecture
#print axioms QiArc.arctan_inflection
#print axioms QiSine.B_exact
#print axioms QiSine.eighth_conjecture
#print axioms QiSine.eighth_deriv
#print axioms QiArc.ninth_deriv
#print axioms QiArc.ninth_conjecture
#print axioms QiReal.original_inflection
#print axioms QiReal.original_location

