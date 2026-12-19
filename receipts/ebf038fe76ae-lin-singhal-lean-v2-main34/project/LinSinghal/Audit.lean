import LinSinghal.Regression
/-!
# Axiom audit

Every declaration below should depend only on Lean's standard axioms `propext`,
`Classical.choice` and `Quot.sound`.  A short axiom list does not show that hypotheses are
satisfiable: version 1 passed this audit with vacuous hypotheses.  The model theorems
(`facts34`, …, `satisfiable`, `not_vacuous34`) address that separately.
-/
open LS
-- main theorems and their ingredients
#print axioms main34
#print axioms main33
#print axioms main42
#print axioms main52
#print axioms bound34
#print axioms bound33
#print axioms bound42
#print axioms bound52
#print axioms cert34
#print axioms cert33
#print axioms cert42
#print axioms cert52
#print axioms bridge34
#print axioms bridge33
#print axioms bridge42
#print axioms bridge52
#print axioms V42list_eq
#print axioms bound_of_cert
#print axioms bound_of_cert_mc
#print axioms chk_of_P
#print axioms extraV_ok
-- non-vacuity: monomial models of the corrected hypotheses
#print axioms facts_of_checks
#print axioms vfacts_of_checks
#print axioms M34_monomial_3
#print axioms facts34
#print axioms facts33
#print axioms facts42
#print axioms facts52
#print axioms vfacts52
#print axioms not_vacuous34
#print axioms satisfiable
#print axioms main34_extremal
