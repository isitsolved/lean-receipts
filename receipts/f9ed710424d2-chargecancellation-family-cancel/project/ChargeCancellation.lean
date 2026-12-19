import math.AnomalyTraces

namespace ChargeCancellation
open Theory.Charges Theory.AnomalyTraces

/-- Vanishing of the diagonal trace tests fixes the two remaining charges. -/
theorem family_cancel (qu qe : ℝ) :
    Cancel (family qu qe) ↔ qu = 2 / 3 ∧ qe = -1 :=
  Theory.AnomalyTraces.family_cancel qu qe

/-- With an additional right-handed neutrino the four coefficients vanish on a line. -/
theorem extra_singlet (qu qe : ℝ) :
    Consistent (familyWithNeutrino qu qe) ↔ 3 * qu + qe = 1 :=
  Theory.Charges.charges_with_right_handed_neutrino qu qe

end ChargeCancellation

#print axioms ChargeCancellation.family_cancel
#print axioms ChargeCancellation.extra_singlet
