import DecayConverse
import DecayRamseyUpper
import DecayScaling

namespace DecayClassification

/-- The sole remaining input is the existence of the regular provisional
graph families, independently of every irregular cap profile. -/
theorem classification_of_regular_models (models : RegularModels) : Classification := by
  intro a hadm
  constructor
  · intro ramsey
    by_contra no
    obtain ⟨γ,hγ,bad⟩ := scaled_counterexamples models a hadm.1 hadm.2.1 no
    exact remove_scale a hadm hγ bad ramsey
  · exact tail_implies_decay_ramsey a

#print axioms classification_of_regular_models
end DecayClassification
