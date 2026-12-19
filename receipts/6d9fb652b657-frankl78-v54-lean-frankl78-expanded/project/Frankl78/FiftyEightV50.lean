import Frankl78.OrdinaryTightV50
import Frankl78.Boundary57V49
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem root_k_ge_29_v50 (R : Root F) : 29≤R.k := by
  have hl := root_k_ge_28_v49 R
  by_contra! h
  obtain ⟨hn,_,_,hh⟩ := root57_parameters_v49 R (by omega)
  have := (ordinary_tight_v50 R (by omega)).2 hn
  omega

theorem exclude57_v50 : Exclude57 α := by
  intro F R hk _
  have := root_k_ge_29_v50 R
  omega

theorem target58_v50 : Target58 α := target58_iff_v49.mpr exclude57_v50

theorem frankl_at_most_58_v50 (hu : UC F) (hne : HasNonemptyMember F) (hc : F.card≤58) :
    HalfPoint F := target58_v50 F hu hne hc
#print axioms frankl_at_most_58_v50
end Frankl78
