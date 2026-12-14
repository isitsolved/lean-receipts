import Frankl78.EightBoundaryV50
import Frankl78.SevenLastV50
import Frankl78.SevenBoundaryV50

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

/-- Four exhaustive branches on the 11 keys after the matching-crown cut. -/
def case63V50 (j d h g : ℕ) : Prop :=
    (j=4 ∧ d=6 ∧ h=18 ∧ (g=5 ∨ g=6)) ∨
    (j=3 ∧ d=7 ∧ 20≤h ∧ h≤21 ∧ h+g≤27) ∨
    (j=3 ∧ d=7 ∧ h=22 ∧ g=5) ∨
    ((j=2 ∨ j=3) ∧ d=8 ∧ h=22 ∧ g≤6 ∧ j+g≤8)

theorem cases_63_v50 : ∀ x∈remaining63V50,
    case63V50 x.1 x.2.1 x.2.2.1 x.2.2.2.1 := by
  unfold case63V50
  decide +kernel

theorem exclude63_v50 : Exclude63 α := by
  rintro F R hk ⟨_,t,_,hm⟩
  rcases cases_63_v50 _ hm with ⟨hj,hd,hh,hg⟩ | ⟨hj,hd,hl,hu,hg⟩ |
    ⟨hj,hd,hh,hg⟩ | ⟨hj,hd,hh,hg,ht⟩
  · exact root_no_four_63_v50 R hk hj hd hh hg
  · exact root_no_seven_63_v50 R hk hj hd hl hu hg
  · exact root_seven_last_v50 R hk hj hd hh hg
  · exact root_no_eight_63_v50 R hk hj hd hh hg ht

theorem root_k_ge_32_v50 (R : Root F) : 32≤R.k := by
  have h := root_k_ge_31_v50 R
  by_contra! h'
  exact exclude63_v50 F R (by omega) (root_63_v50 R (by omega))

theorem target64_v50 : Target64 α := target64_iff_v50.mpr exclude63_v50

/-- No restriction on the ground type or on the number of active points. -/
theorem frankl_at_most_64_v50 (hu : UC F) (hne : HasNonemptyMember F) (hc : F.card≤64) :
    HalfPoint F := target64_v50 F hu hne hc

#print axioms cases_63_v50
#print axioms exclude63_v50
#print axioms root_k_ge_32_v50
#print axioms target64_v50
#print axioms frankl_at_most_64_v50
end Frankl78
