import Frankl78.SeventyFourV52
import Frankl78.Boundary75V53
import Frankl78.TenTwoV53

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
theorem root_no_75_v53 (R : Root F) (hk : R.k=37) : False := by
  obtain ⟨hd,hj,hh,_⟩ := boundary75_v53 R hk
  exact root_ten_two_v53 R hk hd hj hh

theorem root_k_eq_38_v53 (R : Root F) : R.k=38 := by
  have := root_k_ge_37_v52 R
  have := R.kBound
  by_contra! h
  exact root_no_75_v53 R (by omega)

theorem frankl_at_most_76_v53 (hu : UC F) (hne : HasNonemptyMember F) (hc : F.card≤76) :
    HalfPoint F :=
  bounded_transfer_v50 76 (by decide) (fun _ R=>by have := root_k_eq_38_v53 R; omega) hu hne hc

#print axioms root_no_75_v53
#print axioms root_k_eq_38_v53
#print axioms frankl_at_most_76_v53
end Frankl78
