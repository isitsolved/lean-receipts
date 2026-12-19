import Frankl78.Boundary73V52
import Frankl78.Low73V51
import Frankl78.Nine73V51

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem root_no_73_v52 (R : Root F) (hk : R.k=36) : False := by
  have hd := root_no_low_73_v51 R (root_ge_eleven_v51 R) hk.le
  rcases boundary73_v52 R hk with h|h|⟨h9,h26,h27,hj,_⟩
  · omega
  · omega
  exact root_no_nine_73_v51 R hk h9 hj ⟨h26,h27⟩

theorem root_k_ge_37_v52 (R : Root F) : 37≤R.k := by
  have := root_k_ge_36_v51 R
  by_contra! h
  exact root_no_73_v52 R (by omega)

theorem frankl_at_most_74_v52 (hu : UC F) (hne : HasNonemptyMember F) (hc : F.card≤74) :
    HalfPoint F :=
  bounded_transfer_v50 74 (by decide) (fun _ R=>by have := root_k_ge_37_v52 R; omega) hu hne hc

#print axioms root_no_73_v52
#print axioms root_k_ge_37_v52
#print axioms frankl_at_most_74_v52
end Frankl78
