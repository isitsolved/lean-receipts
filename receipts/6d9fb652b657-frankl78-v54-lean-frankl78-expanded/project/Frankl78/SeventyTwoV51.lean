import Frankl78.Boundary71V51
import Frankl78.Low71V51
import Frankl78.Nine71V51
import Frankl78.SinkWideV51
import Frankl78.ElevenGapV51

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem root_no_71_v51 (R : Root F) (hk : R.k=35) : False := by
  have hn := root_ge_eleven_v51 R
  have hd := root_no_low_71_v51 R hn hk
  rcases root_71_v51 R hk with h|⟨h9,h26,h1,_⟩
  · omega
  by_cases hj : 2≤R.j
  · exact root_no_nine_71_v51 R hk h9 hj h26
  have he := root_n_identity R
  have h11 : (activeGround F).card=11 := by omega
  exact root_eleven_gap_v51 R h11 hk h26 (by omega) (root_pred_gap9_v51 R hk h11 h26)

theorem root_k_ge_36_v51 (R : Root F) : 36≤R.k := by
  have := root_k_ge_35_v51 R
  by_contra! h
  exact root_no_71_v51 R (by omega)

theorem frankl_at_most_72_v51 (hu : UC F) (hne : HasNonemptyMember F) (hc : F.card≤72) :
    HalfPoint F :=
  bounded_transfer_v50 72 (by decide) (fun _ R=>by have := root_k_ge_36_v51 R; omega) hu hne hc

#print axioms root_no_71_v51
#print axioms root_k_ge_36_v51
#print axioms frankl_at_most_72_v51
end Frankl78
