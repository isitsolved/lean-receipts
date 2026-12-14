import Frankl78.MainV51
import Frankl78.ThirteenAllV51
import Frankl78.High73RootsV51
import Frankl78.SuccessorsV52
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2400000

theorem boundary73_v52 (R : Root F) (hk : R.k=36) :
    (R.d=4 ∧ R.h=13 ∧ R.g=5) ∨ (R.d=5 ∧ R.h=16 ∧ R.g=5) ∨
    (R.d=9 ∧ 26≤R.h ∧ R.h≤27 ∧ 2≤R.j ∧ R.j≤3) := by
  have hn := root_ge_eleven_v51 R
  have he := root_n_identity R
  by_cases hd : R.d≤5
  · rcases root_low_73_v51 R hn hk hd with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_cases h67 : R.d≤7
  · exact False.elim (root_six_seven_73_v51 R hk (by omega) (by omega))
  by_cases h8 : R.d=8
  · have := common_span_nine_v51 R (by omega)
    exact False.elim (root_no_eight_73_v51 R hk h8 (by omega) (by omega))
  have hh := root_nine_v49 R (by omega)
  have hh' := root_h_bounds R
  have hgap : R.h≤27 := by
    by_contra! h
    have hj1 : R.j≤1 := by
      by_contra! hj
      have := common_span_nine_v51 R hj
      omega
    by_cases h11 : (activeGround F).card=11
    · exact root_eleven_matching_v51 R h11 (by omega)
    by_cases h12 : (activeGround F).card=12
    · exact root_twelve_all_v51 R h12 (by omega)
    by_cases h13 : (activeGround F).card=13
    · exact root_thirteen_36_v51 R h13 (by omega) hk
    have hj0 : R.j=0 := by
      by_contra! hj
      obtain ⟨t,hs⟩ := root_common_slack R (by omega)
      have := root_g_ge_five R
      omega
    exact root_high_ordinary_73_v51 R (by omega) (by omega) hk
  have hj : 2≤R.j := by
    by_contra! h
    exact root_eleven_73_v52 R hk (by omega) (by omega) (by omega)
  obtain ⟨t,hs⟩ := root_common_slack R (by omega)
  have hg := root_g_ge_five R
  have h4 : 4≤R.j → 4≤t := fun h=>root_slack_four_v16 R t h hs
  exact Or.inr (Or.inr (by omega))

#print axioms boundary73_v52
end Frankl78
