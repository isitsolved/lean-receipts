import Frankl78.SeventyV51
import Frankl78.Eight71V51
import Frankl78.ThirteenMatchingV51

namespace Frankl78
open CrownDomain48
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem root_small_j_36_v51 (R : Root F) (hj : R.j≤1) (hn12 : 12≤(activeGround F).card) : 36≤R.k := by
  have hn := root_ge_eleven_v51 R
  have he := root_n_identity R
  have hk := root_k_ge_35_v51 R
  by_contra! hl
  have hh := root_nine_v49 R (by omega)
  by_cases h12 : (activeGround F).card=12
  · exact root_twelve_35_v51 R h12 (by omega) (by omega)
  by_cases hspan : R.k≤R.h+4
  · exact no_ordinary_low_k_v51 R (by omega) hspan
  exact root_thirteen_35_v51 R (by omega) (by omega) (by omega) (by omega)

def boundary71V51 (R : Root F) : Prop :=
  R.d≤5 ∨ (R.d=9 ∧ R.h=26 ∧ 1≤R.j ∧ R.j≤3)

theorem root_71_v51 (R : Root F) (hk : R.k=35) : boundary71V51 R := by
  have hn := root_ge_eleven_v51 R
  have he := root_n_identity R
  by_cases hd : R.d≤5
  · exact Or.inl hd
  by_cases h67 : R.d≤7
  · exact False.elim (root_six_seven_69_71_v51 R (by omega) (by omega) (by omega))
  by_cases h8 : R.d=8
  · exact False.elim (root_no_eight_71_v51 R hk h8 (by omega))
  have hh := root_nine_v49 R (by omega)
  have hj : 1≤R.j := by
    by_contra! h
    by_cases h11 : (activeGround F).card=11
    · exact root_eleven_matching_v51 R h11 (by omega)
    have := root_small_j_36_v51 R (by omega) (by omega)
    omega
  have h26 : R.h≤26 := by
    by_contra! h
    by_cases h11 : (activeGround F).card=11
    · exact root_eleven_matching_v51 R h11 (by omega)
    by_cases h1 : R.j≤1
    · have := root_small_j_36_v51 R h1 (by omega)
      omega
    have := common_span_nine_v51 R (by omega)
    omega
  obtain ⟨t,hs⟩ := root_common_slack R hj
  have := root_g_ge_five R
  have ht : 2≤R.j → 2≤t := fun h=>root_slack_two R t h hs
  exact Or.inr (by omega)

def crownKeysV51 : List Key := Rank50.remaining.filter (fun x=>36≤x.2.2.2.1)
theorem crown_keys_nodup_v51 : crownKeysV51.Nodup := Rank50.remaining_nodup.filter _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem crown_keys_count_v51 : crownKeysV51.length = 292 := by decide +kernel

def JointV51 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F),13≤(activeGround F).card → R.j≤1 → 2*R.d+8≤R.h →
    ∀ y∈rootVarying F R.z,(impSuccV23 F y).card=0 →
      (lower F R.z).card≤2*freq (lower F R.z) y → 2≤(crownJointV25 F R.z y).card →
      anchorKey R y ∈ crownKeysV51 → False


#print axioms root_71_v51
#print axioms crown_keys_count_v51
end Frankl78
