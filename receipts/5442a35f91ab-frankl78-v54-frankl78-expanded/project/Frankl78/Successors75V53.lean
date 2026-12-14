import Frankl78.ElevenMatchingV51
import Frankl78.PivotSixSeven75V53
import Frankl78.PivotEight75V53
import Frankl78.TrimEndV53
import Frankl78.SinkLossV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2500000

theorem root_succ_eleven_75_v53 (R : Root F) (hk : R.k=37)
    (hn : (activeGround F).card=11) (hh : 26≤R.h) :
    ∀ p, Active F p → (impSuccV23 F p).card≤1 := by
  intro p hp
  by_cases hspan : R.k≤freq F p+8
  · exact root_local_succ_v51 R hp hspan
  let U : Pivot52 F := ⟨R,p,hp⟩
  have hmin := R.zLeast p hp
  have hu : U.h=freq F p := upper_card F p
  have hz : R.h=freq F R.z := upper_card F R.z
  have hk' : U.base.k=37 := hk
  rw [source_common_eq_v23 hp]
  change U.j≤1
  by_contra! hj
  obtain ⟨t,ht⟩ := Pivot52.root_common_slack U (by omega)
  have hg := Pivot52.root_g_ge_five U
  have ht2 := Pivot52.root_slack_two U t hj ht
  have ht4 : 4≤U.j → 4≤t := fun h=>Pivot52.root_slack_four_v16 U t h ht
  have hd := Pivot52.root_n_identity U
  by_cases h8 : U.d=8
  · exact Pivot52.root_no_eight_75_v53 U hk' (by omega) h8 hj (by omega)
  exact Pivot52.root_six_seven_75_v53 U hk' (by omega) (by omega) (by omega)

theorem root_eleven_75_v53 (R : Root F) (hk : R.k=37)
    (hn : (activeGround F).card=11) (hh : 26≤R.h) (hj : R.j=1) : False := by
  by_cases hspan : R.k≤R.h+8
  · exact root_eleven_matching_v51 R hn hspan
  exact root_eleven_trim_v53 R hn (Or.inl hk) (by omega) hj
    (fun _ hp=>source_loss_v53 R (root_succ_eleven_75_v53 R hk hn hh) hp)
#print axioms root_eleven_75_v53
end Frankl78
