import Frankl78.PivotNine77V54
import Frankl78.Nine77V54
import Frankl78.PivotEight77V54
import Frankl78.PivotSixSeven77V54
import Frankl78.Boundary75V53
import Frankl78.TwelveBothV53

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000


theorem small_successors_v54 (R : Root F) (hk : R.k=38)
    (hd9 : 9≤R.d) (hj2 : R.j≤2) :
    ∀ p, Active F p → (impSuccV23 F p).card≤max 1 R.j := by
  have hn := root_ge_eleven_v51 R
  have he := root_n_identity R
  have hi := common_span_all_v53 R (by omega)
  have hh := root_nine_v49 R hd9
  intro p hp
  by_cases hspan : R.k≤freq F p+8
  · exact (root_local_succ_v51 R hp hspan).trans (le_max_left _ _)
  let U : Pivot52 F := ⟨R,p,hp⟩
  have hmin := R.zLeast p hp
  have hu : U.h=freq F p := upper_card F p
  have hz : R.h=freq F R.z := upper_card F R.z
  have hk' : U.base.k=38 := hk
  rw [source_common_eq_v23 hp]
  change U.j≤max 1 R.j
  by_contra! hj
  obtain ⟨t,ht⟩ := Pivot52.root_common_slack U (by omega)
  have hg := Pivot52.root_g_ge_five U
  have ht2 := Pivot52.root_slack_two U t (by omega) ht
  have ht4 : 4≤U.j → 4≤t := fun h=>Pivot52.root_slack_four_v16 U t h ht
  have hd := Pivot52.root_n_identity U
  by_cases h8 : U.d=8
  · exact Pivot52.root_no_eight_77_v54 U hk' (by omega) h8 (by omega) (by omega)
  by_cases h7 : U.d≤7
  · exact Pivot52.root_six_seven_77_v54 U hk' (by omega) (by omega) (by omega)
  have h9 : U.d=9 := by omega
  by_cases h29 : U.h=29
  · exact Pivot52.root_no_nine_77_v54 U hk' h9 (by omega) h29
  have hpeq : freq F p=freq F R.z := by omega
  let Q : Root F := {R with z:=p,zActive:=hp,zLeast:=fun x hx=>hpeq.le.trans (R.zLeast x hx)}
  have hdq : Q.d=9 := h9
  have hjq : 2≤Q.j := show 2≤U.j by omega
  have hhq : Q.h=28 := show U.h=28 by omega
  exact root_no_nine_77_v54 Q hk hdq hjq (by omega)

theorem root_thirteen_succ_77_v54 (R : Root F) (hk : R.k=38)
    (hd : R.d=10) (hj : R.j=2) :
    ∀ p, Active F p → (impSuccV23 F p).card≤2 := by
  have h := small_successors_v54 R hk (by omega) (by omega)
  simpa [hj] using h

theorem root_small_77_v54 (R : Root F) (hk : R.k=38)
    (hd9 : 9≤R.d) (hj1 : R.j≤1) : False := by
  have hn := root_ge_eleven_v51 R
  have he := root_n_identity R
  have hi := common_span_all_v53 R (by omega)
  have hh := root_nine_v49 R hd9
  have hs := small_successors_v54 R hk hd9 (by omega)
  rw [max_eq_left hj1] at hs
  by_cases h12 : (activeGround F).card=12
  · exact root_twelve_trim_v53 R h12 (Or.inr hk) hi (by omega) hs
  have h11 : (activeGround F).card=11 := by omega
  by_cases hj : R.j=0
  · exact root_eleven_zero_v53 R h11 (Or.inr hk) hi hj (fun _ hp=>source_loss_v53 R hs hp)
  exact root_eleven_trim_v53 R h11 (Or.inr hk) hi (by omega) (fun _ hp=>source_loss_v53 R hs hp)

#print axioms root_small_77_v54
#print axioms root_thirteen_succ_77_v54
end Frankl78
