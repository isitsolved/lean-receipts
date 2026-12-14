import Frankl78.PivotSixSeven73V52
import Frankl78.PivotEight73V52
import Frankl78.ElevenTrimV51

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

/-- The critical frequency 27 can be handled away from the minimum. -/
theorem source27_v52 (R : Root F) (hk : R.k=36) (hn : (activeGround F).card=11)
    {p : α} (hp : Active F p) (h27 : freq F p=27) :
    (impSuccV23 F p).card≤1 := by
  let U : Pivot52 F := ⟨R,p,hp⟩
  have hh : U.h=27 := (upper_card F p).trans h27
  have hk' : U.base.k=36 := hk
  rw [source_common_eq_v23 hp]
  change U.j≤1
  by_contra! hj
  obtain ⟨t,ht⟩ := Pivot52.root_common_slack U (by omega)
  have hg := Pivot52.root_g_ge_five U
  have ht2 := Pivot52.root_slack_two U t hj ht
  have hd := Pivot52.root_n_identity U
  by_cases h8 : U.d=8
  · exact Pivot52.root_no_eight_73_v51 U hk' hh h8 hj hh.le
  exact Pivot52.root_six_seven_73_v51 U hk' hh (by omega) (by omega)

theorem root_eleven_73_v52 (R : Root F) (hk : R.k=36) (hn : (activeGround F).card=11)
    (hh : 26≤R.h ∧ R.h≤27) (hj : R.j=1) : False := by
  apply root_eleven_36_v51 R hn hk hh hj
  intro p hp
  by_cases hspan : R.k≤freq F p+8
  · exact root_local_succ_v51 R hp hspan
  by_cases h27 : freq F p=27
  · exact source27_v52 R hk hn hp h27
  have hf := R.zLeast p hp
  have hh' : R.h=freq F R.z := upper_card F R.z
  have hpeq : freq F p=freq F R.z := by omega
  let U : Root F := {R with z:=p,zActive:=hp,zLeast:=fun x hx=>hpeq.le.trans (R.zLeast x hx)}
  have hu : U.h=26 := (upper_card F p).trans (by omega)
  have hku : U.k=36 := hk
  rw [source_common_eq_v23 hp]
  change U.j ≤ 1
  by_contra! hj'
  obtain ⟨t,ht⟩ := root_common_slack U (by omega)
  have hg := root_g_ge_five U
  have h4 : 4≤U.j → 4≤t := fun h=>root_slack_four_v16 U t h ht
  have hd := root_n_identity U
  by_cases h8 : U.d=8
  · exact root_no_eight_73_v51 U hku h8 hj' (by omega)
  exact root_six_seven_73_v51 U hku (by omega) (by omega)

#print axioms source27_v52
#print axioms root_eleven_73_v52
end Frankl78
