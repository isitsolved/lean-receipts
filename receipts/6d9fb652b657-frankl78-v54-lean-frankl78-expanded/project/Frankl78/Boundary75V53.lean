import Frankl78.Fourteen77V53
import Frankl78.Thirteen77V53
import Frankl78.Thirteen75V51
import Frankl78.HighRootsV53
import Frankl78.TenLossV53
import Frankl78.LowFourV52
import Frankl78.ElevenZeroV53
import Frankl78.TwelveTrim75V53
import Frankl78.MainV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

/-- The short-span case is now impossible on all supports. -/
theorem common_span_all_v53 (R : Root F) (hk : 37≤R.k) : R.h+9≤R.k := by
  have hn := root_ge_eleven_v51 R
  have he := root_n_identity R
  have hc := R.kBound
  by_contra! h
  have hs : R.k≤R.h+8 := by omega
  have hj : R.j≤1 := by
    by_contra! h2
    have := common_span_nine_v51 R h2
    omega
  by_cases h11 : (activeGround F).card=11
  · exact root_eleven_matching_v51 R h11 hs
  by_cases h12 : (activeGround F).card=12
  · exact root_twelve_all_v51 R h12 hs
  by_cases h13 : (activeGround F).card=13
  · by_cases h37 : R.k=37
    · exact root_thirteen_37_v51 R h13 hs h37
    exact root_thirteen_38_v53 R h13 hs (by omega)
  by_cases h14 : (activeGround F).card=14
  · exact root_fourteen_matching_v53 R h14 hs (by omega)
  have hd := root_nine_v49 R (by omega)
  have hh := root_h_bounds R
  have hj0 : R.j=0 := by
    by_contra! h1
    obtain ⟨t,ht⟩ := root_common_slack R (by omega)
    have := root_g_ge_five R
    omega
  exact root_high_ordinary_v53 R (by omega) (by omega) hk

theorem root_twelve_succ_75_v53 (R : Root F) (hk : R.k=37)
    (hn : (activeGround F).card=12) (hh : R.h=28) :
    ∀ p, Active F p → (impSuccV23 F p).card≤1 := by
  intro p hp
  by_cases hspan : R.k≤freq F p+8
  · exact root_local_succ_v51 R hp hspan
  have hz : freq F R.z=28 := (upper_card F R.z).symm.trans hh
  have hpmin := R.zLeast p hp
  have hpeq : freq F p=freq F R.z := by omega
  let P : Root F := {R with z:=p,zActive:=hp,zLeast:=fun x hx=>hpeq.le.trans (R.zLeast x hx)}
  have hu : P.h=28 := (upper_card F p).trans (by omega)
  have hku : P.k=37 := hk
  rw [source_common_eq_v23 hp]
  change P.j ≤ 1
  by_contra! h
  obtain ⟨t,ht⟩ := root_common_slack P (by omega)
  have hg := root_g_ge_five P
  have h4 : 4≤P.j → 4≤t := fun h=>root_slack_four_v16 P t h ht
  have he := root_n_identity P
  by_cases hd : P.d=8
  · exact root_no_eight_75_v53 P hku hd h hu.le
  exact root_no_nine_75_v53 P hku (by omega) h (by omega)

theorem boundary75_v53 (R : Root F) (hk : R.k=37) :
    R.d=10 ∧ R.j=2 ∧ R.h=28 ∧ (activeGround F).card=13 := by
  have hn := root_ge_eleven_v51 R
  have he := root_n_identity R
  have hlow := root_no_low_77_v52 R hn R.kBound
  have hhi := common_span_all_v53 R hk.ge
  by_cases h67 : R.d≤7
  · exact False.elim (root_six_seven_75_v53 R hk (by omega) (by omega))
  by_cases h8 : R.d=8
  · exact False.elim (root_no_eight_75_v53 R hk h8 (by omega) (by omega))
  have hh := root_nine_v49 R (by omega)
  by_cases h9 : R.d=9
  · by_cases hj : 2≤R.j
    · exact False.elim (root_no_nine_75_v53 R hk h9 hj (by omega))
    exact False.elim (root_eleven_75_v53 R hk (by omega) (by omega) (by omega))
  have hd10 : R.d=10 := by omega
  have h28 : R.h=28 := by omega
  have hj : 1≤R.j := by
    by_contra! h
    have h11 : (activeGround F).card=11 := by omega
    exact root_eleven_zero_v53 R h11 (Or.inl hk) hhi (by omega)
      (fun _ hp=>source_loss_v53 R (root_succ_eleven_75_v53 R hk h11 (by omega)) hp)
  obtain ⟨t,ht⟩ := root_common_slack R hj
  have hg := root_g_ge_five R
  have h4 : 4≤R.j → 4≤t := fun h=>root_slack_four_v16 R t h ht
  by_cases h1 : R.j=1
  · have h12 : (activeGround F).card=12 := by omega
    exact False.elim (root_twelve_trim_75_v53 R h12 hk hhi h1 (root_twelve_succ_75_v53 R hk h12 h28))
  by_cases h3 : R.j=3
  · exact False.elim (root_ten_three_v53 R (by omega) hd10 h3 (by omega))
  exact ⟨hd10,by omega,h28,by omega⟩

#print axioms common_span_all_v53
#print axioms boundary75_v53
end Frankl78
