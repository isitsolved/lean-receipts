import Frankl78.LocalSourceV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

/-- A source with frequency gap nine is itself a least point. Recentring
the root there reduces a fork on eleven active points to dimension seven
or eight. Smaller frequency gaps use the local projection argument. -/
theorem root_succ_gap9_v51 (R : Root F) (hk : R.k=35)
    (hn : (activeGround F).card=11) (hh : R.h=26) :
    ∀ p, Active F p → (impSuccV23 F p).card ≤ 1 := by
  intro p hp
  by_cases hspan : R.k≤freq F p+8
  · exact root_local_succ_v51 R hp hspan
  have hf := R.zLeast p hp
  have hh' : R.h=freq F R.z := upper_card F R.z
  have hpeq : freq F p=freq F R.z := by omega
  let U : Root F := {R with z:=p,zActive:=hp,zLeast:=fun x hx=>hpeq.le.trans (R.zLeast x hx)}
  have hu : U.h=26 := by
    change (upper F p).card=26
    rw [upper_card]
    omega
  have hku : U.k=35 := hk
  rw [source_common_eq_v23 hp]
  change U.j ≤ 1
  by_contra! hj
  obtain ⟨t,ht⟩ := root_common_slack U (by omega)
  have hg := root_g_ge_five U
  have h4 : 4≤U.j → 4≤t := fun h=>root_slack_four_v16 U t h ht
  have hdim := root_n_identity U
  by_cases h8 : U.d=8
  · exact root_no_eight_71_v51 U hku h8 hj
  exact root_six_seven_69_71_v51 U (Or.inr hku) (by omega) (by omega)

theorem root_unique_gap9_v51 (R : Root F) (hk : R.k=35)
    (hn : (activeGround F).card=11) (hh : R.h=26)
    {p v w : α} (hp : Active F p) (hv : ProperImpliesV23 F p v)
    (hw : ProperImpliesV23 F p w) : v=w := by
  have h := root_succ_gap9_v51 R hk hn hh p hp
  obtain ⟨T,hT,hpT⟩ := hp
  exact Finset.card_le_one.mp h v
    (mem_impSucc_v23.mpr ⟨mem_activeGround.mpr ⟨T,hT,hv.2 T hT hpT⟩,hv⟩) w
    (mem_impSucc_v23.mpr ⟨mem_activeGround.mpr ⟨T,hT,hw.2 T hT hpT⟩,hw⟩)

#print axioms root_succ_gap9_v51
#print axioms root_unique_gap9_v51
end Frankl78
