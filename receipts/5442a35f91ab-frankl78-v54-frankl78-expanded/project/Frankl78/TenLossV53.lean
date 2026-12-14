import Frankl78.Nine75V53
import Frankl78.TenThreeV53
import Frankl78.GapNineSourceV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem ten_loss_given_v53 (R : Root F) (hk : R.k=37) (hd : R.d=10) (hj : R.j=2) (hh : R.h=28)
    (hp2 : ∀ p, Active F p → (impSuccV23 F p).card≤2) :
    let B := actualCrownV23 F
    let D := 481-crownRankSum F
    let S := 169-crownRankSum B
    2*D ≥ 9*S ∧ 9≤D ∧ 2≤S ∧ ((rootVarying F R.z)∈F → 2≤(B.filter (fun A=>A.card=11)).card) ∧
      ((B.filter (fun A=>A.card<11)).Nonempty → 14≤D) ∧ crownRankSum F≤481 ∧ crownRankSum B≤169 := by
  classical
  intro B D S
  let U := activeGround F
  let J := rootCommon F R.z
  let V := rootVarying F R.z
  let f := fun p=>R.k-freq F p
  have hn : U.card=13 := by have := root_n_identity R;unfold U;omega
  have hz : R.z∈U := mem_activeGround.mpr R.zActive
  have hz1 : (impSuccV23 F R.z).card=2 := by rw [source_common_eq_v23 R.zActive]; exact hj
  have hz2 : freq F R.z=28 := (upper_card F R.z).symm.trans hh
  have hlocal : ∀ p∈U,9*(impSuccV23 F p).card≤2*f p := by
    intro p hp
    have ha := mem_activeGround.mp hp
    unfold f
    by_cases hspan : R.k≤freq F p+8
    · have h1 := root_local_succ_v51 R ha hspan
      by_cases he : (impSuccV23 F p).Nonempty
      · obtain ⟨v,hv⟩ := he
        have hgap := root_imp_gap_v23 R ha (mem_impSucc_v23.mp hv).2
        have := root_cap R v
        omega
      rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty];omega
    have hpmin := R.zLeast p ha
    have h2 := hp2 p ha
    omega
  have hr : crownRankSum B=∑ x∈U,freq B x :=
    crown_incidence_identity (fun _ hx=>crown_member_ground (root_actual_crown_subset_v23 R hx))
  have hf : crownRankSum F=∑ x∈U,freq F x :=
    crown_incidence_identity (fun _ hx=>crown_member_ground hx)
  have hs := Finset.sum_congr (s₁:=U) rfl (fun _ hx=>root_crown_freq_v23 R hx)
  change (∑ p∈U,(freq B p+(impSuccV23 F p).card))=∑ _x∈U,U.card at hs
  rw [Finset.sum_add_distrib,←hr,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hn] at hs
  have he : (∑ p∈U,f p)+crownRankSum F=481 := by
    rw [hf,←Finset.sum_add_distrib]
    have hu : (∑ p∈U,(f p+freq F p))=∑ _p∈U,R.k :=
      Finset.sum_congr rfl (fun p _=>Nat.sub_add_cancel (root_cap R p))
    rw [hu,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hn,hk];decide
  have hsum := Finset.sum_le_sum hlocal
  rw [←Finset.mul_sum,←Finset.mul_sum] at hsum
  have hL := Finset.single_le_sum (f:=fun p=>(impSuccV23 F p).card) (fun _ _=>Nat.zero_le _) hz
  change (impSuccV23 F R.z).card ≤ ∑ p∈U,(impSuccV23 F p).card at hL
  have hde : D=∑ p∈U,f p := by unfold D;omega
  unfold S
  refine ⟨by omega,by omega,by omega,?_,?_,by omega,by omega⟩
  · intro hv
    have hvF : V∈F := hv
    have hsub : J.image (absenceV23 F)⊆B.filter (fun A=>A.card=11) := by
      intro A ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hxz,hxa,hxu⟩ := root_common_mem.mp hx
      have hxU := mem_activeGround.mpr hxa
      have hzx : ProperImpliesV23 F R.z x := by
        refine ⟨Ne.symm hxz,fun T ht hzT=>?_⟩
        have hu : T.erase R.z∈upper F R.z := Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨ht,hzT⟩,rfl⟩
        exact (Finset.mem_erase.mp (hxu _ hu)).2
      have hpred : impPredV23 F x={R.z} := by
        apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr (mem_impPred_v23.mpr ⟨hz,hzx⟩))
        intro y hy
        obtain ⟨hyU,hi⟩ := mem_impPred_v23.mp hy
        apply Finset.mem_singleton.mpr
        apply Classical.byContradiction;intro hyz
        by_cases hyJ : y∈J
        · have hm := (mem_impSucc_v23.mp (show y∈impSuccV23 F R.z by
            rw [source_common_eq_v23 R.zActive]; exact hyJ)).2
          exact local_no_path_v51 R (by omega) R.zActive hm hi
        have hyV : y∈V := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyz,hyU⟩,hyJ⟩
        exact (Finset.mem_sdiff.mp (hi.2 V hvF hyV)).2 hx
      have h2 : (missingV23 F x).card=2 := by simp [missingV23,hpred,hxz]
      have hq := Finset.card_sdiff_add_card_eq_card (missing_subset_ground_v23 hxU)
      have h11 : (absenceV23 F x).card=11 := by unfold absenceV23;unfold U at hn;omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨x,hxU,rfl⟩)),h11⟩
    have hc := Finset.card_le_card hsub
    have hi : Set.InjOn (absenceV23 F) (↑J : Set α) := by
      intro x hx y hy hxy
      exact root_absence_inj_v23 R (mem_activeGround.mpr (root_common_mem.mp hx).2.1)
        (mem_activeGround.mpr (root_common_mem.mp hy).2.1) hxy
    rw [Finset.card_image_of_injOn hi] at hc
    exact (show 2=J.card from hj.symm).le.trans hc
  · rintro ⟨A,hA⟩
    obtain ⟨hb,hlt⟩ := Finset.mem_filter.mp hA
    rcases Finset.mem_insert.mp hb with e|h
    · rw [e] at hlt;unfold U at hn;omega
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    have hc := Finset.card_sdiff_add_card_eq_card (missing_subset_ground_v23 hx)
    have hpred : ∃ y∈impPredV23 F x,y≠R.z := by
      apply Classical.byContradiction;intro hnot; push_neg at hnot
      have hc1 := Finset.card_le_card (show impPredV23 F x⊆{R.z} from fun y hy=>Finset.mem_singleton.mpr (hnot y hy))
      rw [Finset.card_singleton] at hc1
      have h2 : (missingV23 F x).card≤(impPredV23 F x).card+1 := Finset.card_insert_le _ _
      unfold absenceV23 at hlt
      unfold U at hn;omega
    obtain ⟨y,hy,hyz⟩ := hpred
    have hyU := (mem_impPred_v23.mp hy).1
    have hgap := root_imp_gap_v23 R (mem_activeGround.mp hyU) (mem_impPred_v23.mp hy).2
    have := root_cap R x
    have hsub : ({y,R.z}:Finset α)⊆U := Finset.insert_subset hyU (Finset.singleton_subset_iff.mpr hz)
    rw [hde]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f:=f) hsub (fun _ _ _=>Nat.zero_le _))
    rw [Finset.sum_pair hyz]
    unfold f;omega
#print axioms ten_loss_given_v53
theorem ten_loss_v53 (R : Root F) (hk : R.k=37) (hd : R.d=10) (hj : R.j=2) (hh : R.h=28) :
    let B := actualCrownV23 F
    let D := 481-crownRankSum F
    let S := 169-crownRankSum B
    2*D ≥ 9*S ∧ 9≤D ∧ 2≤S ∧ ((rootVarying F R.z)∈F → 2≤(B.filter (fun A=>A.card=11)).card) ∧
      ((B.filter (fun A=>A.card<11)).Nonempty → 14≤D) ∧ crownRankSum F≤481 ∧ crownRankSum B≤169 := by
  classical
  apply ten_loss_given_v53 R hk hd hj hh
  intro p ha
  have hN := root_n_identity R
  have hz2 : freq F R.z=28 := (upper_card F R.z).symm.trans hh
  by_cases hspan : R.k≤freq F p+8
  · exact (root_local_succ_v51 R ha hspan).trans (by decide)
  have hpmin := R.zLeast p ha
  have hpeq : freq F p=freq F R.z := by omega
  let P : Root F := {R with z:=p,zActive:=ha,zLeast:=fun x hx=>hpeq.le.trans (R.zLeast x hx)}
  have hu : P.h=28 := (upper_card F p).trans (by omega)
  have hku : P.k=37 := hk
  rw [source_common_eq_v23 ha]
  change P.j ≤ 2
  by_contra! h
  obtain ⟨t,ht⟩ := root_common_slack P (by omega)
  have hg := root_g_ge_five P
  have h4 : 4≤P.j → 4≤t := fun h=>root_slack_four_v16 P t h ht
  have he := root_n_identity P
  exact root_no_nine_75_v53 P hku (by omega) (by omega) (by omega)

#print axioms ten_loss_v53
end Frankl78
