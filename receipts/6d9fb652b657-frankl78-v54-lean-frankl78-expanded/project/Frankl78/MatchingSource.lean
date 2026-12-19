import Frankl78.MatchingCrown
import Frankl78.FiveSlackCharge

/-! V23: multiple-target sources of Lemma 9.1. The final six-singleton
projection packet is not asserted as a theorem in this module. -/
namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem source_common_eq_v23 {F : Family α} {p : α} (hp : Active F p) :
    impSuccV23 F p=rootCommon F p := by
  classical
  ext q
  rw [mem_impSucc_v23,root_common_mem,mem_activeGround]
  constructor
  · rintro ⟨hq,h⟩
    refine ⟨Ne.symm h.1,hq,?_⟩
    intro T hT
    obtain ⟨B,hB,he⟩ := Finset.mem_image.mp hT
    obtain ⟨hBF,hBp⟩ := Finset.mem_filter.mp hB
    rw [←he]
    exact Finset.mem_erase.mpr ⟨Ne.symm h.1,h.2 B hBF hBp⟩
  · rintro ⟨hn,hq,h⟩
    refine ⟨hq,Ne.symm hn,?_⟩
    intro B hBF hBp
    have hT : B.erase p∈upper F p := Finset.mem_image.mpr
      ⟨B,Finset.mem_filter.mpr ⟨hBF,hBp⟩,rfl⟩
    exact Finset.mem_of_mem_erase (h _ hT)

/-- For an actual source cut, common coordinates are incomparable and every
selected threshold contains all the other targets. -/
theorem source_threshold_coatom_v23 {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+8) {p : α} (hp : Active F p)
    {Q : α→Finset α}
    (hQ : ∀ q∈rootCommon F p,Threshold (lower F p) q (Q q))
    {q i : α} (hq : q∈rootCommon F p) (hi : i∈rootCommon F p) (hne : i≠q) : i∈Q q := by
  classical
  apply Classical.byContradiction; intro hn
  have hp_i : ProperImpliesV23 F p i := (mem_impSucc_v23.mp
    ((source_common_eq_v23 hp).symm ▸ hi)).2
  have hi_q : ProperImpliesV23 F i q := by
    refine ⟨hne,?_⟩
    intro T hTF hiT
    by_cases hpT : p∈T
    · have h := (mem_impSucc_v23.mp ((source_common_eq_v23 hp).symm ▸ hq)).2
      exact h.2 T hTF hpT
    · apply Classical.byContradiction; intro hqT
      exact hn ((hQ q hq).2.2 T (Finset.mem_filter.mpr ⟨hTF,hpT⟩) hqT hiT)
  exact root_no_imp_path_v23 R hspan hp hp_i hi_q

theorem source_antichain_v23 {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+8) {p : α} (hp : Active F p)
    {Q : α→Finset α}
    (hQ : ∀ q∈rootCommon F p,Threshold (lower F p) q (Q q))
    {i q : α} (hi : i∈rootCommon F p) (hq : q∈rootCommon F p)
    (hsub : Q i⊆Q q) : i=q := by
  apply Classical.byContradiction; intro hn
  exact (hQ q hq).2.1 (hsub (source_threshold_coatom_v23 R hspan hp hQ hi hq (Ne.symm hn)))

/-- For at least three incomparable common coordinates, each direction has
at most one selected source; every other pair injects into an unselected
proper nonempty physical member. -/
theorem source_edge_charge_v23 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hj : 3≤J.card) (hQ : ∀ q∈J,Threshold A q (Q q))
    (hcoat : ∀ q∈J,∀ i∈J,i≠q→i∈Q q) {i : α} (hi : i∈J) :
    (physicalSources A i).card≤(properUnselected A J Q).card+1 := by
  classical
  let S := physicalSources A i
  let U := properUnselected A J Q
  let f := fun T : Finset α=>if (T∩J).Nonempty then T else insert i T
  have hmap : ∀ T∈S,f T∈insert (Q i) U := by
    intro T hT
    have hs := Finset.mem_filter.mp hT
    by_cases htrace : (T∩J).Nonempty
    · simp only [f,if_pos htrace]
      by_cases hsel : T∈selected J Q
      · obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hsel
        have hqi := selected_source_direction (hQ q hq) (he.symm ▸ hT)
        subst q
        exact Finset.mem_insert.mpr (Or.inl he.symm)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨hs.1,htrace,fun h=>hs.2.1 (h hi),hsel⟩))
    · simp only [f,if_neg htrace]
      have hno : ∀ q∈J,q∉T := fun q hq ht=>htrace ⟨q,Finset.mem_inter.mpr ⟨ht,hq⟩⟩
      have hsingle : ∀ q∈J,q∈insert i T→q=i := by
        intro q hq hqt
        rcases Finset.mem_insert.mp hqt with he|he
        · exact he
        · exact False.elim (hno q hq he)
      have hfull : ¬ J⊆insert i T := by
        intro h
        have hjsub : J⊆{i} := fun q hq=>Finset.mem_singleton.mpr (hsingle q hq (h hq))
        have hcard := Finset.card_le_card hjsub
        simp at hcard; omega
      have hunsel : insert i T∉selected J Q := by
        intro hsel
        obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hsel
        have hsub : J.erase q⊆{i} := by
          intro b hb
          have hb' := Finset.mem_erase.mp hb
          have hB : b∈Q q := hcoat q hq b hb'.2 hb'.1
          exact Finset.mem_singleton.mpr (hsingle b hb'.2 (he ▸ hB))
        have hc := Finset.card_le_card hsub
        have hec := Finset.card_erase_add_one hq
        simp at hc; omega
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨hs.2.2,⟨i,Finset.mem_inter.mpr ⟨by simp,hi⟩⟩,hfull,hunsel⟩))
  have hinv : ∀ T∈S,(f T).erase i=T := by
    intro T hT
    have hn := (Finset.mem_filter.mp hT).2.1
    by_cases ht : (T∩J).Nonempty <;> simp [f,ht,hn]
  have hinj : Set.InjOn f (↑S : Set (Finset α)) := by
    intro T hT B hB he
    exact (hinv T hT).symm.trans ((congrArg (fun Z : Finset α=>Z.erase i) he).trans (hinv B hB))
  have hc : S.card≤(insert (Q i) U).card := Finset.card_le_card_of_injOn f hmap hinj
  have hnot : Q i∉U := by
    intro h
    exact (Finset.mem_filter.mp h).2.2.2 (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  rw [Finset.card_insert_of_not_mem hnot] at hc
  exact hc

theorem source_budget_v23 {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+8) {p : α} (hp : Active F p)
    {Q : α→Finset α} (hQ : ∀ q∈rootCommon F p,Threshold (lower F p) q (Q q))
    (hj : 1≤(rootCommon F p).card) :
    ∃ t : ℕ,
      (upper F p).card+(rootCommon F p).card+
        (fullTrace (lower F p) (rootCommon F p)).card+t=R.k+1 ∧
      5≤(fullTrace (lower F p) (rootCommon F p)).card ∧
      (∀ i∈rootCommon F p,freq (properUnselected (lower F p) (rootCommon F p) Q) i≤t) ∧
      (rootCommon F p).card+t≤4 := by
  classical
  let J := rootCommon F p
  let G := fullTrace (lower F p) J
  let U := properUnselected (lower F p) J Q
  let h := (upper F p).card
  have hcommon : ∀ i∈J,i≠p ∧ ∀ T∈upper F p,i∈T := by
    intro i hi
    have h := root_common_mem.mp hi
    exact ⟨h.1,h.2.2⟩
  have hb : ∀ i∈J,h+J.card+G.card+freq U i≤R.k+1 := by
    intro i hi
    exact actual_common_trace_budget R.minimal.1 R.supportMinimal hp R.k R.size J hcommon Q hQ hi
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hj
  have hb0 := hb i hi
  have hD : lower F p∩upper F p⊆G := by
    intro B hB
    obtain ⟨hBA,hBH⟩ := Finset.mem_inter.mp hB
    exact Finset.mem_filter.mpr ⟨hBA,fun q hq=>(hcommon q hq).2 B hBH⟩
  have hG5 := le_trans (root_pairs R p hp) (Finset.card_le_card hD)
  have hmin := R.zLeast p hp
  have hcut : h=freq F p := upper_card F p
  have hzh : freq F R.z=R.h := (upper_card F R.z).symm
  let t := R.k+1-(h+J.card+G.card)
  refine ⟨t,?_,hG5,?_,?_⟩
  · change h+J.card+G.card+t=R.k+1; dsimp [t]; omega
  · intro q hq
    have h' := hb q hq
    change freq U q≤t; dsimp [t]; omega
  · change J.card+t≤4; dsimp [t]; omega

/-- A finite incidence sum bounds the number of proper unselected members. -/
theorem source_unselected_count_v23 {A : Family α} {J : Finset α} {Q : α→Finset α}
    {t : ℕ} (hbudget : ∀ i∈J,freq (properUnselected A J Q) i≤t) :
    (properUnselected A J Q).card≤J.card*t := by
  classical
  let U := properUnselected A J Q
  have hlow : U.card≤∑ B∈U,traceRankV17 J B := by
    calc
      U.card = ∑ _B∈U,(1:ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro B hB
        obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hB).2.1
        have hi' := Finset.mem_inter.mp hi
        exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi'.2,hi'.1⟩⟩
  rw [incidence_sum_v17] at hlow
  have hu : (∑ i∈J,freq U i)≤J.card*t := by
    calc
      _ ≤ ∑ _i∈J,t := Finset.sum_le_sum hbudget
      _ = _ := by simp [Nat.mul_comm]
  exact hlow.trans hu

theorem root_succ_card_le_two_v23 {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+8) {p : α} (hp : Active F p) : (impSuccV23 F p).card≤2 := by
  classical
  rw [source_common_eq_v23 hp]
  let J := rootCommon F p
  apply Classical.byContradiction; intro hn
  have hj : 3≤J.card := by unfold J; omega
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember p J
  obtain ⟨t,_,_,hb,ht⟩ := source_budget_v23 R hspan hp hQ (by omega)
  have hU := source_unselected_count_v23 hb
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<J.card)
  have hco : ∀ q∈J,∀ i∈J,i≠q→i∈Q q := fun q hq i hi hn=>
    source_threshold_coatom_v23 R hspan hp hQ hq hi hn
  have h5 := common_five_sources R.minimal R.supportMinimal R.k R.size
    (root_common_mem.mp hi).2.1 (root_common_mem.mp hi).1 (root_common_mem.mp hi).2.2
  have hedges := source_edge_charge_v23 hj hQ hco hi
  change J.card+t≤4 at ht
  change (properUnselected (lower F p) J Q).card≤J.card*t at hU
  have h4 : J.card≤4 := by omega
  interval_cases J.card <;> omega

/-- Exact residual geometry when a source really has two targets. -/
theorem root_two_target_width_v23 {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+8) {p q r : α} (hp : Active F p) (hqr : q≠r)
    (hq : ProperImpliesV23 F p q) (hr : ProperImpliesV23 F p r) :
    (rootCommon F p).card=2 ∧
    (upper F p).card+8=R.k ∧
    (fullTrace (lower F p) (rootCommon F p)).card=5 ∧
    5≤(oneSide (lower F p) q r).card+(oneSide (lower F p) r q).card ∧
    (oneSide (lower F p) q r).card+(oneSide (lower F p) r q).card≤6 := by
  classical
  let J := rootCommon F p
  have hqA : Active F q := by
    obtain ⟨T,hT,hpT⟩ := hp
    exact ⟨T,hT,hq.2 T hT hpT⟩
  have hrA : Active F r := by
    obtain ⟨T,hT,hpT⟩ := hp
    exact ⟨T,hT,hr.2 T hT hpT⟩
  have hqJ : q∈J := by
    unfold J; rw [←source_common_eq_v23 hp]
    exact mem_impSucc_v23.mpr ⟨mem_activeGround.mpr hqA,hq⟩
  have hrJ : r∈J := by
    unfold J; rw [←source_common_eq_v23 hp]
    exact mem_impSucc_v23.mpr ⟨mem_activeGround.mpr hrA,hr⟩
  have htwo : ({q,r} : Finset α)⊆J := by
    intro b hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl|rfl <;> assumption
  have h2 := Finset.card_le_card htwo
  simp [hqr] at h2
  have h3 := root_succ_card_le_two_v23 R hspan hp
  rw [source_common_eq_v23 hp] at h3
  have hj : J.card=2 := by change J.card≤2 at h3; omega
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember p J
  obtain ⟨t,ht,hg,hb,hjt⟩ := source_budget_v23 R hspan hp hQ (by change 1≤J.card; omega)
  have ha : ∀ i∈J,∀ j∈J,Q i⊆Q j→i=j := fun i hi j hj hh=>
    source_antichain_v23 R hspan hp hQ hi hj hh
  have hX := oneSide_width hQ ha hqJ hrJ t (hb q hqJ)
  have hY := oneSide_width hQ ha hrJ hqJ t (hb r hrJ)
  have h5 := common_five_sources R.minimal R.supportMinimal R.k R.size
    hqA (root_common_mem.mp hqJ).1 (root_common_mem.mp hqJ).2.2
  have hcount := pair_side_count (A:=lower F p) hqr
  have hhmin := R.zLeast p hp
  have hh : (upper F p).card=freq F p := upper_card F p
  have hzh : freq F R.z=R.h := (upper_card F R.z).symm
  dsimp only [J] at *
  refine ⟨hj,?_,?_,by omega,by omega⟩ <;> omega

#print axioms root_succ_card_le_two_v23
#print axioms root_two_target_width_v23
end Frankl78

namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- With exactly five singleton rows, the two-target source obstruction is
excluded by the same physical deletion packet as the shared sink. The six-row
case needs a further projection and is explicitly not included. -/
theorem root_two_target_five_impossible_v23 {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+8) {p q r : α} (hp : Active F p) (hqr : q≠r)
    (hq : ProperImpliesV23 F p q) (hr : ProperImpliesV23 F p r)
    (hfive : (oneSide (lower F p) q r).card+(oneSide (lower F p) r q).card=5) : False := by
  classical
  let J := rootCommon F p
  let X := sink10V23 F q r
  let Y := sink01V23 F q r
  let D := X∪Y
  let S := F\D
  let G := F.filter (fun T=>q∉T ∧ r∉T)
  let C := F.filter (fun T=>q∈T ∧ r∈T)
  obtain ⟨hj,hh,hg,_,_⟩ := root_two_target_width_v23 R hspan hp hqr hq hr
  have hqA : Active F q := by
    obtain ⟨T,hT,hpT⟩ := hp
    exact ⟨T,hT,hq.2 T hT hpT⟩
  have hrA : Active F r := by
    obtain ⟨T,hT,hpT⟩ := hp
    exact ⟨T,hT,hr.2 T hT hpT⟩
  have hqJ : q∈J := by
    unfold J; rw [←source_common_eq_v23 hp]
    exact mem_impSucc_v23.mpr ⟨mem_activeGround.mpr hqA,hq⟩
  have hrJ : r∈J := by
    unfold J; rw [←source_common_eq_v23 hp]
    exact mem_impSucc_v23.mpr ⟨mem_activeGround.mpr hrA,hr⟩
  have hJ : J=({q,r} : Finset α) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> assumption
    · simp [J,hqr,hj]
  have hXe : X=oneSide (lower F p) q r := by
    ext T
    simp only [X,sink10V23,oneSide,lower,Finset.mem_filter]
    constructor
    · rintro ⟨hTF,hqT,hrT⟩
      exact ⟨⟨hTF,fun h=>hrT (hr.2 T hTF h)⟩,hqT,hrT⟩
    · rintro ⟨⟨hTF,_⟩,hqT,hrT⟩
      exact ⟨hTF,hqT,hrT⟩
  have hYe : Y=oneSide (lower F p) r q := by
    ext T
    simp only [Y,sink01V23,oneSide,lower,Finset.mem_filter]
    constructor
    · rintro ⟨hTF,hrT,hqT⟩
      exact ⟨⟨hTF,fun h=>hqT (hq.2 T hTF h)⟩,hrT,hqT⟩
    · rintro ⟨⟨hTF,_⟩,hrT,hqT⟩
      exact ⟨hTF,hrT,hqT⟩
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro T hTX hTY
    exact (Finset.mem_filter.mp hTY).2.2 (Finset.mem_filter.mp hTX).2.1
  have hu : D.card=5 := by
    rw [Finset.card_union_of_disjoint hXY,hXe,hYe]
    exact hfive
  have hsub : D⊆F := by
    intro T hT
    rcases Finset.mem_union.mp hT with h|h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp h).1
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember p J
  have hqR := source_threshold_coatom_v23 R hspan hp hQ hrJ hqJ hqr
  have hrR := source_threshold_coatom_v23 R hspan hp hQ hqJ hrJ (Ne.symm hqr)
  have hXN : X.Nonempty := by
    rw [hXe]
    exact ⟨Q r,Finset.mem_filter.mpr ⟨(hQ r hrJ).1,hqR,(hQ r hrJ).2.1⟩⟩
  have hYN : Y.Nonempty := by
    rw [hYe]
    exact ⟨Q q,Finset.mem_filter.mpr ⟨(hQ q hqJ).1,hrR,(hQ q hqJ).2.1⟩⟩
  have hX : UC X := by
    intro A hA B hB
    obtain ⟨hAF,hAq,hAr⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBq,hBr⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hAq,hAr,hBr]⟩
  have hY : UC Y := by
    intro A hA B hB
    obtain ⟨hAF,hAr,hAq⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBr,hBq⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hAr,hAq,hBq]⟩
  have hGX : Absorbs G X := by
    intro A hA B hB
    obtain ⟨hAF,hAq,hAr⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBq,hBr⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hBq,hAr,hBr]⟩
  have hGY : Absorbs G Y := by
    intro A hA B hB
    obtain ⟨hAF,hAq,hAr⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBr,hBq⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hBr,hAq,hBq]⟩
  have hSiff : ∀ T,T∈S ↔ T∈F ∧ (q∈T↔r∈T) := by
    intro T
    simp only [S,D,X,Y,sink10V23,sink01V23,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter]
    tauto
  have hS : UC S := by
    intro A hA B hB
    obtain ⟨hAF,hAe⟩ := (hSiff A).mp hA
    obtain ⟨hBF,hBe⟩ := (hSiff B).mp hB
    refine (hSiff (A∪B)).mpr ⟨R.minimal.1.1 A hAF B hBF,?_⟩
    simp only [Finset.mem_union]; tauto
  have hGsub : G⊆S := by
    intro T hT
    obtain ⟨hTF,hnq,hnr⟩ := Finset.mem_filter.mp hT
    exact (hSiff T).mpr ⟨hTF,by tauto⟩
  have hop : ∀ x, OperandClass S (fun T=>T∈G ∧ x∈T) := by
    intro x A hA B hB hab
    obtain ⟨_,hnq,hnr⟩ := Finset.mem_filter.mp hab.1
    have hAF := ((hSiff A).mp hA).1
    have hBF := ((hSiff B).mp hB).1
    have hAG : A∈G := Finset.mem_filter.mpr ⟨hAF,fun h=>hnq (Finset.mem_union.mpr (Or.inl h)),
      fun h=>hnr (Finset.mem_union.mpr (Or.inl h))⟩
    have hBG : B∈G := Finset.mem_filter.mpr ⟨hBF,fun h=>hnq (Finset.mem_union.mpr (Or.inr h)),
      fun h=>hnr (Finset.mem_union.mpr (Or.inr h))⟩
    rcases Finset.mem_union.mp hab.2 with h|h
    · exact Or.inl ⟨hAG,h⟩
    · exact Or.inr ⟨hBG,h⟩
  have hCp : C.filter (fun T=>p∈T)=column F p := by
    ext T
    simp only [C,column,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hTF,_,_⟩,hpT⟩; exact ⟨hTF,hpT⟩
    · rintro ⟨hTF,hpT⟩; exact ⟨⟨hTF,hq.2 T hTF hpT,hr.2 T hTF hpT⟩,hpT⟩
  have hCn : C.filter (fun T=>p∉T)=fullTrace (lower F p) J := by
    ext T
    simp only [C,fullTrace,lower,Finset.mem_filter,hJ]
    constructor
    · rintro ⟨⟨hTF,hqT,hrT⟩,hpT⟩
      refine ⟨⟨hTF,hpT⟩,?_⟩
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> assumption
    · rintro ⟨⟨hTF,hpT⟩,hsub⟩
      exact ⟨⟨hTF,hsub (by simp),hsub (by simp)⟩,hpT⟩
  have hcc := Finset.card_filter_add_card_filter_not (s:=C) (fun T=>p∈T)
  rw [hCp,hCn] at hcc
  have hpc : (upper F p).card=freq F p := upper_card F p
  change freq F p+(fullTrace (lower F p) J).card=C.card at hcc
  have hCcap : C.card=R.k-3 := by dsimp only [J] at hcc; omega
  have hScover : S⊆G∪C := by
    intro T hT
    obtain ⟨hTF,hEq⟩ := (hSiff T).mp hT
    by_cases hqT : q∈T
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hTF,hqT,hEq.mp hqT⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hTF,hqT,fun h=>hqT (hEq.mpr h)⟩))
  have hout : ∀ y, ¬Active G y→freq S y≤R.k+2-D.card := by
    intro y hy
    have hcol : column S y⊆C := by
      intro T hT
      obtain ⟨hTS,hyT⟩ := Finset.mem_filter.mp hT
      rcases Finset.mem_union.mp (hScover hTS) with hG|hC
      · exact False.elim (hy ⟨T,hG,hyT⟩)
      · exact hC
    have h := Finset.card_le_card hcol
    change freq S y≤C.card at h
    omega
  have hav : ∀ x,freq S x=R.k-2→D.card-4≤freq G x := by
    intro x hx
    have hcol : column S x⊆column G x∪C := by
      intro T hT
      obtain ⟨hTS,hxT⟩ := Finset.mem_filter.mp hT
      rcases Finset.mem_union.mp (hScover hTS) with hG|hC
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hG,hxT⟩))
      · exact Finset.mem_union.mpr (Or.inr hC)
    have h := Finset.card_le_card hcol
    have h' := Finset.card_union_le (column G x) C
    change freq S x≤(column G x∪C).card at h
    change (column G x∪C).card≤freq G x+C.card at h'
    omega
  have hp5 := root_pairs R p hp
  have h5 := Finset.card_le_card (Finset.inter_subset_right : lower F p∩upper F p⊆upper F p)
  have hk : 10≤R.k := by omega
  exact sink_two_fibre_packet_v23 R.minimal R.size hk (root_cap R) hX hY hXN hYN
    hGX hGY hXY hsub ⟨le_of_eq hu.symm,by change D.card≤6; omega⟩ hS hGsub hop hout hav

/-- Any remaining failure of matching has exactly two targets and six
singleton rows. This is the explicit residual of the paper's Lemma 9.1. -/
theorem root_shared_source_residual_v23 {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+8) (hn : ¬NoSharedSourceV23 F) :
    ∃ p q r, Active F p ∧ q≠r ∧ ProperImpliesV23 F p q ∧ ProperImpliesV23 F p r ∧
      (rootCommon F p).card=2 ∧ (upper F p).card+8=R.k ∧
      (fullTrace (lower F p) (rootCommon F p)).card=5 ∧
      (oneSide (lower F p) q r).card+(oneSide (lower F p) r q).card=6 := by
  classical
  unfold NoSharedSourceV23 at hn
  push_neg at hn
  obtain ⟨p,hp,q,r,hq,hr,hqr⟩ := hn
  obtain ⟨hj,hh,hg,h5,h6⟩ := root_two_target_width_v23 R hspan hp hqr hq hr
  have hne5 : (oneSide (lower F p) q r).card+(oneSide (lower F p) r q).card≠5 :=
    fun h=>root_two_target_five_impossible_v23 R hspan hp hqr hq hr h
  exact ⟨p,q,r,hp,hqr,hq,hr,hj,hh,hg,by omega⟩

#print axioms root_shared_source_residual_v23
end Frankl78
