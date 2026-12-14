import Frankl78.Eight71V51
import Frankl78.SixSeven69V51

/-! The two-target proof only needs the frequency bound at the source.
Here the source may differ from a least-frequency point of the root. -/
namespace Frankl78
set_option maxHeartbeats 3200000
open scoped Classical
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem local_no_path_v51 {F : Family α} (R : Root F) {p v q : α}
    (hspan : R.k≤freq F p+9) (hp : Active F p)
    (h1 : ProperImpliesV23 F p v) (h2 : ProperImpliesV23 F v q) : False := by
  have hv : Active F v := by
    obtain ⟨T,hT,hpT⟩ := hp
    exact ⟨T,hT,h1.2 T hT hpT⟩
  have hgap1 := root_imp_gap_v23 R hp h1
  have hgap2 := root_imp_gap_v23 R hv h2
  have hcap := root_cap R q
  omega

/-- For an actual source cut, common coordinates are incomparable and every
selected threshold contains all the other targets. -/
theorem local_source_threshold_coatom_v51 {F : Family α} (R : Root F)
    {p : α} (hspan : R.k≤freq F p+8) (hp : Active F p)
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
  exact local_no_path_v51 R (by omega) hp hp_i hi_q

theorem local_source_antichain_v51 {F : Family α} (R : Root F)
    {p : α} (hspan : R.k≤freq F p+8) (hp : Active F p)
    {Q : α→Finset α}
    (hQ : ∀ q∈rootCommon F p,Threshold (lower F p) q (Q q))
    {i q : α} (hi : i∈rootCommon F p) (hq : q∈rootCommon F p)
    (hsub : Q i⊆Q q) : i=q := by
  apply Classical.byContradiction; intro hn
  exact (hQ q hq).2.1 (hsub (local_source_threshold_coatom_v51 R hspan hp hQ hi hq (Ne.symm hn)))

theorem local_source_budget_v51 {F : Family α} (R : Root F)
    {p : α} (hspan : R.k≤freq F p+8) (hp : Active F p)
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

theorem local_root_succ_card_le_two_v51 {F : Family α} (R : Root F)
    {p : α} (hspan : R.k≤freq F p+8) (hp : Active F p) : (impSuccV23 F p).card≤2 := by
  classical
  rw [source_common_eq_v23 hp]
  let J := rootCommon F p
  apply Classical.byContradiction; intro hn
  have hj : 3≤J.card := by unfold J; omega
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember p J
  obtain ⟨t,_,_,hb,ht⟩ := local_source_budget_v51 R hspan hp hQ (by omega)
  have hU := source_unselected_count_v23 hb
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<J.card)
  have hco : ∀ q∈J,∀ i∈J,i≠q→i∈Q q := fun q hq i hi hn=>
    local_source_threshold_coatom_v51 R hspan hp hQ hq hi hn
  have h5 := common_five_sources R.minimal R.supportMinimal R.k R.size
    (root_common_mem.mp hi).2.1 (root_common_mem.mp hi).1 (root_common_mem.mp hi).2.2
  have hedges := source_edge_charge_v23 hj hQ hco hi
  change J.card+t≤4 at ht
  change (properUnselected (lower F p) J Q).card≤J.card*t at hU
  have h4 : J.card≤4 := by omega
  interval_cases J.card <;> omega

/-- Exact residual geometry when a source really has two targets. -/
theorem local_root_two_target_width_v51 {F : Family α} (R : Root F)
    {p q r : α} (hspan : R.k≤freq F p+8) (hp : Active F p) (hqr : q≠r)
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
  have h3 := local_root_succ_card_le_two_v51 R hspan hp
  rw [source_common_eq_v23 hp] at h3
  have hj : J.card=2 := by change J.card≤2 at h3; omega
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember p J
  obtain ⟨t,ht,hg,hb,hjt⟩ := local_source_budget_v51 R hspan hp hQ (by change 1≤J.card; omega)
  have ha : ∀ i∈J,∀ j∈J,Q i⊆Q j→i=j := fun i hi j hj hh=>
    local_source_antichain_v51 R hspan hp hQ hi hj hh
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

theorem local_root_two_target_five_impossible_v51 {F : Family α} (R : Root F)
    {p q r : α} (hspan : R.k≤freq F p+8) (hp : Active F p) (hqr : q≠r)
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
  obtain ⟨hj,hh,hg,_,_⟩ := local_root_two_target_width_v51 R hspan hp hqr hq hr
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
  have hqR := local_source_threshold_coatom_v51 R hspan hp hQ hrJ hqJ hqr
  have hrR := local_source_threshold_coatom_v51 R hspan hp hQ hqJ hrJ (Ne.symm hqr)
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

theorem local_root_two_target_six_impossible_v51 {F : Family α} (R : Root F)
    {p q r : α} (hspan : R.k≤freq F p+8) (hp : Active F p) (hqr : q≠r)
    (hq : ProperImpliesV23 F p q) (hr : ProperImpliesV23 F p r)
    (hsix : (oneSide (lower F p) q r).card+(oneSide (lower F p) r q).card=6) : False := by
  classical
  let J := rootCommon F p
  let X := sink10V23 F q r
  let Y := sink01V23 F q r
  let D := X∪Y
  let S := F\D
  let G := F.filter (fun T=>q∉T ∧ r∉T)
  let C := F.filter (fun T=>q∈T ∧ r∈T)
  obtain ⟨hj,hh,hg,_,_⟩ := local_root_two_target_width_v51 R hspan hp hqr hq hr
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
  have hu : D.card=6 := by
    rw [Finset.card_union_of_disjoint hXY,hXe,hYe]
    exact hsix
  have hsub : D⊆F := by
    intro T hT
    rcases Finset.mem_union.mp hT with h|h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp h).1
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember p J
  have hqR := local_source_threshold_coatom_v51 R hspan hp hQ hrJ hqJ hqr
  have hrR := local_source_threshold_coatom_v51 R hspan hp hQ hqJ hrJ (Ne.symm hqr)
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
  have hDwidth : (singletonRowsV24 F q r).card=6 := hu
  have hSsize := Finset.card_sdiff_add_card_eq_card hsub
  change S.card+D.card=F.card at hSsize
  have hphys := root_pairs R p hp
  have hh5 := Finset.card_le_card (Finset.inter_subset_right : lower F p∩upper F p⊆upper F p)
  have hk : 13≤R.k := by omega
  have hS2 : 2≤S.card := by have hs := R.size; omega
  obtain ⟨MX,hMX,hMXG⟩ := sink_fibre_top_v23 hX hXN hGX
  obtain ⟨MY,hMY,hMYG⟩ := sink_fibre_top_v23 hY hYN hGY
  have hsplit : ∀ y, freq S y+freq X y+freq Y y=freq F y := by
    intro y
    have h := freq_sdiff_exact_v8 hsub y
    rw [sink_freq_disjoint_v23 hXY y] at h
    change freq S y+freq X y+freq Y y=freq F y
    rw [Nat.add_assoc]; exact h
  have hScap : ∀ y, freq S y≤R.k-2 := by
    intro y
    by_cases hy : Active G y
    · have h1 := sink_fibre_top_hit_v23 hMX (hMXG y hy)
      have h2 := sink_fibre_top_hit_v23 hMY (hMYG y hy)
      have hf := hsplit y
      have hc := root_cap R y
      omega
    · have hcol : column S y⊆C := by
        intro B hB
        obtain ⟨hBS,hyB⟩ := Finset.mem_filter.mp hB
        rcases Finset.mem_union.mp (hScover hBS) with hBG|hBC
        · exact False.elim (hy ⟨B,hBG,hyB⟩)
        · exact hBC
      have h := Finset.card_le_card hcol
      change freq S y≤C.card at h
      omega
  have hSsmall : S.card<F.card := by omega
  obtain ⟨x,hx,hhalf⟩ := half_of_not_strict hS (nontrivial_of_card_ge_two hS2)
    (R.minimal.2 S hSsmall)
  have hxS : freq S x=R.k-2 := by have hc := hScap x; have hs := R.size; omega
  have hxG : Active G x := by
    apply Classical.byContradiction; intro hn
    have hcol : column S x⊆C := by
      intro B hB
      obtain ⟨hBS,hBx⟩ := Finset.mem_filter.mp hB
      rcases Finset.mem_union.mp (hScover hBS) with hBG|hBC
      · exact False.elim (hn ⟨B,hBG,hBx⟩)
      · exact hBC
    have h := Finset.card_le_card hcol
    change freq S x≤C.card at h
    omega
  have hfx := hsplit x
  have hcapx := root_cap R x
  have hxX := sink_fibre_top_hit_v23 hMX (hMXG x hxG)
  have hxY := sink_fibre_top_hit_v23 hMY (hMYG x hxG)
  have h1X : freq X x=1 := by omega
  have h1Y : freq Y x=1 := by omega
  have hDx : freq (singletonRowsV24 F q r) x=2 := by
    change freq (X∪Y) x=2
    rw [sink_freq_disjoint_v23 hXY x,h1X,h1Y]
  have hq5 := root_pairs R q hqA
  have hr5 := root_pairs R r hrA
  rw [←sources_eq_doubles] at hq5 hr5
  obtain ⟨B,hBD,hBx,hBtag⟩ := source_overlap_witness_v24 hqr hDwidth hq5 hr5 hDx
  let H := fullTagsV24 F q r
  let T := pairTagV24 q r B
  have hTG : T∈G := (Finset.mem_inter.mp hBtag).1
  have hTH : T∈H := (Finset.mem_inter.mp hBtag).2
  have hTx : x∉T := fun h=>hBx (pairTag_mem_v24.mp h).2.2
  obtain ⟨hPU,hHU,hAbs⟩ := actual_projection_v24 R.minimal.1.1 q r
  have hGU : UC G := by
    intro A hA B hB
    obtain ⟨hAF,haq,har⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hbq,hbr⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [haq,har,hbq,hbr]⟩
  obtain ⟨M,hMG,_,hMtop⟩ := exists_join_bound hGU T hTG G (fun _ h=>h)
  have hMH : M∈H := by
    have h := hAbs M hMG T hTH
    rwa [Finset.union_eq_left.mpr (hMtop T hTG)] at h
  have hxM : x∈M := by
    obtain ⟨U,hU,hUx⟩ := hxG
    exact hMtop U hU hUx
  have hTne : T≠M := fun h=>hTx (h.symm ▸ hxM)
  have hDpos : 1≤freq (G∩H) x := freq_pos_of_active ⟨M,Finset.mem_inter.mpr ⟨hMG,hMH⟩,hxM⟩
  have hHcard : H.card=C.card := fullTags_card_v24 F q r
  have hpart : S=G∪C := retained_partition_v24 F q r
  have hsep : Disjoint G C := empty_full_disjoint_v24 F q r
  have hprojcard : (G∪H).card+(G∩H).card+6=F.card := by
    have hgc := Finset.card_union_of_disjoint hsep
    rw [←hpart] at hgc
    have hh := Finset.card_union_add_card_inter G H
    omega
  have hGp : ∀ U∈G,p∉U := by
    intro U hU hpU
    obtain ⟨hUF,hUq,_⟩ := Finset.mem_filter.mp hU
    exact hUq (hq.2 U hUF hpU)
  have hDle : (G∩H).card≤5 := by
    have hsub' : G∩H⊆(C.filter (fun U=>p∉U)).image (pairTagV24 q r) := by
      intro U hU
      obtain ⟨hUG,hUH⟩ := Finset.mem_inter.mp hU
      obtain ⟨V,hVC,he⟩ := Finset.mem_image.mp hUH
      have hVp : p∉V := by
        intro hpV
        apply hGp U hUG
        rw [←he]
        exact pairTag_mem_v24.mpr ⟨hq.1,hr.1,hpV⟩
      exact Finset.mem_image.mpr ⟨V,Finset.mem_filter.mpr ⟨hVC,hVp⟩,he⟩
    have h := Finset.card_le_card hsub'
    have h' : ((C.filter (fun U=>p∉U)).image (pairTagV24 q r)).card ≤
        (C.filter (fun U=>p∉U)).card := Finset.card_image_le
    have hf := h.trans h'
    rw [hCn,show (fullTrace (lower F p) J).card=5 from hg] at hf
    exact hf
  have hfreqid : ∀ y, y≠q → y≠r → freq G y+freq H y=freq S y := by
    intro y hyq hyr
    have h := sink_freq_disjoint_v23 hsep y
    rw [←hpart] at h
    rw [fullTags_freq_v24 F hyq hyr]
    exact h.symm
  have hxq : x≠q := by
    obtain ⟨U,hU,hUx⟩ := hxG
    exact fun h=>(Finset.mem_filter.mp hU).2.1 (h ▸ hUx)
  have hxr : x≠r := by
    obtain ⟨U,hU,hUx⟩ := hxG
    exact fun h=>(Finset.mem_filter.mp hU).2.2 (h ▸ hUx)
  have hxp : x≠p := by
    obtain ⟨U,hU,hUx⟩ := hxG
    exact fun h=>hGp U hU (h ▸ hUx)
  have hxsum : freq G x+freq H x=R.k-2 := (hfreqid x hxq hxr).trans hxS
  have hcap : ∀ y,freq G y+freq H y≤R.k-2 := by
    intro y
    by_cases hq' : y=q
    · subst y
      have h1 : ¬Active G q := by
        rintro ⟨U,hU,hUq⟩; exact (Finset.mem_filter.mp hU).2.1 hUq
      have h2 : ¬Active H q := by
        rintro ⟨U,hU,hUq⟩
        obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
        exact (pairTag_mem_v24.mp hUq).1 rfl
      simp [freq_eq_zero_of_not_active h1,freq_eq_zero_of_not_active h2]
    · by_cases hr' : y=r
      · subst y
        have h1 : ¬Active G r := by
          rintro ⟨U,hU,hUr⟩; exact (Finset.mem_filter.mp hU).2.2 hUr
        have h2 : ¬Active H r := by
          rintro ⟨U,hU,hUr⟩
          obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
          exact (pairTag_mem_v24.mp hUr).2.1 rfl
        simp [freq_eq_zero_of_not_active h1,freq_eq_zero_of_not_active h2]
      · rw [hfreqid y hq' hr']; exact hScap y
  have hmiss : ∀ y, Active G y → (∃ U∈G,x∈U ∧ y∉U) →
      freq G y+freq H y≤R.k-6 ∧ 2≤freq (G∩H) y := by
    intro y hyG hy
    obtain ⟨U,hUG,hUx,hUy⟩ := hy
    have hallX : ∀ V∈X,y∈V := fun V hV=>sink_unique_top_forcing_v23
      hGX hMX (hMXG x hxG) (hMXG y hyG) h1X hUG hUx hUy hV
    have hallY : ∀ V∈Y,y∈V := fun V hV=>sink_unique_top_forcing_v23
      hGY hMY (hMYG x hxG) (hMYG y hyG) h1Y hUG hUx hUy hV
    have hallD : ∀ V∈D,y∈V := by
      intro V hV
      rcases Finset.mem_union.mp hV with hV|hV
      · exact hallX V hV
      · exact hallY V hV
    have hcolD : column D y=D := by
      ext V; simp only [column,Finset.mem_filter]; exact ⟨And.left,fun h=>⟨h,hallD V h⟩⟩
    have hfd := freq_sdiff_exact_v8 hsub y
    unfold freq at hfd
    rw [hcolD] at hfd
    change freq S y+D.card=freq F y at hfd
    have hc := root_cap R y
    obtain ⟨V,hVG,hyV⟩ := hyG
    have hyq : y≠q := fun h=>(Finset.mem_filter.mp hVG).2.1 (h ▸ hyV)
    have hyr : y≠r := fun h=>(Finset.mem_filter.mp hVG).2.2 (h ▸ hyV)
    have hyT : y∈T := pairTag_mem_v24.mpr ⟨hyq,hyr,hallD B hBD⟩
    have hyM : y∈M := hMtop V hVG hyV
    have htwo : ({T,M} : Family α)⊆column (G∩H) y := by
      intro W hW
      simp only [Finset.mem_insert,Finset.mem_singleton] at hW
      rcases hW with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hTG,hTH⟩,hyT⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hMG,hMH⟩,hyM⟩
    have htwo' := Finset.card_le_card htwo
    simp [hTne] at htwo'
    refine ⟨?_,htwo'⟩
    rw [hfreqid y hyq hyr]
    omega
  have hupperMiss : ∃ U∈H,x∉U ∧ U∉G := by
    have hxF : Active F x := by
      obtain ⟨V,hV,hVx⟩ := hxG
      exact ⟨V,(Finset.mem_filter.mp hV).1,hVx⟩
    have hnotJ : x∉J := by rw [hJ]; simp [hxq,hxr]
    have hnot : ¬∀ U∈upper F p,x∈U := fun h=>hnotJ (root_common_mem.mpr ⟨hxp,hxF,h⟩)
    push_neg at hnot
    obtain ⟨U,hU,hUx⟩ := hnot
    obtain ⟨V,hV,he⟩ := Finset.mem_image.mp hU
    obtain ⟨hVF,hVp⟩ := Finset.mem_filter.mp hV
    have hVC : V∈C := Finset.mem_filter.mpr ⟨hVF,hq.2 V hVF hVp,hr.2 V hVF hVp⟩
    refine ⟨pairTagV24 q r V,Finset.mem_image.mpr ⟨V,hVC,rfl⟩,?_,?_⟩
    · intro hxV
      apply hUx
      rw [←he]
      exact Finset.mem_erase.mpr ⟨hxp,(pairTag_mem_v24.mp hxV).2.2⟩
    · intro hG
      exact hGp _ hG (pairTag_mem_v24.mpr ⟨hq.1,hr.1,hVp⟩)
  exact source_six_packet_v24 R.minimal R.size hk hPU hAbs hHU hprojcard
    (by change H.card+3=R.k; omega) hDle hDpos hxsum hcap hmiss hupperMiss

theorem root_local_succ_v51 {F : Family α} (R : Root F) {p : α}
    (hp : Active F p) (hspan : R.k≤freq F p+8) : (impSuccV23 F p).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro q hq r hr
  by_contra hqr
  have hi := (mem_impSucc_v23.mp hq).2
  have hj := (mem_impSucc_v23.mp hr).2
  obtain ⟨_,_,_,h5,h6⟩ := local_root_two_target_width_v51 R hspan hp hqr hi hj
  have hne5 := local_root_two_target_five_impossible_v51 R hspan hp hqr hi hj
  have hne6 := local_root_two_target_six_impossible_v51 R hspan hp hqr hi hj
  apply hne6
  by_contra! h
  exact hne5 (by omega)

#print axioms root_local_succ_v51
end Frankl78
