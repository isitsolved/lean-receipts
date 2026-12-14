import Frankl78.CrownGeometry

namespace Frankl78
set_option maxHeartbeats 2500000
open scoped Classical
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

noncomputable def crownEdgesV25 (F : Family α) : Finset (α×α) := by
  classical exact ((activeGround F).product (activeGround F)).filter (fun p=>ProperImpliesV23 F p.1 p.2)
noncomputable def crownSourcesV25 (F : Family α) : Finset α := by
  classical exact (activeGround F).filter (fun p=>(impSuccV23 F p).Nonempty)

theorem mem_crown_edge_v25 {F : Family α} {p : α×α} :
    p∈crownEdgesV25 F ↔ p.1∈activeGround F ∧ p.2∈activeGround F ∧ ProperImpliesV23 F p.1 p.2 := by
  classical simp [crownEdgesV25,and_assoc]

theorem mem_crown_source_v25 {F : Family α} {x : α} :
    x∈crownSourcesV25 F ↔ x∈activeGround F ∧ (impSuccV23 F x).Nonempty := by
  classical simp [crownSourcesV25]

/-- The number of source coordinates equals the number of physical missing
pairs; both are images of the same directed edge family, without merging. -/
theorem root_link_count_v25 {F : Family α} (R : Root F) (hs : R.k≤R.h+8) :
    (crownSourcesV25 F).card=(crownPairsActualV24 F).card := by
  classical
  let E := crownEdgesV25 F
  let U := activeGround F
  have hsrc : E.image Prod.fst=crownSourcesV25 F := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hx
      obtain ⟨hp1,hp2,hi⟩ := mem_crown_edge_v25.mp hp
      exact mem_crown_source_v25.mpr ⟨he ▸ hp1,⟨p.2,mem_impSucc_v23.mpr ⟨hp2,he ▸ hi⟩⟩⟩
    · intro hx
      obtain ⟨hx,y,hy⟩ := mem_crown_source_v25.mp hx
      obtain ⟨hyG,hi⟩ := mem_impSucc_v23.mp hy
      exact Finset.mem_image.mpr ⟨(x,y),mem_crown_edge_v25.mpr ⟨hx,hyG,hi⟩,rfl⟩
  have hi1 : Set.InjOn Prod.fst (↑E : Set (α×α)) := by
    intro p hp q hq he
    obtain ⟨hp1,hp2,hpI⟩ := mem_crown_edge_v25.mp hp
    obtain ⟨hq1,hq2,hqI⟩ := mem_crown_edge_v25.mp hq
    exact Prod.ext he (root_no_shared_source_v24 R hs p.1 (mem_activeGround.mp hp1) p.2 q.2 hpI (he.symm ▸ hqI))
  let f : α×α→Finset α := fun p=>missingV23 F p.2
  have hpair : E.image f=crownPairsActualV24 F := by
    ext A
    constructor
    · intro hA
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨hp1,hp2,hi⟩ := mem_crown_edge_v25.mp hp
      have hm := mem_impPred_v23.mpr ⟨hp1,hi⟩
      have hpos := Finset.card_pos.mpr ⟨p.1,hm⟩
      have hcap := root_pred_card_v23 R hs p.2
      have hn : p.2∉impPredV23 F p.2 := fun h=>(mem_impPred_v23.mp h).2.1 rfl
      have hc : (missingV23 F p.2).card=2 := by
        unfold missingV23; rw [Finset.card_insert_of_not_mem hn]; omega
      exact Finset.mem_image.mpr ⟨p.2,Finset.mem_filter.mpr ⟨hp2,hc⟩,rfl⟩
    · intro hA
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨hvG,hc⟩ := Finset.mem_filter.mp hv
      have hn : v∉impPredV23 F v := fun h=>(mem_impPred_v23.mp h).2.1 rfl
      unfold missingV23 at hc
      rw [Finset.card_insert_of_not_mem hn] at hc
      obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<(impPredV23 F v).card by omega)
      obtain ⟨hpG,hi⟩ := mem_impPred_v23.mp hp
      exact Finset.mem_image.mpr ⟨(p,v),mem_crown_edge_v25.mpr ⟨hpG,hvG,hi⟩,rfl⟩
  have hi2 : Set.InjOn f (↑E : Set (α×α)) := by
    intro p hp q hq he
    obtain ⟨hp1,hp2,hpI⟩ := mem_crown_edge_v25.mp hp
    obtain ⟨hq1,hq2,hqI⟩ := mem_crown_edge_v25.mp hq
    have hEq : absenceV23 F p.2=absenceV23 F q.2 := congrArg (fun B : Finset α=>U\B) he
    have hv := root_absence_inj_v23 R hp2 hq2 hEq
    have hu : p.1=q.1 := by
      apply Classical.byContradiction; intro hn
      exact root_no_shared_sink_v23 R hs hn (mem_activeGround.mp hp1) (mem_activeGround.mp hq1) hpI (hv.symm ▸ hqI)
    exact Prod.ext hu hv
  rw [←hsrc,←hpair,Finset.card_image_of_injOn hi1,Finset.card_image_of_injOn hi2]

/-- The marked link z→q gives the actual missing pair {z,q}. -/
theorem root_marked_pair_v25 {F : Family α} (R : Root F) (hs : R.k≤R.h+8) {q : α}
    (hq : q∈rootCommon F R.z) : ({R.z,q} : Finset α)∈crownPairsActualV24 F := by
  classical
  have hzG := mem_activeGround.mpr R.zActive
  have hqG := mem_activeGround.mpr (root_common_mem.mp hq).2.1
  have himp : ProperImpliesV23 F R.z q := (mem_impSucc_v23.mp ((source_common_eq_v23 R.zActive).symm ▸ hq)).2
  have hzP : R.z∈impPredV23 F q := mem_impPred_v23.mpr ⟨hzG,himp⟩
  have hcap := root_pred_card_v23 R hs q
  have hP : impPredV23 F q={R.z} := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      apply Finset.mem_singleton.mpr
      apply Classical.byContradiction; intro hn
      exact root_no_shared_sink_v23 R hs hn (mem_activeGround.mp (mem_impPred_v23.mp hp).1)
        R.zActive (mem_impPred_v23.mp hp).2 himp
    · have hp := Finset.card_pos.mpr ⟨R.z,hzP⟩
      rw [Finset.card_singleton]; exact hp
  have he : missingV23 F q=({R.z,q} : Finset α) := by
    ext x; simp [missingV23,hP,or_comm]
  apply Finset.mem_image.mpr
  refine ⟨q,Finset.mem_filter.mpr ⟨hqG,?_⟩,he⟩
  rw [he]
  simp [himp.1]

/-- For j=0, the least coordinate is isolated from all matching pairs. -/
theorem root_zero_common_link_bound_v25 {F : Family α} (R : Root F)
    (hs : R.k≤R.h+8) (hj : R.j=0) : 2*(crownPairsActualV24 F).card+1≤(activeGround F).card := by
  classical
  let J := crownPairsActualV24 F
  let U := activeGround F
  have hJ := root_crown_pairs_actual_v24 R hs
  have hz := mem_activeGround.mpr R.zActive
  have hno : ∀ A∈J,R.z∉A := by
    intro A hA hzA
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hvG,hv2⟩ := Finset.mem_filter.mp hv
    rcases missing_mem_v23.mp hzA with he|⟨_,hi⟩
    · have hn := root_crown_z_no_pred_v25 R
      subst v
      simp [missingV23,hn] at hv2
    · have h : v∈impSuccV23 F R.z := mem_impSucc_v23.mpr ⟨hvG,hi⟩
      rw [source_common_eq_v23 R.zActive] at h
      have hp := Finset.card_pos.mpr ⟨v,h⟩
      change 0<R.j at hp
      omega
  have hu : J.biUnion id⊆U.erase R.z := by
    intro x hx
    obtain ⟨A,hA,hxA⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_erase.mpr ⟨fun he=>hno A hA (he ▸ hxA),(hJ.1 A hA).1 hxA⟩
  have hblocks := crown_disjoint_blocks_v22 J id (fun A hA B hB hn=>hJ.2 A hA B hB hn)
  have hsum : (∑ A∈J,A.card)=2*J.card := by
    calc
      _ = ∑ _A∈J,(2:ℕ) := Finset.sum_congr rfl (fun A hA=>(hJ.1 A hA).2)
      _ = _ := by simp [Nat.mul_comm]
  change (J.biUnion id).card = ∑ A∈J,A.card at hblocks
  rw [hsum] at hblocks
  have hc := Finset.card_le_card hu
  have hzcard := Finset.card_erase_add_one hz
  change (J.biUnion id).card=2*J.card at hblocks
  dsimp only [J,U] at *; omega

/-- Interior matching pairs do not count the marked link in the linked crown. -/
theorem root_interior_cap_v25 {F : Family α} (R : Root F) (hs : R.k≤R.h+8)
    (hj : R.j≤1) (y : α) :
    R.j≤(crownPairsActualV24 F).card ∧
    (crownInteriorPairsV25 F R.z y).card≤(crownPairsActualV24 F).card-R.j := by
  classical
  let J := crownPairsActualV24 F
  let I := crownInteriorPairsV25 F R.z y
  have hI : I⊆J := Finset.filter_subset _ _
  by_cases h0 : R.j=0
  · exact ⟨by omega,by simpa [h0] using Finset.card_le_card hI⟩
  · have h1 : R.j=1 := by omega
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0<(rootCommon F R.z).card by change 0<R.j; omega)
    let B : Finset α := {R.z,q}
    have hB : B∈J := root_marked_pair_v25 R hs hq
    have hBI : B∉I := by
      intro h
      have hsub := (Finset.mem_filter.mp h).2
      have hz : R.z∈crownExteriorV25 F R.z y := hsub (by simp [B])
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 rfl
    have hsub : I⊆J.erase B := fun A hA=>Finset.mem_erase.mpr
      ⟨fun he=>hBI (he ▸ hA),hI hA⟩
    have hc := Finset.card_le_card hsub
    have hb := Finset.card_erase_add_one hB
    dsimp only [I,J] at *; omega

/-- If the span is below five, no actual edge/pair can survive. -/
theorem root_no_links_small_span_v25 {F : Family α} (R : Root F) (hs : R.k<R.h+5) :
    (crownPairsActualV24 F).card=0 := by
  classical
  have hspan : R.k≤R.h+8 := by omega
  have hzero : crownSourcesV25 F=∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hx,y,hy⟩ := mem_crown_source_v25.mp hx
    have h := root_imp_gap_v23 R (mem_activeGround.mp hx) (mem_impSucc_v23.mp hy).2
    have hcap := root_cap R y
    have hmin := R.zLeast x (mem_activeGround.mp hx)
    have hh : R.h=freq F R.z := upper_card F R.z
    omega
  rw [←root_link_count_v25 R hspan,hzero]; simp

/-- General residual column cap, with a four-incidence source deficit. -/
theorem root_residual_column_cap_v25 {F : Family α} (R : Root F) (hs : R.k≤R.h+8)
    {x : α} (hx : x∈activeGround F) :
    freq (actualResidualV25 F) x+(if x∈crownSourcesV25 F then 4 else 0)
      ≤R.k-(activeGround F).card := by
  classical
  have hf := actual_residual_freq_v25 R hx
  have hc := root_cap R x
  by_cases hm : x∈crownSourcesV25 F
  · obtain ⟨_,y,hy⟩ := mem_crown_source_v25.mp hm
    have hpos := Finset.card_pos.mpr ⟨y,hy⟩
    have hmax := (root_matching_v24 R hs).2.1 x (mem_activeGround.mp hx)
    have hgap := root_imp_gap_v23 R (mem_activeGround.mp hx) (mem_impSucc_v23.mp hy).2
    have hycap := root_cap R y
    simp only [if_pos hm]; omega
  · have hn : (impSuccV23 F x).card=0 := by
      apply Classical.byContradiction; intro he
      exact hm (mem_crown_source_v25.mpr ⟨hx,Finset.card_pos.mp (by omega)⟩)
    simp only [if_neg hm]; omega

/-- Summing an indicator over a ground set counts the physical subset. -/
theorem crown_sum_indicator_v25 {U S : Finset α} (hS : S⊆U) (c : ℕ) :
    (∑ x∈U,(if x∈S then c else 0))=c*S.card := by
  classical
  have he : U.filter (fun x=>x∈S)=S := by
    ext x; simp only [Finset.mem_filter]
    exact ⟨And.right,fun hx=>⟨hS hx,hx⟩⟩
  rw [←Finset.sum_filter,he]
  simp [Nat.mul_comm]

/-- Sum source deficits and any explicitly established extra column losses. -/
theorem root_residual_sum_budget_v25 {F : Family α} (R : Root F) (hs : R.k≤R.h+8)
    (D : α→ℕ) (hD : ∀ x∈activeGround F,
      freq (actualResidualV25 F) x+(if x∈crownSourcesV25 F then 4 else 0)+D x
        ≤R.k-(activeGround F).card) :
    crownRankSum (actualResidualV25 F)+4*(crownPairsActualV24 F).card+
      (∑ x∈activeGround F,D x)≤(activeGround F).card*(R.k-(activeGround F).card) := by
  classical
  let U := activeGround F
  let S := crownSourcesV25 F
  have hS : S⊆U := fun x hx=>(mem_crown_source_v25.mp hx).1
  have hi := crown_incidence_identity (G:=actualResidualV25 F) (U:=U)
    (fun T hT=>crown_member_ground (Finset.mem_sdiff.mp hT).1)
  have hsum : (∑ x∈U,(freq (actualResidualV25 F) x+(if x∈S then 4 else 0)+D x))
      ≤ ∑ _x∈U,(R.k-U.card) := Finset.sum_le_sum hD
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,crown_sum_indicator_v25 hS,
    root_link_count_v25 R hs,←hi] at hsum
  simpa [Nat.mul_comm] using hsum

#print axioms root_link_count_v25
#print axioms root_interior_cap_v25
#print axioms root_residual_sum_budget_v25
end Frankl78

namespace Frankl78
set_option maxHeartbeats 2500000
open scoped Classical
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem root_source_marked_v25 {F : Family α} (R : Root F) :
    R.z∈crownSourcesV25 F ↔ 0<R.j := by
  classical
  rw [mem_crown_source_v25,source_common_eq_v23 R.zActive]
  exact ⟨fun h=>Finset.card_pos.mpr h.2,fun h=>⟨mem_activeGround.mpr R.zActive,Finset.card_pos.mp h⟩⟩

theorem root_crown_nonsource_v25 {F : Family α} {y : α} (hy : (impSuccV23 F y).card=0) :
    y∉crownSourcesV25 F := by
  intro h
  have hp := Finset.card_pos.mpr (mem_crown_source_v25.mp h).2
  omega

/-- The actual incidence bound of Proposition 10.4 (valid also for r>0).
The two cases retain distinct deficits and use the actual source count. -/
theorem root_crown_incidence_v25 {F : Family α} (R : Root F) (hs : R.k≤R.h+8)
    (hj : R.j≤1) {y : α} (hy : y∈rootVarying F R.z)
    (hy0 : (impSuccV23 F y).card=0) :
    crownRankSum (actualResidualV25 F)+4*(crownPairsActualV24 F).card+
      (if R.j=0 then (R.k-R.h)+(R.k-freq F y)
       else (R.k-5-R.h)+(R.k-R.h-R.g)+(R.k-freq F y))
      ≤ (activeGround F).card*(R.k-(activeGround F).card) := by
  classical
  let U := activeGround F
  let S := crownSourcesV25 F
  let G := actualResidualV25 F
  have hz := mem_activeGround.mpr R.zActive
  have hyG := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).2
  have hyz := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1
  have hzy : R.z≠y := Ne.symm hyz
  have hyS := root_crown_nonsource_v25 hy0
  have hfy := actual_residual_freq_v25 R hyG
  have hcy := root_cap R y
  have hkn : U.card≤R.k := by unfold U; omega
  have hfz := actual_residual_freq_v25 R hz
  have hh : R.h=freq F R.z := upper_card F R.z
  have hch := (root_h_bounds R).2
  rw [source_common_eq_v23 R.zActive,←hh] at hfz
  change freq G R.z+U.card=R.h+R.j at hfz
  by_cases hj0 : R.j=0
  · let D : α→ℕ := fun x=>(if x=R.z then R.k-R.h else 0)+(if x=y then R.k-freq F y else 0)
    have hzS : R.z∉S := fun h=>by have hh := (root_source_marked_v25 R).mp h; omega
    have hD : ∀ x∈U,freq G x+(if x∈S then 4 else 0)+D x≤R.k-U.card := by
      intro x hx
      by_cases hxz : x=R.z
      · subst x
        simp only [D,S,ite_true,if_pos rfl,if_neg hzy,if_neg hzS,Nat.add_zero]
        dsimp only [U,G] at *; omega
      · by_cases hxy : x=y
        · subst x
          simp only [D,S,ite_true,if_neg hyz,if_pos rfl,if_neg hyS,Nat.zero_add,Nat.add_zero]
          dsimp only [U,G] at *; omega
        · have hb := root_residual_column_cap_v25 R hs hx
          simpa [D,hxz,hxy] using hb
    have hb := root_residual_sum_budget_v25 R hs D hD
    have hDz : (∑ x∈U,(if x=R.z then R.k-R.h else 0))=R.k-R.h := by
      simpa only [Finset.mem_singleton,Finset.card_singleton,Nat.mul_one] using
        (crown_sum_indicator_v25 (Finset.singleton_subset_iff.mpr hz) (R.k-R.h))
    have hDy : (∑ x∈U,(if x=y then R.k-freq F y else 0))=R.k-freq F y := by
      simpa only [Finset.mem_singleton,Finset.card_singleton,Nat.mul_one] using
        (crown_sum_indicator_v25 (Finset.singleton_subset_iff.mpr hyG) (R.k-freq F y))
    have hsum : (∑ x∈U,D x)=R.k-R.h+(R.k-freq F y) := by
      unfold D; rw [Finset.sum_add_distrib,hDz,hDy]
    rw [hsum] at hb
    simpa [hj0] using hb
  · have hj1 : R.j=1 := by omega
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (show (rootCommon F R.z).card=1 from hj1)
    have hqJ : q∈rootCommon F R.z := by rw [hq]; simp
    have hqG := mem_activeGround.mpr (root_common_mem.mp hqJ).2.1
    have hqz := (root_common_mem.mp hqJ).1
    have hyq : y≠q := by
      intro he
      exact (Finset.mem_sdiff.mp hy).2 (he.symm ▸ hqJ)
    have hqI := (mem_impSucc_v23.mp ((source_common_eq_v23 R.zActive).symm ▸ hqJ)).2
    have hzS := (root_source_marked_v25 R).mpr (by omega)
    have hq0 : (impSuccV23 F q).card=0 := by
      apply Classical.byContradiction; intro hn
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(impSuccV23 F q).card by omega)
      exact root_no_imp_path_v23 R hs R.zActive hqI (mem_impSucc_v23.mp hv).2
    have hqS := root_crown_nonsource_v25 hq0
    have hqf := root_crown_common_freq_v25 R hq
    have hqcap := root_cap R q
    have hqres := actual_residual_freq_v25 R hqG
    have hgap := root_imp_gap_v23 R R.zActive hqI
    let D : α→ℕ := fun x=>(if x=R.z then R.k-5-R.h else 0)+
      (if x=q then R.k-R.h-R.g else 0)+(if x=y then R.k-freq F y else 0)
    have hD : ∀ x∈U,freq G x+(if x∈S then 4 else 0)+D x≤R.k-U.card := by
      intro x hx
      by_cases hxz : x=R.z
      · subst x
        simp only [D,S,ite_true,if_pos rfl,if_neg (Ne.symm hqz),if_neg hzy,if_pos hzS,Nat.add_zero]
        dsimp only [U,G] at *; omega
      · by_cases hxq : x=q
        · subst x
          simp only [D,S,ite_true,if_neg hqz,if_pos rfl,if_neg (Ne.symm hyq),if_neg hqS,Nat.add_zero,Nat.zero_add]
          dsimp only [U,G] at *; omega
        · by_cases hxy : x=y
          · subst x
            simp only [D,S,ite_true,if_neg hyz,if_neg hyq,if_pos rfl,if_neg hyS,Nat.add_zero,Nat.zero_add]
            dsimp only [U,G] at *; omega
          · have hb := root_residual_column_cap_v25 R hs hx
            simpa [D,hxz,hxq,hxy] using hb
    have hb := root_residual_sum_budget_v25 R hs D hD
    have hDz : (∑ x∈U,(if x=R.z then R.k-5-R.h else 0))=R.k-5-R.h := by
      simpa only [Finset.mem_singleton,Finset.card_singleton,Nat.mul_one] using
        (crown_sum_indicator_v25 (Finset.singleton_subset_iff.mpr hz) (R.k-5-R.h))
    have hDq : (∑ x∈U,(if x=q then R.k-R.h-R.g else 0))=R.k-R.h-R.g := by
      simpa only [Finset.mem_singleton,Finset.card_singleton,Nat.mul_one] using
        (crown_sum_indicator_v25 (Finset.singleton_subset_iff.mpr hqG) (R.k-R.h-R.g))
    have hDy : (∑ x∈U,(if x=y then R.k-freq F y else 0))=R.k-freq F y := by
      simpa only [Finset.mem_singleton,Finset.card_singleton,Nat.mul_one] using
        (crown_sum_indicator_v25 (Finset.singleton_subset_iff.mpr hyG) (R.k-freq F y))
    have hsum : (∑ x∈U,D x)=R.k-5-R.h+(R.k-R.h-R.g)+(R.k-freq F y) := by
      unfold D; rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hDz,hDq,hDy]
    rw [hsum] at hb
    simpa [hj0] using hb

#print axioms root_crown_incidence_v25
end Frankl78
