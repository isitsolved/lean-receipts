import Frankl78.CrownPositiveScalar

namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

/-- A joint member is stripped to an exterior complement. Neither an empty
nor a singleton complement is residual: the corresponding member is the
top or an actual maximal absence member. -/
theorem root_joint_rank_v26 {F : Family α} (R : Root F) {y : α}
    (hyG : y∈activeGround F) (hyz : y≠R.z) {A : Finset α}
    (hA : A∈crownJointV25 F R.z y) :
    let X:=crownExteriorV25 F R.z y
    let T:=X\A
    T⊆X ∧ 2≤T.card ∧ T.card+1≤X.card ∧ A.card+T.card=(activeGround F).card := by
  classical
  let U:=activeGround F
  let X:=crownExteriorV25 F R.z y
  let T:=X\A
  obtain ⟨hres,hz,hy⟩ := Finset.mem_filter.mp hA
  obtain ⟨hAF,hnc⟩ := Finset.mem_sdiff.mp hres
  have hsub := crown_member_ground hAF
  have he : T=U\A := by
    ext x
    simp only [T,X,crownExteriorV25,Finset.mem_sdiff,Finset.mem_erase]
    constructor
    · tauto
    · rintro ⟨hx,hn⟩
      exact ⟨⟨fun h=>hn (h.symm ▸ hy),⟨fun h=>hn (h.symm ▸ hz),hx⟩⟩,hn⟩
  have hsum : A.card+T.card=U.card := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [←he] at h
    rw [Nat.add_comm]; exact h
  have hX : X.card+2=U.card := by
    have h1 := Finset.card_erase_add_one (mem_activeGround.mpr R.zActive)
    have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hyz,hyG⟩)
    change X.card+1=(U.erase R.z).card at h2
    dsimp only [U] at *; omega
  have h3 := root_nonempty_rank_three R hAF (fun h=>by rw [h] at hz; simp at hz)
  have hlo : 2≤T.card := by
    apply Classical.byContradiction; intro hn
    by_cases h0 : T.card=0
    · have he0 := Finset.card_eq_zero.mp h0
      have hAU : A=U := by
        apply Finset.eq_of_subset_of_card_le hsub
        dsimp only [U] at hsum; omega
      exact hnc (Finset.mem_insert.mpr (Or.inl hAU))
    · have h1 : T.card=1 := by omega
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0<T.card)
      rw [he] at hv
      have hvU := (Finset.mem_sdiff.mp hv).1
      have hvA := (Finset.mem_sdiff.mp hv).2
      have hthr := root_absence_threshold_v23 R hvU
      have hAt := hthr.2.2 A hAF hvA
      have htU := crown_member_ground hthr.1
      have hAeq : A=absenceV23 F v := by
        apply Finset.Subset.antisymm hAt
        intro x hx
        apply Classical.byContradiction; intro hxA
        have hxT : x∈T := by rw [he]; exact Finset.mem_sdiff.mpr ⟨htU hx,hxA⟩
        have hvT : v∈T := by rw [he]; exact hv
        have hsing : T={v} := Finset.eq_of_subset_of_card_le
          (show ({v}:Finset α)⊆T from by simpa using hvT) (by simp [h1]) |>.symm
        rw [hsing] at hxT
        have hxv := Finset.mem_singleton.mp hxT
        exact hthr.2.1 (hxv ▸ hx)
      exact hnc (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨v,hvU,hAeq.symm⟩)))
  exact ⟨Finset.sdiff_subset,hlo,by change T.card+1≤X.card; omega,hsum⟩

/-- The common positive-joint cross rule holds for every union containing
both z and y. The unique residual joint member is the only non-crown option. -/
theorem root_single_joint_cross_v26 {F : Family α} (R : Root F) (hs : R.k≤R.h+8)
    {y : α} {C A B : Finset α} (hC : crownJointV25 F R.z y={C})
    (hAF : A∈F) (hBF : B∈F) (hz : R.z∈A∪B) (hy : y∈A∪B) :
    let X:=crownExteriorV25 F R.z y
    singleAllowedV26 (crownInteriorPairsV25 F R.z y) (X\C) ((X\A)∩(X\B)) := by
  classical
  let U:=activeGround F
  let X:=crownExteriorV25 F R.z y
  have hu := R.minimal.1.1 A hAF B hBF
  have he : (X\A)∩(X\B)=U\(A∪B) := by
    ext x
    simp only [X,crownExteriorV25,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_union]
    constructor
    · tauto
    · rintro ⟨hx,hn⟩
      have hxz : x≠R.z := fun h=>hn (by simpa only [h] using Finset.mem_union.mp hz)
      have hxy : x≠y := fun h=>hn (by simpa only [h] using Finset.mem_union.mp hy)
      tauto
  change singleAllowedV26 (crownInteriorPairsV25 F R.z y) (X\C) ((X\A)∩(X\B))
  by_cases hcr : A∪B∈actualCrownV23 F
  · rw [he]
    rcases Finset.mem_insert.mp hcr with ht|hm
    · left; rw [ht]; simp [U]
    · obtain ⟨v,hv,hvEq⟩ := Finset.mem_image.mp hm
      have hmiss : U\(A∪B)=missingV23 F v := by
        rw [←hvEq]
        ext x
        simp only [absenceV23,Finset.mem_sdiff,U]
        have hsub : x∈missingV23 F v→x∈activeGround F := fun h=>missing_subset_ground_v23 hv h
        tauto
      rw [hmiss]
      have hr := root_missing_rank_v23 R hs v
      by_cases hlo : (missingV23 F v).card≤1
      · exact Or.inl hlo
      · apply Or.inr; apply Or.inl
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,by omega⟩,rfl⟩,?_⟩
        rw [←hmiss,←he]
        exact fun x hx=>(Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1
  · have hj : A∪B∈crownJointV25 F R.z y := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hu,hcr⟩,hz,hy⟩
    rw [hC] at hj
    have huC := Finset.mem_singleton.mp hj
    right; right
    ext x
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    have hh := congrArg (fun S : Finset α=>x∈S) huC
    simp only [Finset.mem_union] at hh
    tauto

/-- Rank partition without assuming away the joint class. -/
theorem crown_full_partition_rank_v26 (F : Family α) (z y : α) :
    crownRankSum (actualResidualV25 F)=crownRankSum (crownLeftV25 F z y)+
      crownRankSum (crownRightV25 F z y)+crownRankSum (crownJointV25 F z y)+
      crownRankSum (crownTailV25 F z y) := by
  classical
  let G:=actualResidualV25 F
  let P:=crownLeftV25 F z y
  let Q:=crownRightV25 F z y
  let D:=crownJointV25 F z y
  let T:=crownTailV25 F z y
  have hpart : G=(P∪Q∪D)∪T := by
    ext A
    simp only [G,P,Q,D,T,crownLeftV25,crownRightV25,crownJointV25,crownTailV25,
      Finset.mem_union,Finset.mem_filter]
    tauto
  have hpq : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro A hP hQ
    exact (Finset.mem_filter.mp hP).2.2 (Finset.mem_filter.mp hQ).2.1
  have hpd : Disjoint (P∪Q) D := by
    apply Finset.disjoint_left.mpr
    intro A hPQ hD
    have hd := Finset.mem_filter.mp hD
    rcases Finset.mem_union.mp hPQ with hp|hq
    · exact (Finset.mem_filter.mp hp).2.2 hd.2.2
    · exact (Finset.mem_filter.mp hq).2.2 hd.2.1
  have hpt : Disjoint (P∪Q∪D) T := by
    apply Finset.disjoint_left.mpr
    intro A hPQD hT
    have ht := Finset.mem_filter.mp hT
    rcases Finset.mem_union.mp hPQD with hpq'|hd
    · rcases Finset.mem_union.mp hpq' with hp|hq
      · exact ht.2.1 (Finset.mem_filter.mp hp).2.1
      · exact ht.2.2 (Finset.mem_filter.mp hq).2.1
    · exact ht.2.1 (Finset.mem_filter.mp hd).2.1
  change crownRankSum G=crownRankSum P+crownRankSum Q+crownRankSum D+crownRankSum T
  unfold crownRankSum
  rw [hpart,Finset.sum_union hpt,Finset.sum_union hpd,Finset.sum_union hpq]

noncomputable def rootRankOneKeyV26 {F : Family α} (R : Root F) (y : α) : RankOneKeyV26 :=
  ⟨R.k,R.j,(activeGround F).card,R.h,(if R.j=0 then 0 else R.g),freq F y,
    (crownLeftV25 F R.z y).card,(crownRightV25 F R.z y).card,(crownTailV25 F R.z y).card⟩

/-- Apply the finite check to a real singleton-joint family. No physical
member is dropped or merged in the incidence calculation. -/
theorem root_single_joint_rank_impossible_v26 {F : Family α} (R : Root F)
    (hn : 13≤(activeGround F).card) (hj : R.j≤1) (hl : 2*R.d+8≤R.h)
    {y : α} (hy : y∈rootVarying F R.z) (hy0 : (impSuccV23 F y).card=0)
    (hhalf : (lower F R.z).card≤2*freq (lower F R.z) y)
    (hone : (crownJointV25 F R.z y).card=1)
    (hcheck : RankOneCheckV26 (rootRankOneKeyV26 R y)) : False := by
  classical
  let U:=activeGround F
  let X:=crownExteriorV25 F R.z y
  let P0:=crownLeftV25 F R.z y
  let Q0:=crownRightV25 F R.z y
  let B0:=crownTailV25 F R.z y
  let P:=strippedV25 X P0
  let Q:=strippedV25 X Q0
  let J:=crownInteriorPairsV25 F R.z y
  let L:=(crownPairsActualV24 F).card
  let I:=crownRankSum (actualResidualV25 F)
  let u:=rootRankOneKeyV26 R y
  have hs := root_crown_span_v24 R hn hj hl
  have hz := mem_activeGround.mpr R.zActive
  have hyG := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).2
  have hyz := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1
  have hX : X.card=u.n-2 := by
    have h1:=Finset.card_erase_add_one hz
    have h2:=Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hyz,hyG⟩)
    change X.card+1=(U.erase R.z).card at h2
    change X.card=U.card-2
    dsimp only [U] at *; omega
  obtain ⟨C,hC⟩ := Finset.card_eq_one.mp hone
  have hC0 : C∈crownJointV25 F R.z y := by rw [hC]; simp
  let T:=X\C
  obtain ⟨hTsub,hTlo,hThi,hTrank⟩ := root_joint_rank_v26 R hyG hyz hC0
  obtain ⟨hPcard,hPgeom,hPrank⟩ := root_strip_star_v25 R hz hyG (Ne.symm hyz)
    (S:=P0) (fun A hA=>Finset.mem_filter.mp hA)
  have hQdata := root_strip_star_v25 R hyG hz hyz
    (S:=Q0) (fun A hA=>Finset.mem_filter.mp hA)
  rw [←crown_exterior_symm_v25 F R.z y] at hQdata
  obtain ⟨hQcard,hQgeom,hQrank⟩ := hQdata
  change P.card=P0.card at hPcard
  change Q.card=Q0.card at hQcard
  change ∀ A∈P,A⊆X ∧ 1≤A.card ∧ A.card+2≤X.card at hPgeom
  change ∀ A∈Q,A⊆X ∧ 1≤A.card ∧ A.card+2≤X.card at hQgeom
  change crownRankSum P0+crownRankSum P=(U.card-1)*P0.card at hPrank
  change crownRankSum Q0+crownRankSum Q=(U.card-1)*Q0.card at hQrank
  have H := root_crown_scalar_v25 R hn hj hl hy hy0 hhalf
  rw [hone] at H
  have hpos : 0<P0.card ∧ 0<Q0.card := by
    change CrownScalar R.k R.j U.card 1 R.h (if R.j=0 then 0 else R.g) (freq F y) P0.card Q0.card B0.card at H
    rcases H with ⟨hk,hj',hn',hh,hw,hkw,hr,hg,ha,hb,hB⟩
    omega
  have hpq : ∀ A∈P,∀ B∈Q,singleAllowedV26 J T (A∩B) := by
    intro A hA B hB
    obtain ⟨A0,hA0,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B1,hB1,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨ha,haz,hay⟩ := Finset.mem_filter.mp hA0
    obtain ⟨hb,hby,hbz⟩ := Finset.mem_filter.mp hB1
    exact root_single_joint_cross_v26 R hs hC (Finset.mem_sdiff.mp ha).1
      (Finset.mem_sdiff.mp hb).1 (Finset.mem_union.mpr (Or.inl haz)) (Finset.mem_union.mpr (Or.inr hby))
  have hpt : ∀ A∈P,singleAllowedV26 J T (A∩T) := by
    intro A hA
    obtain ⟨A0,hA0,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨ha,haz,hay⟩ := Finset.mem_filter.mp hA0
    obtain ⟨hc,hcz,hcy⟩ := Finset.mem_filter.mp hC0
    exact root_single_joint_cross_v26 R hs hC (Finset.mem_sdiff.mp ha).1
      (Finset.mem_sdiff.mp hc).1 (Finset.mem_union.mpr (Or.inr hcz)) (Finset.mem_union.mpr (Or.inr hcy))
  have hqt : ∀ A∈Q,singleAllowedV26 J T (A∩T) := by
    intro A hA
    obtain ⟨A0,hA0,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨ha,hay,haz⟩ := Finset.mem_filter.mp hA0
    obtain ⟨hc,hcz,hcy⟩ := Finset.mem_filter.mp hC0
    exact root_single_joint_cross_v26 R hs hC (Finset.mem_sdiff.mp ha).1
      (Finset.mem_sdiff.mp hc).1 (Finset.mem_union.mpr (Or.inr hcz)) (Finset.mem_union.mpr (Or.inr hcy))
  have hJ := root_crown_interior_pairs_v25 R hs y
  have hJcap := root_interior_cap_v25 R hs hj y
  have hL := root_crown_link_bound_v24 R hs
  have hL0 := root_zero_common_link_bound_v25 R hs
  have hsmall : R.j=0→R.k<R.h+5→L=0 := fun _ hh=>root_no_links_small_span_v25 R hh
  have hlinks : rankOneLinksV26 u L := ⟨hJcap.1,hL,hL0,hsmall⟩
  obtain ⟨hTU,hT0,hBrank⟩ := root_crown_tail_uc_v25 R hy hy0
  have hinc0 := root_crown_incidence_v25 R hs hj hy hy0
  have hinc : I+4*L+rankOneDeficitV26 u≤u.n*(u.k-u.n) := by
    by_cases h0 : R.j=0 <;> simpa [rankOneDeficitV26,u,rootRankOneKeyV26,h0,I,L] using hinc0
  have hsum := crown_full_partition_rank_v26 F R.z y
  rw [hC] at hsum
  simp only [crownRankSum,Finset.sum_singleton] at hsum
  change I=crownRankSum P0+crownRankSum Q0+C.card+crownRankSum B0 at hsum
  have hscore : (u.n-1)*(u.a+u.b)+u.n+crownRankSum B0≤
      I+crownRankSum P+crownRankSum Q+T.card := by
    change (U.card-1)*(P0.card+Q0.card)+U.card+crownRankSum B0≤
      I+crownRankSum P+crownRankSum Q+T.card
    rw [Nat.mul_add]
    change C.card+T.card=U.card at hTrank
    omega
  exact rank_one_from_geometry_v26 hcheck hX
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hTsub
    hPcard hQcard rfl (fun A hA=>(hPgeom A hA).1) (fun A hA=>(hQgeom A hA).1)
    (fun A hA=>(hPgeom A hA).2) (fun A hA=>(hQgeom A hA).2)
    ⟨hTlo,hThi⟩ hJ hJcap.2 hpq hpt hqt hTU hT0 hBrank hlinks hinc hscore

#print axioms root_joint_rank_v26
#print axioms root_single_joint_rank_impossible_v26
end Frankl78
