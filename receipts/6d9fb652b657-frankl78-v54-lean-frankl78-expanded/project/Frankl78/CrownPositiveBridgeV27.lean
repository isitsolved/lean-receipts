import Frankl78.CrownPositiveBridge
import Frankl78.CrownPositiveScalarV27

namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem root_single_joint_rank_impossible_v27 {F : Family α} (R : Root F)
    (hn : 13≤(activeGround F).card) (hj : R.j≤1) (hl : 2*R.d+8≤R.h)
    {y : α} (hy : y∈rootVarying F R.z) (hy0 : (impSuccV23 F y).card=0)
    (hhalf : (lower F R.z).card≤2*freq (lower F R.z) y)
    (hone : (crownJointV25 F R.z y).card=1)
    (hcheck : RankOneCheckV27 (rootRankOneKeyV26 R y)) : False := by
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
  have hW : X.card≤15 := by
    have hh := (crown_scalar_bounds H).2.1
    change X.card=U.card-2 at hX
    dsimp only [U] at *; omega
  have hB2 : 2≤B0.card := by
    have hh := crown_tail_lower_bound H
    unfold B0; omega
  have hBsub : ∀ A∈B0,A.card≤X.card := by
    intro A hA
    obtain ⟨ha,haz,hay⟩ := Finset.mem_filter.mp hA
    have hAU := crown_member_ground (Finset.mem_sdiff.mp ha).1
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun he=>hay (he ▸ hx),
      Finset.mem_erase.mpr ⟨fun he=>haz (he ▸ hx),hAU hx⟩⟩
  have htail : 3*(u.B-1)+tailFloorV27 u.B≤crownRankSum B0 :=
    tail_floor_v27 (B:=u.B) (W:=X.card) rfl hB2 hW hTU hT0 hBrank hBsub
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
  exact rank_one_from_geometry_v27 hcheck hX
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hTsub
    hPcard hQcard rfl (fun A hA=>(hPgeom A hA).1) (fun A hA=>(hQgeom A hA).1)
    (fun A hA=>(hPgeom A hA).2) (fun A hA=>(hQgeom A hA).2)
    ⟨hTlo,hThi⟩ hJ hJcap.2 hpq hpt hqt htail hlinks hinc hscore

#print axioms root_single_joint_rank_impossible_v27
end Frankl78
