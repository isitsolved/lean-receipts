import Frankl78.CrownBudget
import Frankl78.TargetV20Checked

namespace Frankl78
set_option maxHeartbeats 2500000
open scoped Classical
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem crown_exterior_symm_v25 (F : Family α) (z y : α) :
    crownExteriorV25 F z y=crownExteriorV25 F y z := by
  ext x
  simp only [crownExteriorV25,Finset.mem_erase]
  tauto

/-- Exact physical rank sum of the residual stars and tail when r=0. -/
theorem crown_zero_partition_rank_v25 {F : Family α} {z y : α}
    (hzero : (crownJointV25 F z y).card=0) :
    crownRankSum (actualResidualV25 F)=crownRankSum (crownLeftV25 F z y)+
      crownRankSum (crownRightV25 F z y)+crownRankSum (crownTailV25 F z y) := by
  classical
  let G := actualResidualV25 F
  let P := crownLeftV25 F z y
  let Q := crownRightV25 F z y
  let T := crownTailV25 F z y
  have hD := Finset.card_eq_zero.mp hzero
  have hpart : G=P∪Q∪T := by
    ext A
    simp only [P,Q,T,crownLeftV25,crownRightV25,crownTailV25,Finset.mem_filter,Finset.mem_union]
    constructor
    · intro hA
      have hno : ¬(z∈A ∧ y∈A) := by
        intro h
        have hm : A∈crownJointV25 F z y := Finset.mem_filter.mpr ⟨hA,h⟩
        rw [hD] at hm; simp at hm
      tauto
    · tauto
  have hPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro A hP hQ
    exact (Finset.mem_filter.mp hP).2.2 (Finset.mem_filter.mp hQ).2.1
  have hPQT : Disjoint (P∪Q) T := by
    apply Finset.disjoint_left.mpr
    intro A hPQ hT
    have ht := Finset.mem_filter.mp hT
    rcases Finset.mem_union.mp hPQ with hp|hq
    · exact ht.2.1 (Finset.mem_filter.mp hp).2.1
    · exact ht.2.2 (Finset.mem_filter.mp hq).2.1
  change crownRankSum G=crownRankSum P+crownRankSum Q+crownRankSum T
  unfold crownRankSum
  rw [hpart,Finset.sum_union hPQT,Finset.sum_union hPQ]

/-- The full physical bridge to the V22 zero-joint contradiction. This is
not a claim that the positive-joint enumeration is closed. -/
theorem root_actual_zero_joint_impossible_v25 {F : Family α} (R : Root F)
    (hn : 13≤(activeGround F).card) (hj : R.j≤1) (hl : 2*R.d+8≤R.h)
    {y : α} (hy : y∈rootVarying F R.z) (hy0 : (impSuccV23 F y).card=0)
    (hhalf : (lower F R.z).card≤2*freq (lower F R.z) y)
    (hzero : (crownJointV25 F R.z y).card=0) : False := by
  classical
  let U := activeGround F
  let X := crownExteriorV25 F R.z y
  let P0 := crownLeftV25 F R.z y
  let Q0 := crownRightV25 F R.z y
  let T := crownTailV25 F R.z y
  let P := strippedV25 X P0
  let Q := strippedV25 X Q0
  let J := crownInteriorPairsV25 F R.z y
  let L := (crownPairsActualV24 F).card
  let g := if R.j=0 then 0 else R.g
  let I := crownRankSum (actualResidualV25 F)
  have hs := root_crown_span_v24 R hn hj hl
  have hz := mem_activeGround.mpr R.zActive
  have hyG := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).2
  have hyz := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1
  have hzy := Ne.symm hyz
  have hX : X.card=U.card-2 := by
    have h1 := Finset.card_erase_add_one hz
    have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hyz,hyG⟩)
    change X.card+1=(U.erase R.z).card at h2
    dsimp only [U] at *; omega
  have H := root_crown_scalar_v25 R hn hj hl hy hy0 hhalf
  rw [hzero] at H
  change CrownScalar R.k R.j U.card 0 R.h g (freq F y) P0.card Q0.card T.card at H
  have hpos : 0<P0.card ∧ 0<Q0.card := by
    rcases H with ⟨hk,hj',hn',hh,hw,hkw,hr,hg,ha,hb,hB⟩
    omega
  obtain ⟨hPcard,hPgeom,hPrank⟩ := root_strip_star_v25 R hz hyG hzy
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
  have hPN : P.Nonempty := Finset.card_pos.mp (by omega)
  have hQN : Q.Nonempty := Finset.card_pos.mp (by omega)
  have hJ := root_crown_interior_pairs_v25 R hs y
  have hJcap := root_interior_cap_v25 R hs hj y
  have hL := root_crown_link_bound_v24 R hs
  have hL0 : R.j=0→2*L+1≤U.card := root_zero_common_link_bound_v25 R hs
  have hsmall : R.j=0→R.k<R.h+5→L=0 := fun _ hh=>root_no_links_small_span_v25 R hh
  have hcross := root_crown_cross_v25 R hs hzero
  obtain ⟨hTU,hT0,hTrank⟩ := root_crown_tail_uc_v25 R hy hy0
  have hinc0 := root_crown_incidence_v25 R hs hj hy hy0
  have hinc : I+4*L+(if R.j=0 then (R.k-R.h)+(R.k-freq F y)
      else (R.k-5-R.h)+(R.k-R.h-g)+(R.k-freq F y))≤U.card*(R.k-U.card) := by
    by_cases h0 : R.j=0 <;> simpa [g,h0] using hinc0
  have hsum := crown_zero_partition_rank_v25 hzero
  change I=crownRankSum P0+crownRankSum Q0+crownRankSum T at hsum
  have hscore : (U.card-1)*(P0.card+Q0.card)+crownRankSum T≤I+crownRankSum P+crownRankSum Q := by
    rw [Nat.mul_add]
    omega
  exact crown_zero_from_geometry_v22 H hX hPcard hQcard rfl hPN hQN
    (fun A hA=>(hPgeom A hA).1) (fun A hA=>(hQgeom A hA).1)
    (fun A hA=>(hPgeom A hA).2) (fun A hA=>(hQgeom A hA).2)
    hJ hJcap.2 hcross hTU hT0 hTrank hL hL0 hJcap.1 hsmall hinc hscore

/-- Every actual crown counterexample in §9.1 must have a positive number
of joint members for the chosen nonsource lower-half anchor. -/
theorem root_crown_positive_v25 {F : Family α} (R : Root F)
    (hn : 13≤(activeGround F).card) (hj : R.j≤1) (hl : 2*R.d+8≤R.h) :
    ∃ y∈rootVarying F R.z,(impSuccV23 F y).card=0 ∧
      (lower F R.z).card≤2*freq (lower F R.z) y ∧
      1≤(crownJointV25 F R.z y).card ∧
      CrownScalar R.k R.j (activeGround F).card (crownJointV25 F R.z y).card R.h
        (if R.j=0 then 0 else R.g) (freq F y) (crownLeftV25 F R.z y).card
        (crownRightV25 F R.z y).card (crownTailV25 F R.z y).card := by
  obtain ⟨y,hy,hzero,_,_,hhalf,_⟩ := root_crown_anchor_bounds_v24 R hn hj hl
  refine ⟨y,hy,hzero,hhalf,?_,root_crown_scalar_v25 R hn hj hl hy hzero hhalf⟩
  apply Classical.byContradiction; intro hnzero
  exact root_actual_zero_joint_impossible_v25 R hn hj hl hy hzero hhalf (by omega)

/-- The former wide/ordinary split is replaced by one positive-joint
obligation stated on the actual family, not an abstract guessed geometry. -/
def CrownPositiveV25 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F),13≤(activeGround F).card → R.j≤1 → 2*R.d+8≤R.h →
    ∀ y∈rootVarying F R.z,(impSuccV23 F y).card=0 →
      (lower F R.z).card≤2*freq (lower F R.z) y → 1≤(crownJointV25 F R.z y).card →
      CrownScalar R.k R.j (activeGround F).card (crownJointV25 F R.z y).card R.h
        (if R.j=0 then 0 else R.g) (freq F y) (crownLeftV25 F R.z y).card
        (crownRightV25 F R.z y).card (crownTailV25 F R.z y).card → False

theorem crown_from_positive_v25 (O : CrownPositiveV25 α) (F : Family α) (R : Root F)
    (hn : 13≤(activeGround F).card) (hj : R.j≤1) (hl : 2*R.d+8≤R.h) : False := by
  obtain ⟨y,hy,hy0,hhalf,hjoint,H⟩ := root_crown_positive_v25 R hn hj hl
  exact O F R hn hj hl y hy hy0 hhalf hjoint H

theorem target78_from_v25_obligations (small : SmallGround12 α)
    (crown : CrownPositiveV25 α) (other : OtherTerminalsV21 α) : Target78 α :=
  target78_from_v20_obligations small
    ⟨crown_from_positive_v25 crown,other.two,other.three,other.middle,other.high⟩

#print axioms root_actual_zero_joint_impossible_v25
#print axioms root_crown_positive_v25
#print axioms target78_from_v25_obligations
end Frankl78
