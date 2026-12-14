import Frankl78.CrownActual

namespace Frankl78
set_option maxHeartbeats 2500000
open scoped Classical
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

noncomputable def crownExteriorV25 (F : Family α) (z y : α) := ((activeGround F).erase z).erase y
noncomputable def strippedV25 (X : Finset α) (S : Family α) : Family α := S.image (fun A=>X\A)
noncomputable def crownInteriorPairsV25 (F : Family α) (z y : α) : Family α := by
  classical exact (crownPairsActualV24 F).filter (fun A=>A⊆crownExteriorV25 F z y)

/-- A complement within X is injective when the original trace on z,y is fixed. -/
theorem strip_injective_v25 {U : Finset α} {S : Family α} {z y : α}
    (hS : ∀ A∈S,A⊆U) (hz : ∀ A∈S, z∈A ↔ ∀ B∈S,z∈B)
    (hy : ∀ A∈S, y∈A ↔ ∀ B∈S,y∈B) :
    Set.InjOn (fun A : Finset α=>((U.erase z).erase y)\A) (↑S : Set (Finset α)) := by
  classical
  intro A hA B hB he
  ext x
  by_cases hxz : x=z
  · subst x
    rw [hz A hA,hz B hB]
  · by_cases hxy : x=y
    · subst x
      rw [hy A hA,hy B hB]
    · have hi := congrArg (fun T : Finset α=>x∈T) he
      simp only [Finset.mem_sdiff,Finset.mem_erase,hxz,hxy,true_and] at hi
      constructor
      · intro hx
        apply Classical.byContradiction; intro hn
        exact (hi.mpr ⟨⟨hxy,hxz,hS A hA hx⟩,hn⟩).2 hx
      · intro hx
        apply Classical.byContradiction; intro hn
        exact (hi.mp ⟨⟨hxy,hxz,hS B hB hx⟩,hn⟩).2 hx

theorem strip_rank_v25 {U A : Finset α} {z y : α}
    (hz : z∈A) (hy : y∉A) (hyU : y∈U) (hsub : A⊆U) (hne : z≠y) :
    A.card+(((U.erase z).erase y)\A).card+1=U.card := by
  classical
  let X := (U.erase z).erase y
  have hzU := hsub hz
  have hyU' : y∈U.erase z := Finset.mem_erase.mpr ⟨Ne.symm hne,hyU⟩
  have hAX : A.erase z⊆X := by
    intro b hb
    have hb' := Finset.mem_erase.mp hb
    exact Finset.mem_erase.mpr ⟨fun h=>hy (h ▸ hb'.2),
      Finset.mem_erase.mpr ⟨hb'.1,hsub hb'.2⟩⟩
  have he : X\A=X\A.erase z := by
    ext b
    simp only [Finset.mem_sdiff,Finset.mem_erase]
    have hb : b∈X→b≠z := fun h=>(Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1
    tauto
  have h1 := Finset.card_sdiff_add_card_eq_card hAX
  have h2 := Finset.card_erase_add_one hz
  have h3 := Finset.card_erase_add_one hzU
  have h4 := Finset.card_erase_add_one hyU'
  rw [←he] at h1
  change X.card+1=(U.erase z).card at h4
  change A.card+(X\A).card+1=U.card
  omega

/-- A surviving exclusive member cannot be the full coatom U\{y}.
If its stripped complement were empty, it would be the y-absence maximum. -/
theorem root_strip_positive_v25 {F : Family α} (R : Root F) {z y : α} {A : Finset α}
    (hz : z∈A) (hy : y∉A) (hyU : y∈activeGround F)
    (hA : A∈actualResidualV25 F) : 1≤(crownExteriorV25 F z y\A).card := by
  classical
  have hAF := (Finset.mem_sdiff.mp hA).1
  have hsub := crown_member_ground hAF
  apply Classical.byContradiction; intro h
  have he : crownExteriorV25 F z y\A=∅ := Finset.card_eq_zero.mp (by omega)
  have hX : crownExteriorV25 F z y⊆A := by
    intro b hb
    apply Classical.byContradiction; intro hn
    have hm := Finset.mem_sdiff.mpr ⟨hb,hn⟩
    rw [he] at hm
    simp at hm
  have hcoat : A=(activeGround F).erase y := by
    ext b
    constructor
    · intro hb
      exact Finset.mem_erase.mpr ⟨fun h=>hy (h ▸ hb),hsub hb⟩
    · intro hb
      have hb' := Finset.mem_erase.mp hb
      by_cases he : b=z
      · exact he.symm ▸ hz
      · exact hX (Finset.mem_erase.mpr ⟨hb'.1,Finset.mem_erase.mpr ⟨he,hb'.2⟩⟩)
  have hthr := root_absence_threshold_v23 R hyU
  have hAe : A=absenceV23 F y := by
    apply Finset.Subset.antisymm (hthr.2.2 A hAF hy)
    intro b hb
    rw [hcoat]
    exact Finset.mem_erase.mpr ⟨fun h=>hthr.2.1 (h ▸ hb),crown_member_ground hthr.1 hb⟩
  apply (Finset.mem_sdiff.mp hA).2
  exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨y,hyU,hAe.symm⟩))

/-- Uniform rank and score identities for either physical exclusive star. -/
theorem root_strip_star_v25 {F : Family α} (R : Root F) {z y : α} {S : Family α}
    (hzU : z∈activeGround F) (hyU : y∈activeGround F) (hne : z≠y)
    (hS : ∀ A∈S,A∈actualResidualV25 F ∧ z∈A ∧ y∉A) :
    let X := crownExteriorV25 F z y
    let P := strippedV25 X S
    P.card=S.card ∧ (∀ A∈P,A⊆X ∧ 1≤A.card ∧ A.card+2≤X.card) ∧
      crownRankSum S+crownRankSum P=((activeGround F).card-1)*S.card := by
  classical
  let U := activeGround F
  let X := crownExteriorV25 F z y
  let P := strippedV25 X S
  have hsub : ∀ A∈S,A⊆U := fun A hA=>crown_member_ground (Finset.mem_sdiff.mp (hS A hA).1).1
  have hinj : Set.InjOn (fun A : Finset α=>X\A) (↑S : Set (Finset α)) := by
    apply strip_injective_v25 hsub
    · intro A hA
      exact ⟨fun _ B hB=>(hS B hB).2.1,fun _=>(hS A hA).2.1⟩
    · intro A hA
      exact ⟨fun h=>False.elim ((hS A hA).2.2 h),fun h=>h A hA⟩
  have hX : X.card+2=U.card := by
    have h1 := Finset.card_erase_add_one hzU
    have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm hne,hyU⟩)
    change X.card+1=(U.erase z).card at h2
    change (U.erase z).card+1=U.card at h1; omega
  have hrow : ∀ A∈S,A.card+(X\A).card+1=U.card := fun A hA=>
    strip_rank_v25 (hS A hA).2.1 (hS A hA).2.2 hyU (hsub A hA) hne
  refine ⟨Finset.card_image_of_injOn hinj,?_,?_⟩
  · intro B hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
    have hr := hrow A hA
    have h3 := root_nonempty_rank_three R (Finset.mem_sdiff.mp (hS A hA).1).1
      (fun h=>by have hh := (hS A hA).2.1; rw [h] at hh; simp at hh)
    exact ⟨Finset.sdiff_subset,root_strip_positive_v25 R (hS A hA).2.1
      (hS A hA).2.2 hyU (hS A hA).1,by change (X\A).card+2≤X.card; omega⟩
  · change crownRankSum S + crownRankSum P=(U.card-1)*S.card; unfold crownRankSum
    rw [show P=S.image (fun A=>X\A) from rfl,Finset.sum_image hinj,←Finset.sum_add_distrib]
    calc
      (∑ A∈S,(A.card+(X\A).card))=∑ _A∈S,(U.card-1) :=
        Finset.sum_congr rfl (fun A hA=>by have h := hrow A hA; omega)
      _ = (U.card-1)*S.card := by simp [Nat.mul_comm]

/-- The actual tail equals the doubly absent subfamily of F, because no
crown member can omit both z and the chosen nonsource varying y. -/
theorem root_crown_tail_v25 {F : Family α} (R : Root F) {y : α}
    (hy : y∈rootVarying F R.z) (hy0 : (impSuccV23 F y).card=0) :
    crownTailV25 F R.z y=F.filter (fun T=>R.z∉T ∧ y∉T) := by
  classical
  ext T
  simp only [crownTailV25,actualResidualV25,Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hF,_⟩,hz,hy⟩
    exact ⟨hF,hz,hy⟩
  · rintro ⟨hF,hz,hy'⟩
    exact ⟨⟨hF,fun hC=>hy' (root_crown_zfree_y_v25 R hy hy0 T hC hz)⟩,hz,hy'⟩

theorem root_crown_tail_uc_v25 {F : Family α} (R : Root F) {y : α}
    (hy : y∈rootVarying F R.z) (hy0 : (impSuccV23 F y).card=0) :
    UC (crownTailV25 F R.z y) ∧ (∅ : Finset α)∈crownTailV25 F R.z y ∧
    ∀ A∈crownTailV25 F R.z y,A≠∅→3≤A.card := by
  rw [root_crown_tail_v25 R hy hy0]
  refine ⟨?_,Finset.mem_filter.mpr ⟨R.emptyMember,by simp⟩,?_⟩
  · intro A hA B hB
    have ha := Finset.mem_filter.mp hA
    have hb := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A ha.1 B hb.1,by simp [ha.2.1,ha.2.2,hb.2.1,hb.2.2]⟩
  · intro A hA hn
    exact root_nonempty_rank_three R (Finset.mem_filter.mp hA).1 hn

/-- All interior pairs retain the matching property. -/
theorem root_crown_interior_pairs_v25 {F : Family α} (R : Root F) (hs : R.k≤R.h+8) (y : α) :
    CrownPairsV22 (crownExteriorV25 F R.z y) (crownInteriorPairsV25 F R.z y) := by
  classical
  have hJ := root_crown_pairs_actual_v24 R hs
  exact ⟨fun A hA=>⟨(Finset.mem_filter.mp hA).2,(hJ.1 A (Finset.mem_filter.mp hA).1).2⟩,
    fun A hA B hB hn=>hJ.2 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hn⟩

/-- In the joint-free branch, a cross-union belongs to the actual crown;
its complement is empty, a singleton or an actual interior matching pair. -/
theorem root_crown_cross_v25 {F : Family α} (R : Root F) (hs : R.k≤R.h+8) {y : α}
    (hzero : (crownJointV25 F R.z y).card=0) :
    CrownCrossV22 (strippedV25 (crownExteriorV25 F R.z y) (crownLeftV25 F R.z y))
      (strippedV25 (crownExteriorV25 F R.z y) (crownRightV25 F R.z y))
      (crownInteriorPairsV25 F R.z y) := by
  classical
  let U := activeGround F
  let X := crownExteriorV25 F R.z y
  intro P hP Q hQ
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hQ
  have ha := Finset.mem_filter.mp hA
  have hb := Finset.mem_filter.mp hB
  have hAF := (Finset.mem_sdiff.mp ha.1).1
  have hBF := (Finset.mem_sdiff.mp hb.1).1
  have hu := R.minimal.1.1 A hAF B hBF
  have hz := Finset.mem_union.mpr (Or.inl ha.2.1 : R.z∈A ∨ R.z∈B)
  have hy := Finset.mem_union.mpr (Or.inr hb.2.1 : y∈A ∨ y∈B)
  have hC : A∪B∈actualCrownV23 F := by
    apply Classical.byContradiction; intro hn
    have hM : A∪B∈crownJointV25 F R.z y := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hu,hn⟩,hz,hy⟩
    have hp := Finset.card_pos.mpr ⟨A∪B,hM⟩
    omega
  have he : (X\A)∩(X\B)=U\(A∪B) := by
    ext x
    simp only [X,crownExteriorV25,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_union]
    constructor
    · tauto
    · rintro ⟨hx,hn⟩
      have hxz : x≠R.z := fun h=>hn (Or.inl (h.symm ▸ ha.2.1))
      have hxy : x≠y := fun h=>hn (Or.inr (h.symm ▸ hb.2.1))
      tauto
  change ((X\A)∩(X\B)).card≤1 ∨ (X\A)∩(X\B)∈crownInteriorPairsV25 F R.z y
  rw [he]
  rcases Finset.mem_insert.mp hC with htop|habs
  · left; rw [htop]; simp [U]
  · obtain ⟨v,hv,hav⟩ := Finset.mem_image.mp habs
    have hmiss : U\(A∪B)=missingV23 F v := by
      rw [←hav]
      ext x
      simp only [absenceV23,Finset.mem_sdiff,U]
      have hsub : x∈missingV23 F v → x∈activeGround F := fun h=>missing_subset_ground_v23 hv h
      tauto
    rw [hmiss]
    have hr := root_missing_rank_v23 R hs v
    by_cases h1 : (missingV23 F v).card≤1
    · exact Or.inl h1
    · right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,by omega⟩,rfl⟩,?_⟩
      rw [←hmiss,←he]
      exact fun x hx=> (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1

#print axioms root_strip_star_v25
#print axioms root_crown_cross_v25
end Frankl78
