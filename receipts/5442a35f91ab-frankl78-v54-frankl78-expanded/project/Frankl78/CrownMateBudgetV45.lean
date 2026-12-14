import Frankl78.CrownMultiRankV27
import Frankl78.CrownPositiveBridge

/-! Physical mate budgets from V45 and their V28, V30 and V33 prerequisites. -/
namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
variable {α : Type*} [DecidableEq α]

theorem root_many_joint_cross_v28 {F : Family α} (R : Root F) (hs : R.k≤R.h+8)
    {y : α} {A B : Finset α}
    (hAF : A∈F) (hBF : B∈F) (hz : R.z∈A∪B) (hy : y∈A∪B) :
    let X:=crownExteriorV25 F R.z y
    manyAllowedV27 (crownInteriorPairsV25 F R.z y) (strippedV25 X (crownJointV25 F R.z y)) ((X\A)∩(X\B)) := by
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
  change manyAllowedV27 (crownInteriorPairsV25 F R.z y) (strippedV25 X (crownJointV25 F R.z y)) ((X\A)∩(X\B))
  by_cases hcr : A∪B∈actualCrownV23 F
  · rw [he]
    rcases Finset.mem_insert.mp hcr with ht|hm
    · left; rw [ht]; simp [U]
    · obtain ⟨v,hv,hvEq⟩ := Finset.mem_image.mp hm
      have hmiss : U\(A∪B)=missingV23 F v := by
        rw [←hvEq]
        ext x
        simp only [absenceV23,Finset.mem_sdiff,U]
        have hsub : x∈missingV23 F v→x∈activeGround F := fun hx => missing_subset_ground_v23 hv hx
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
    right; right
    apply Finset.mem_image.mpr
    refine ⟨A∪B,hj,?_⟩
    ext x
    simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_union]
    tauto

/-- Crown rows omit at most two active coordinates. -/
theorem crown_row_size_v30 {F : Family α} (R : Root F) (hs : R.k≤R.h+8)
    {A : Finset α} (hA : A∈actualCrownV23 F) : (activeGround F).card≤A.card+2 := by
  classical
  rcases Finset.mem_insert.mp hA with he|he
  · rw [he]; omega
  · obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp he
    have hc:=Finset.card_sdiff_add_card_eq_card (missing_subset_ground_v23 hv)
    have hr:=(root_missing_rank_v23 R hs v).2
    change (absenceV23 F v).card+(missingV23 F v).card=(activeGround F).card at hc
    omega

def mixedV33 (F : Family α) (p v : α) : Family α :=
  F.filter (fun A => p∉A ∧ v∈A)
def addMissV33 (F : Family α) (p v : α) : Family α :=
  (mixedV33 F p v).filter (fun A => insert p A∉F)
def eraseMissV33 (F : Family α) (p v : α) : Family α :=
  (mixedV33 F p v).filter (fun A => A.erase v∉F)

theorem mixed_card_v33 {F : Family α} {p v : α} (h : ProperImpliesV23 F p v) :
    (mixedV33 F p v).card+freq F p=freq F v := by
  classical
  have hsub : column F p⊆column F v := by
    intro A hA
    have ha:=Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨ha.1,h.2 A ha.1 ha.2⟩
  have he : mixedV33 F p v=column F v\column F p := by
    ext A
    simp only [mixedV33,column,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [he]
  exact Finset.card_sdiff_add_card_eq_card hsub

/-- Each physical pair in the source direction gives a distinct mixed lower
endpoint that has an added mate. -/
theorem mixed_add_miss_bound_v33 {F : Family α} {p v : α}
    (h : ProperImpliesV23 F p v) (h5 : 5≤(physicalSources F p).card) :
    (addMissV33 F p v).card+5≤(mixedV33 F p v).card := by
  classical
  let G:=(mixedV33 F p v).filter (fun A=>insert p A∈F)
  have hsub : physicalSources F p⊆G := by
    intro A hA
    have ha:=Finset.mem_filter.mp hA
    have hv:=h.2 (insert p A) ha.2.2 (by simp)
    have hvA : v∈A := by simpa [Finset.mem_insert,Ne.symm h.1] using hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha.1,ha.2.1,hvA⟩,ha.2.2⟩
  have hG:=Finset.card_le_card hsub
  have hp:=Finset.card_filter_add_card_filter_not (s:=mixedV33 F p v) (fun A=>insert p A∈F)
  change G.card+(addMissV33 F p v).card=(mixedV33 F p v).card at hp
  omega

/-- The physical pairs in the sink direction inject into the mixed upper
endpoints with a deleted mate. -/
theorem mixed_erase_miss_bound_v33 {F : Family α} {p v : α}
    (h : ProperImpliesV23 F p v) (h5 : 5≤(physicalSources F v).card) :
    (eraseMissV33 F p v).card+5≤(mixedV33 F p v).card := by
  classical
  let S:=(physicalSources F v).image (fun A=>insert v A)
  let G:=(mixedV33 F p v).filter (fun A=>A.erase v∈F)
  have hs : S⊆G := by
    intro T hT
    obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp hT
    have ha:=Finset.mem_filter.mp hA
    have hp : p∉insert v A := by
      intro hp
      have hpA : p∈A := by simpa [Finset.mem_insert,h.1] using hp
      exact ha.2.1 (h.2 A ha.1 hpA)
    have he : (insert v A).erase v=A := by simp [ha.2.1]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha.2.2,hp,by simp⟩,by rw [he]; exact ha.1⟩
  have hc : S.card=(physicalSources F v).card := by
    apply Finset.card_image_of_injOn
    intro A hA B hB he
    have ha: v∉A := (Finset.mem_filter.mp hA).2.1
    have hb: v∉B := (Finset.mem_filter.mp hB).2.1
    have he' := congrArg (fun C : Finset α=>C.erase v) he
    simpa [ha,hb] using he'
  have hG:=Finset.card_le_card hs
  have hp:=Finset.card_filter_add_card_filter_not (s:=mixedV33 F p v) (fun A=>A.erase v∈F)
  change G.card+(eraseMissV33 F p v).card=(mixedV33 F p v).card at hp
  omega

/-- A genuine link has both five-pair budgets. -/
theorem root_link_mate_budgets_v33 {F : Family α} (R : Root F) {p v : α}
    (hp : Active F p) (h : ProperImpliesV23 F p v) :
    (addMissV33 F p v).card+5≤(mixedV33 F p v).card ∧
    (eraseMissV33 F p v).card+5≤(mixedV33 F p v).card := by
  have hv : Active F v := by
    obtain ⟨A,hA,hpA⟩:=hp
    exact ⟨A,hA,h.2 A hA hpA⟩
  have hp5:=root_pairs R p hp
  have hv5:=root_pairs R v hv
  rw [←sources_eq_doubles] at hp5 hv5
  exact ⟨mixed_add_miss_bound_v33 h hp5,mixed_erase_miss_bound_v33 h hv5⟩

/-- Both failure budgets are bounded by the global frequency span minus five,
expressed without truncated subtraction. -/
theorem root_link_defect_budget_v45 {F : Family α} (R : Root F)
    {p v : α} (hp : Active F p) (hi : ProperImpliesV23 F p v) :
    (addMissV33 F p v).card + R.h + 5 ≤ R.k ∧
      (eraseMissV33 F p v).card + R.h + 5 ≤ R.k := by
  have h1 := root_link_mate_budgets_v33 R hp hi
  have h2 := mixed_card_v33 hi
  have h3 := R.zLeast p hp
  have h4 : R.h = freq F R.z := upper_card F R.z
  have h5 := root_cap R v
  exact ⟨by omega, by omega⟩

/-- When the frequency gap is exactly five, every mixed member has both mates. -/
theorem saturated_link_mates_v45 {F : Family α} (R : Root F)
    {p v : α} (hp : Active F p) (hi : ProperImpliesV23 F p v)
    (hgap : freq F v = freq F p + 5) {A : Finset α}
    (hA : A ∈ mixedV33 F p v) : insert p A ∈ F ∧ A.erase v ∈ F := by
  have h1 := root_link_mate_budgets_v33 R hp hi
  have h2 := mixed_card_v33 hi
  have ha : (addMissV33 F p v).card = 0 := by omega
  have he : (eraseMissV33 F p v).card = 0 := by omega
  constructor
  · apply Classical.byContradiction; intro hn
    have hmem : A ∈ addMissV33 F p v := Finset.mem_filter.mpr ⟨hA,hn⟩
    rw [Finset.card_eq_zero.mp ha] at hmem
    simp at hmem
  · apply Classical.byContradiction; intro hn
    have hmem : A ∈ eraseMissV33 F p v := Finset.mem_filter.mpr ⟨hA,hn⟩
    rw [Finset.card_eq_zero.mp he] at hmem
    simp at hmem

/-- Exterior complementation translates erasing the sink into adding a bit. -/
theorem strip_erase_v45 {X A : Finset α} {v : α} (hv : v ∈ X) :
    X \ A.erase v = insert v (X \ A) := by
  ext x
  by_cases h : x = v
  · subst x; simp [hv]
  · simp [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert,h]

/-- Adding a source to the physical row removes its exterior complement bit. -/
theorem strip_insert_v45 (X A : Finset α) (p : α) :
    X \ insert p A = (X \ A).erase p := by
  ext x
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
  tauto

/-- Missing enlarged joint mate: its full complement has rank at least three,
so it cannot be a deleted crown member. The physical row is an erase defect. -/
theorem root_joint_erase_defect_v45 {F : Family α} (R : Root F)
    (hs : R.k ≤ R.h+8) {y p v : α} {A : Finset α}
    (hyG : y∈activeGround F) (hyz : y≠R.z)
    (hA : A∈crownJointV25 F R.z y)
    (hvX : v∈crownExteriorV25 F R.z y)
    (hpA : p∉A) (hvA : v∈A)
    (hn : insert v (crownExteriorV25 F R.z y \ A) ∉
      strippedV25 (crownExteriorV25 F R.z y) (crownJointV25 F R.z y)) :
    A∈eraseMissV33 F p v := by
  classical
  let X := crownExteriorV25 F R.z y
  have ha := Finset.mem_filter.mp hA
  have hAF := (Finset.mem_sdiff.mp ha.1).1
  have hvz : v≠R.z := (Finset.mem_erase.mp (Finset.mem_erase.mp hvX).2).1
  have hvy : v≠y := (Finset.mem_erase.mp hvX).1
  have hr := root_joint_rank_v26 R hyG hyz hA
  change X\A⊆X ∧ 2≤(X\A).card ∧ (X\A).card+1≤X.card ∧
    A.card+(X\A).card=(activeGround F).card at hr
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨hAF,hpA,hvA⟩,?_⟩
  intro hBF
  have hBnc : A.erase v ∉ actualCrownV23 F := by
    intro hBc
    have hc := crown_row_size_v30 R hs hBc
    have he := Finset.card_erase_add_one hvA
    omega
  have hzB : R.z∈A.erase v := Finset.mem_erase.mpr ⟨Ne.symm hvz,ha.2.1⟩
  have hyB : y∈A.erase v := Finset.mem_erase.mpr ⟨Ne.symm hvy,ha.2.2⟩
  have hB : A.erase v∈crownJointV25 F R.z y :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hBF,hBnc⟩,hzB,hyB⟩
  apply hn
  rw [←strip_erase_v45 hvX]
  exact Finset.mem_image.mpr ⟨A.erase v,hB,rfl⟩

/-- A joint row with no allowed smaller mate really lacks the added-source
mate. The relaxed crown rule is sufficient for this implication. -/
theorem root_joint_add_defect_v45 {F : Family α} (R : Root F)
    (hs : R.k≤R.h+8) {y p v : α} {A : Finset α}
    (hA : A∈crownJointV25 F R.z y) (hpA : p∉A) (hvA : v∈A)
    (hn : ¬ manyAllowedV27 (crownInteriorPairsV25 F R.z y)
      (strippedV25 (crownExteriorV25 F R.z y) (crownJointV25 F R.z y))
      ((crownExteriorV25 F R.z y\A).erase p)) : A∈addMissV33 F p v := by
  classical
  have ha := Finset.mem_filter.mp hA
  have hAF := (Finset.mem_sdiff.mp ha.1).1
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨hAF,hpA,hvA⟩,?_⟩
  intro hb
  have hz : R.z∈insert p A∪insert p A :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem ha.2.1))
  have hy : y∈insert p A∪insert p A :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem ha.2.2))
  have h := root_many_joint_cross_v28 R hs (y:=y) hb hb hz hy
  apply hn
  simpa only [Finset.inter_self,strip_insert_v45] using h

/-- A maximum-rank mixed exclusive row cannot have an erased-sink mate:
that mate would have one more exterior missing coordinate and could not be
in the crown. Swapping z and y gives the right-star version. -/
theorem root_max_star_erase_defect_v45 {F : Family α} (R : Root F)
    (hs : R.k≤R.h+8) {z y p v : α} {A : Finset α}
    (hyG : y∈activeGround F) (hzy : z≠y)
    (hA : A∈crownLeftV25 F z y) (hvX : v∈crownExteriorV25 F z y)
    (hpA : p∉A) (hvA : v∈A)
    (hm : ∀ T∈strippedV25 (crownExteriorV25 F z y) (crownLeftV25 F z y),
      T.card≤(crownExteriorV25 F z y\A).card) : A∈eraseMissV33 F p v := by
  classical
  let X:=crownExteriorV25 F z y
  have ha := Finset.mem_filter.mp hA
  have hAF := (Finset.mem_sdiff.mp ha.1).1
  have hvz : v≠z := (Finset.mem_erase.mp (Finset.mem_erase.mp hvX).2).1
  have hvy : v≠y := (Finset.mem_erase.mp hvX).1
  have hlo := root_strip_positive_v25 R ha.2.1 ha.2.2 hyG ha.1
  have hr := strip_rank_v25 ha.2.1 ha.2.2 hyG (crown_member_ground hAF) hzy
  change 1≤(X\A).card at hlo
  change A.card+(X\A).card+1=(activeGround F).card at hr
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨hAF,hpA,hvA⟩,?_⟩
  intro hBF
  have hBnc : A.erase v ∉ actualCrownV23 F := by
    intro hBc
    have hc := crown_row_size_v30 R hs hBc
    have he := Finset.card_erase_add_one hvA
    omega
  have hzB : z∈A.erase v := Finset.mem_erase.mpr ⟨Ne.symm hvz,ha.2.1⟩
  have hyB : y∉A.erase v := fun hh=>ha.2.2 (Finset.mem_erase.mp hh).2
  have hB : A.erase v∈crownLeftV25 F z y :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hBF,hBnc⟩,hzB,hyB⟩
  have hM := hm (X\A.erase v) (Finset.mem_image.mpr ⟨A.erase v,hB,rfl⟩)
  have hvN : v∉X\A := fun hh=>(Finset.mem_sdiff.mp hh).2 hvA
  have he : X\A.erase v=insert v (X\A) := strip_erase_v45 hvX
  change (X\A.erase v).card ≤ (X\A).card at hM
  rw [he,Finset.card_insert_of_not_mem hvN] at hM
  omega

/-- Disjoint physical cohorts, not distinct stripped masks, share a single
budget. This is the exact count used by the two V45 searchers. -/
theorem three_erase_defect_cohorts_v45 {F : Family α} (R : Root F)
    {p v : α} (hp : Active F p) (hi : ProperImpliesV23 F p v)
    {D P Q : Family α} (hD : D⊆eraseMissV33 F p v)
    (hP : P⊆eraseMissV33 F p v) (hQ : Q⊆eraseMissV33 F p v)
    (hdp : Disjoint D P) (hdq : Disjoint D Q) (hpq : Disjoint P Q) :
    D.card+P.card+Q.card+R.h+5≤R.k := by
  classical
  have hdpq : Disjoint (D∪P) Q := by
    apply Finset.disjoint_left.mpr
    intro A ha hb
    rcases Finset.mem_union.mp ha with ha|ha
    · exact Finset.disjoint_left.mp hdq ha hb
    · exact Finset.disjoint_left.mp hpq ha hb
  have hsub : D∪P∪Q⊆eraseMissV33 F p v := by
    intro A ha
    rcases Finset.mem_union.mp ha with ha|ha
    · rcases Finset.mem_union.mp ha with ha|ha
      · exact hD ha
      · exact hP ha
    · exact hQ ha
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdpq,Finset.card_union_of_disjoint hdp] at hc
  have hb:=(root_link_defect_budget_v45 R hp hi).2
  omega

#print axioms root_link_defect_budget_v45
#print axioms saturated_link_mates_v45
#print axioms strip_erase_v45
#print axioms strip_insert_v45
#print axioms root_joint_erase_defect_v45
#print axioms root_joint_add_defect_v45
#print axioms root_max_star_erase_defect_v45
#print axioms three_erase_defect_cohorts_v45
end Frankl78
