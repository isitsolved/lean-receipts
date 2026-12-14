import Frankl78.PoolClassification

/-! V18 further D2 ingredients. The representative-selection and final
cardinality bridge remain to be written. -/
namespace Frankl78
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {α : Type*} [DecidableEq α]

def outsideCommonV18 (X Y T : Finset α) : Finset α := T\(X∩Y)

/-- Confinement to either exception is constant on outside-common fibres. -/
theorem common_fibre_confined_v18 {T U X Y : Finset α}
    (h : outsideCommonV18 X Y T=outsideCommonV18 X Y U) :
    (T⊆X ↔ U⊆X) ∧ (T⊆Y ↔ U⊆Y) := by
  classical
  have hf : ∀ b, b∉X∩Y → (b∈T ↔ b∈U) := by
    intro b hb
    have he : b∈outsideCommonV18 X Y T ↔ b∈outsideCommonV18 X Y U := by rw [h]
    simpa [outsideCommonV18,hb] using he
  constructor
  · constructor
    · intro ht b hb
      apply Classical.byContradiction; intro hn
      exact hn (ht ((hf b (fun hi=>hn (Finset.mem_inter.mp hi).1)).mpr hb))
    · intro hu b hb
      apply Classical.byContradiction; intro hn
      exact hn (hu ((hf b (fun hi=>hn (Finset.mem_inter.mp hi).1)).mp hb))
  · constructor
    · intro ht b hb
      apply Classical.byContradiction; intro hn
      exact hn (ht ((hf b (fun hi=>hn (Finset.mem_inter.mp hi).2)).mpr hb))
    · intro hu b hb
      apply Classical.byContradiction; intro hn
      exact hn (hu ((hf b (fun hi=>hn (Finset.mem_inter.mp hi).2)).mp hb))

/-- At most one globally unassigned physical row per outside-common
fibre: shared guard assignments alone already give this injectivity. -/
theorem common_fibre_unassigned_unique_v18 {K : Family α} {V : Finset α}
    {x : α} {X Y T U : Finset α} (hE : column K x=({X,Y}:Family α))
    (hS : 8<(K\column K x).card)
    (hdet : ∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U)
    (hT : T∈K\column K x) (hU : U∈K\column K x)
    (hbadT : ¬PoolAssignedV15 K V x T) (hbadU : ¬PoolAssignedV15 K V x U)
    (hf : outsideCommonV18 X Y T=outsideCommonV18 X Y U) : T=U := by
  classical
  apply hdet T (Finset.mem_sdiff.mp hT).1 U (Finset.mem_sdiff.mp hU).1
  intro b hb
  by_cases hbx : b=x
  · subst b
    have hxT : x∉T := fun h=>(Finset.mem_sdiff.mp hT).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hT).1,h⟩)
    have hxU : x∉U := fun h=>(Finset.mem_sdiff.mp hU).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hU).1,h⟩)
    simp [hxT,hxU]
  · by_cases hi : b∈X∩Y
    · have hsh : ∀ E∈column K x, b∈E := by
        intro E hE'
        rw [hE] at hE'
        simp only [Finset.mem_insert,Finset.mem_singleton] at hE'
        rcases hE' with eq|eq
        · simpa [eq] using (Finset.mem_inter.mp hi).1
        · simpa [eq] using (Finset.mem_inter.mp hi).2
      exact shared_unassigned_agree_v15 hb hbx hsh hS hT hU hbadT hbadU
    · have hh : b∈outsideCommonV18 X Y T ↔ b∈outsideCommonV18 X Y U := by rw [hf]
      simpa [outsideCommonV18,hi] using hh

noncomputable def pureRowsV18 (S : Family α) (X Y : Finset α) : Family α := by
  classical
  exact S.filter (fun T=>T⊆X ∧ ¬T⊆Y)

private theorem pure_key_v18 {S : Family α} {T X Y : Finset α}
    (hT : T∈pureRowsV18 S X Y) : outsideCommonV18 X Y T⊆X\Y := by
  classical
  have ht : T∈S ∧ T⊆X ∧ ¬T⊆Y := by simpa [pureRowsV18] using hT
  intro b hb
  have h := Finset.mem_sdiff.mp hb
  have hx := ht.2.1 h.1
  exact Finset.mem_sdiff.mpr ⟨hx,fun hy=>h.2 (Finset.mem_inter.mpr ⟨hx,hy⟩)⟩

/-- The pair of outside-common keys is recovered from their union,
because the two pure keys use disjoint private parts. -/
theorem private_keys_join_inj_v18 {X Y A B C D : Finset α}
    (hA : A⊆X\Y) (hC : C⊆X\Y) (hB : B⊆Y\X) (hD : D⊆Y\X)
    (h : A∪B=C∪D) : A=C ∧ B=D := by
  classical
  have left : ∀ {P Q R Z : Finset α}, P⊆X\Y → Z⊆Y\X → P∪Q=R∪Z → P⊆R := by
    intro P Q R Z hp hz he b hb
    have hh : b∈R∪Z := he ▸ Finset.mem_union.mpr (Or.inl hb)
    rcases Finset.mem_union.mp hh with hr|hz'
    · exact hr
    · exact False.elim ((Finset.mem_sdiff.mp (hp hb)).2 (Finset.mem_sdiff.mp (hz hz')).1)
  have right : ∀ {P Q R Z : Finset α}, Q⊆Y\X → R⊆X\Y → P∪Q=R∪Z → Q⊆Z := by
    intro P Q R Z hq hr he b hb
    have hh : b∈R∪Z := he ▸ Finset.mem_union.mpr (Or.inr hb)
    rcases Finset.mem_union.mp hh with hR|hZ
    · exact False.elim ((Finset.mem_sdiff.mp (hq hb)).2 (Finset.mem_sdiff.mp (hr hR)).1)
    · exact hZ
  exact ⟨Finset.Subset.antisymm (left hA hD h) (left hC hB h.symm),
    Finset.Subset.antisymm (right hB hC h) (right hD hA h.symm)⟩

/-- The number of pairs of pure keys is at most the escaped rows plus
one possible top. This uses actual union closure, not a numerical table. -/
theorem pure_projection_product_v18 {S : Family α} {M X Y : Finset α}
    (hU : UC (insert M S)) :
    ((pureRowsV18 S X Y).image (outsideCommonV18 X Y)).card *
      ((pureRowsV18 S Y X).image (outsideCommonV18 X Y)).card ≤
      (jointEscapeV18 S X Y).card+1 := by
  classical
  let P := (pureRowsV18 S X Y).image (outsideCommonV18 X Y)
  let Q := (pureRowsV18 S Y X).image (outsideCommonV18 X Y)
  let B := jointEscapeV18 S X Y
  let f : Finset α × Finset α → Finset α := fun p=>p.1∪p.2
  have hp : ∀ A∈P, A⊆X\Y := by
    intro A hA
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hA
    exact pure_key_v18 hT
  have hq : ∀ A∈Q, A⊆Y\X := by
    intro A hA
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hA
    simpa [outsideCommonV18,Finset.inter_comm] using pure_key_v18 hT
  have hi : Set.InjOn f (↑(P.product Q) : Set (Finset α × Finset α)) := by
    intro A hA C hC he
    have ha := Finset.mem_product.mp hA
    have hc := Finset.mem_product.mp hC
    have h := private_keys_join_inj_v18 (hp _ ha.1) (hp _ hc.1) (hq _ ha.2) (hq _ hc.2) he
    exact Prod.ext h.1 h.2
  have hs : (P.product Q).image f⊆(insert M B).image (outsideCommonV18 X Y) := by
    intro W hW
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hW
    have ha := Finset.mem_product.mp hA
    obtain ⟨T,hT,hTkey⟩ := Finset.mem_image.mp ha.1
    obtain ⟨U,hU',hUkey⟩ := Finset.mem_image.mp ha.2
    have ht : T∈S ∧ T⊆X ∧ ¬T⊆Y := by simpa [pureRowsV18] using hT
    have hu : U∈S ∧ U⊆Y ∧ ¬U⊆X := by simpa [pureRowsV18] using hU'
    have hj := hU T (Finset.mem_insert.mpr (Or.inr ht.1)) U (Finset.mem_insert.mpr (Or.inr hu.1))
    have hJ : T∪U∈insert M B := by
      rcases Finset.mem_insert.mp hj with eq|hm
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · apply Finset.mem_insert.mpr; right
        unfold B jointEscapeV18 smallEscapeV18
        simp only [Finset.mem_inter,Finset.mem_filter]
        exact ⟨⟨hm,fun h=>hu.2.2 (fun b hb=>h (Finset.mem_union.mpr (Or.inr hb)))⟩,
          ⟨hm,fun h=>ht.2.2 (fun b hb=>h (Finset.mem_union.mpr (Or.inl hb)))⟩⟩
    refine Finset.mem_image.mpr ⟨T∪U,hJ,?_⟩
    change outsideCommonV18 X Y (T∪U)=A.1∪A.2
    rw [←hTkey,←hUkey]
    ext b; simp only [outsideCommonV18,Finset.mem_sdiff,Finset.mem_union]; tauto
  have hcard := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi] at hcard
  have eqpq : (P.product Q).card = P.card * Q.card := Finset.card_product _ _
  rw [eqpq] at hcard
  have h1 : ((insert M B).image (outsideCommonV18 X Y)).card≤(insert M B).card := Finset.card_image_le
  have h2 : (insert M B).card≤B.card+1 := Finset.card_insert_le _ _
  change P.card*Q.card≤B.card+1
  omega

#print axioms pure_projection_product_v18
#print axioms common_fibre_unassigned_unique_v18
end Frankl78
