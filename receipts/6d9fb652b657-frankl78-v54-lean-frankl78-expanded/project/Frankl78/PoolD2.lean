import Frankl78.PoolFibre


namespace Frankl78
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {α : Type*} [DecidableEq α]

/-- Pick one actual member per key, preferring a bad member. No bad
member is lost when the key is injective on the bad members. -/
theorem fibre_representatives_v19 (C : Family α) (f : Finset α → Finset α)
    (bad : Finset α → Prop) (hi : ∀ T∈C, ∀ U∈C, bad T → bad U → f T=f U → T=U) :
    ∃ R : Family α, R⊆C ∧ R.card≤(C.image f).card ∧
      (∀ T∈C, ∃ U∈R, f U=f T) ∧ (∀ T∈C, bad T → T∈R) := by
  classical
  let keys := C.image f
  let g : Finset α → Finset α := fun v =>
    if h : ∃ T∈C, f T=v ∧ bad T then Classical.choose h
    else if h : ∃ T∈C, f T=v then Classical.choose h else ∅
  have hg : ∀ v∈keys, g v∈C ∧ f (g v)=v := by
    intro v hv
    have hex : ∃ T∈C, f T=v := Finset.mem_image.mp hv
    by_cases h : ∃ T∈C, f T=v ∧ bad T
    · have hs := Classical.choose_spec h
      simpa only [g,dif_pos h] using (And.intro hs.1 hs.2.1)
    · simpa only [g,dif_neg h,dif_pos hex] using Classical.choose_spec hex
  let R := keys.image g
  refine ⟨R,?_,Finset.card_image_le,?_,?_⟩
  · intro U hU
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hU
    exact (hg v hv).1
  · intro T hT
    have hv : f T∈keys := Finset.mem_image.mpr ⟨T,hT,rfl⟩
    exact ⟨g (f T),Finset.mem_image.mpr ⟨f T,hv,rfl⟩,(hg _ hv).2⟩
  · intro T hT hb
    have h : ∃ U∈C, f U=f T ∧ bad U := ⟨T,hT,rfl,hb⟩
    have hs := Classical.choose_spec h
    have he : Classical.choose h=T := hi _ hs.1 T hT hs.2.2 hb hs.2.1
    apply Finset.mem_image.mpr
    refine ⟨f T,Finset.mem_image.mpr ⟨T,hT,rfl⟩,?_⟩
    simpa only [g,dif_pos h] using he

/-- Exact four-way partition of the physical anchor-free rows. -/
theorem pool_partition_v19 (S : Family α) (X Y : Finset α) :
    let A := pureRowsV18 S X Y
    let B := pureRowsV18 S Y X
    let C0 := S.filter (fun T=>T⊆X∩Y)
    let J := jointEscapeV18 S X Y
    A.card+B.card+C0.card+J.card=S.card ∧
    A.card+J.card=(smallEscapeV18 S Y).card ∧
    B.card+J.card=(smallEscapeV18 S X).card := by
  classical
  dsimp only
  let SX := S.filter (fun T=>T⊆X)
  let BX := smallEscapeV18 S X
  let BY := smallEscapeV18 S Y
  let A := pureRowsV18 S X Y
  let B := pureRowsV18 S Y X
  let C0 := S.filter (fun T=>T⊆X∩Y)
  let J := jointEscapeV18 S X Y
  have hI : ∀ T : Finset α, T⊆X∩Y ↔ T⊆X ∧ T⊆Y := by
    intro T
    constructor
    · intro h
      exact ⟨fun b hb=>(Finset.mem_inter.mp (h hb)).1,fun b hb=>(Finset.mem_inter.mp (h hb)).2⟩
    · rintro ⟨h1,h2⟩ b hb
      exact Finset.mem_inter.mpr ⟨h1 hb,h2 hb⟩
  have h1 : SX.filter (fun T=>T⊆Y)=C0 := by
    ext T; simp only [SX,C0,Finset.mem_filter,hI]; tauto
  have h2 : SX.filter (fun T=>¬T⊆Y)=A := by
    ext T; simp only [SX,A,pureRowsV18,Finset.mem_filter]; tauto
  have h3 : BX.filter (fun T=>T⊆Y)=B := by
    ext T; simp only [BX,B,smallEscapeV18,pureRowsV18,Finset.mem_filter]; tauto
  have h4 : BX.filter (fun T=>¬T⊆Y)=J := by
    ext T; simp only [BX,J,jointEscapeV18,smallEscapeV18,Finset.mem_filter,Finset.mem_inter]; tauto
  have h5 : BY.filter (fun T=>T⊆X)=A := by
    ext T; simp only [BY,A,smallEscapeV18,pureRowsV18,Finset.mem_filter]; tauto
  have h6 : BY.filter (fun T=>¬T⊆X)=J := by
    ext T; simp only [BY,J,jointEscapeV18,smallEscapeV18,Finset.mem_filter,Finset.mem_inter]; tauto
  have hs := Finset.card_filter_add_card_filter_not (s:=S) (fun T=>T⊆X)
  change SX.card+BX.card=S.card at hs
  have hSX := Finset.card_filter_add_card_filter_not (s:=SX) (fun T=>T⊆Y)
  rw [h1,h2] at hSX
  have hBX := Finset.card_filter_add_card_filter_not (s:=BX) (fun T=>T⊆Y)
  rw [h3,h4] at hBX
  have hBY := Finset.card_filter_add_card_filter_not (s:=BY) (fun T=>T⊆X)
  rw [h5,h6] at hBY
  change A.card+B.card+C0.card+J.card=S.card ∧ A.card+J.card=BY.card ∧ B.card+J.card=BX.card
  omega

/-- Every confined key is pure on one side, or empty. -/
theorem confined_key_bound_v19 (S : Family α) (X Y : Finset α) :
    ((S\jointEscapeV18 S X Y).image (outsideCommonV18 X Y)).card ≤
      ((pureRowsV18 S X Y).image (outsideCommonV18 X Y)).card+
      ((pureRowsV18 S Y X).image (outsideCommonV18 X Y)).card+1 := by
  classical
  let C := S\jointEscapeV18 S X Y
  let f := outsideCommonV18 X Y
  let A := (pureRowsV18 S X Y).image f
  let B := (pureRowsV18 S Y X).image f
  have h : C.image f ⊆ A∪B∪({∅}:Family α) := by
    intro v hv
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hv
    have ht := Finset.mem_sdiff.mp hT
    by_cases hx : T⊆X <;> by_cases hy : T⊆Y
    · have hf : f T=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro b hb
        have h := Finset.mem_sdiff.mp hb
        exact h.2 (Finset.mem_inter.mpr ⟨hx h.1,hy h.1⟩)
      simp [hf]
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨T,by simp [pureRowsV18,ht.1,hx,hy],rfl⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨T,by simp [pureRowsV18,ht.1,hx,hy],rfl⟩))))
    · exact False.elim (ht.2 (by simp [jointEscapeV18,smallEscapeV18,ht.1,hx,hy]))
  have hc := Finset.card_le_card h
  have hu := Finset.card_union_add_card_inter A B
  have hv := Finset.card_union_add_card_inter (A∪B) ({∅}:Family α)
  simp only [Finset.card_singleton] at hv
  change (C.image f).card≤A.card+B.card+1
  omega

/-- The last geometric case D2, with no residual geometry hypothesis. -/
theorem small_common_residual_v19 : SmallCommonResidualV18 α := by
  classical
  intro K V x M X Y hx hd hK hE hXY hUC hsub hM hdet hxsmall hysmall hcsmall
  let E := column K x
  let S := K\E
  let J := jointEscapeV18 S X Y
  let C := S\J
  let A := pureRowsV18 S X Y
  let B := pureRowsV18 S Y X
  let C0 := S.filter (fun T=>T⊆X∩Y)
  let f := outsideCommonV18 X Y
  have hES : E⊆K := fun T hT=>(Finset.mem_filter.mp hT).1
  have he : E.card=2 := by change (column K x).card=2; rw [hE]; simp [hXY]
  have hS := Finset.card_sdiff_add_card_eq_card hES
  change S.card+E.card=K.card at hS
  have hs : S.card=V.card+4 := by omega
  have hSlarge : 8<S.card := by omega
  have hpartition := pool_partition_v19 S X Y
  change A.card+B.card+C0.card+J.card=S.card ∧
    A.card+J.card=(smallEscapeV18 S Y).card ∧ B.card+J.card=(smallEscapeV18 S X).card at hpartition
  have hsmallA : A.card+J.card≤8 := by rw [hpartition.2.1]; exact hysmall
  have hsmallB : B.card+J.card≤8 := by rw [hpartition.2.2]; exact hxsmall
  have hsum : A.card+B.card+C0.card+J.card=V.card+4 := hpartition.1.trans hs
  have hc : C0.card≤3 := hcsmall
  have hcounts := small_pool_counts_v15 hd hc hsmallA hsmallB hsum
  have hApos : 0<(A.image f).card := by
    obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<A.card by omega)
    exact Finset.card_pos.mpr ⟨f T,Finset.mem_image.mpr ⟨T,hT,rfl⟩⟩
  have hBpos : 0<(B.image f).card := by
    obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<B.card by omega)
    exact Finset.card_pos.mpr ⟨f T,Finset.mem_image.mpr ⟨T,hT,rfl⟩⟩
  have hprod : (A.image f).card*(B.image f).card≤J.card+1 := pure_projection_product_v18 hUC
  have hbudget := small_pool_fibre_budget_v15 hd hc hsmallA hsmallB hsum hApos hBpos
    (show (A.image f).card≤A.card from Finset.card_image_le)
    (show (B.image f).card≤B.card from Finset.card_image_le) hprod
  have hkey := confined_key_bound_v19 S X Y
  change (C.image f).card≤(A.image f).card+(B.image f).card+1 at hkey
  obtain ⟨R,hRC,hRcard,hcover,hbad⟩ := fibre_representatives_v19 C f
    (fun T=>¬PoolAssignedV15 K V x T) (by
      intro T hT U hU hbT hbU hTU
      exact common_fibre_unassigned_unique_v18 hE hSlarge hdet
        (Finset.mem_sdiff.mp hT).1 (Finset.mem_sdiff.mp hU).1 hbT hbU hTU)
  let P := E∪J∪R
  have hEP : E⊆P := fun T hT=>Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hT)))
  have hJP : J⊆P := fun T hT=>Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hT)))
  have hRP : R⊆P := fun T hT=>Finset.mem_union.mpr (Or.inr hT)
  have hP : P⊆K := by
    intro T hT
    rcases Finset.mem_union.mp hT with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact hES h
      · have hTS : T∈S := (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).1
        exact (Finset.mem_sdiff.mp hTS).1
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hRC h)).1).1
  have hPc : P.card≤13 := by
    have h1 := Finset.card_union_add_card_inter E J
    have h2 := Finset.card_union_add_card_inter (E∪J) R
    change (E∪J∪R).card≤13
    omega
  have hX : X∈E := by change X∈column K x; rw [hE]; simp
  have hY : Y∈E := by change Y∈column K x; rw [hE]; simp
  have hout : ∀ T∈K\P, T∈C := by
    intro T hT
    have ht := Finset.mem_sdiff.mp hT
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ht.1,fun h=>ht.2 (hEP h)⟩,fun h=>ht.2 (hJP h)⟩
  have hhit : ∀ b∈V, min 2 (freq K b)≤freq P b := by
    apply reserve_from_missed_v18 hP
    intro b hb hm
    obtain ⟨T,hT,hbT⟩ := hm
    have hTC := hout T hT
    have ht := Finset.mem_sdiff.mp hTC
    by_cases hi : b∈X∩Y
    · exact two_distinct_hits_v8 (hEP hX) (hEP hY) hXY (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2
    · obtain ⟨U,hUR,hUT⟩ := hcover T hTC
      have hbU : b∈U := by
        have h : b∈f U ↔ b∈f T := by rw [hUT]
        exact (show b∈U ↔ b∈T by simpa [f,outsideCommonV18,hi] using h).mpr hbT
      have hUS : U∈S := (Finset.mem_sdiff.mp (hRC hUR)).1
      by_cases hTX : T⊆X
      · exact two_distinct_hits_v8 (hEP hX) (hRP hUR)
          (fun eq=>(Finset.mem_sdiff.mp hUS).2 (eq ▸ hX)) (hTX hbT) hbU
      · have hTY : T⊆Y := by
          apply Classical.byContradiction; intro hn
          exact ht.2 (by simp [J,jointEscapeV18,smallEscapeV18,ht.1,hTX,hn])
        exact two_distinct_hits_v8 (hEP hY) (hRP hUR)
          (fun eq=>(Finset.mem_sdiff.mp hUS).2 (eq ▸ hY)) (hTY hbT) hbU
  have hall : ∀ T∈K\P, PoolAssignedV15 K V x T := by
    intro T hT
    apply Classical.byContradiction; intro hn
    exact (Finset.mem_sdiff.mp hT).2 (hRP (hbad T (hout T hT) hn))
  have hcK := Finset.card_sdiff_add_card_eq_card hP
  obtain ⟨Q,hQ,hQc⟩ := select_card_subset_v6 (K\P) 3 (by omega)
  exact ⟨P,Q,hP,hQ,hQc,hhit,fun T hT=>hall T (hQ hT)⟩

/-- Candidate large-dimension theorem now needs only the three-hit
support theorem, not any exception-pool existence assumption. -/
theorem pool_existence_v19 : PoolExistenceV15 α :=
  pool_existence_from_small_common_v18 small_common_residual_v19

/-- Conditional main wrapper; the twelve-element theorem, the universal
three-hit support bridge, and all terminal branches remain explicit. -/
theorem target78_from_v19_obligations (small : SmallGround12 α)
    (support : ThreeHitSupportV14 α) (terminals : MasterTerminalObligations α) : Target78 α :=
  target78_from_v18_obligations small support small_common_residual_v19 terminals

#print axioms small_common_residual_v19
#print axioms pool_existence_v19
#print axioms target78_from_v19_obligations
end Frankl78
