import Frankl78.SmallGuardV49

/-! Three assigned rows exist outside the reserve for dimensions at least nine. -/
namespace Frankl78
open scoped Classical
set_option maxHeartbeats 2200000
variable {α : Type*} [DecidableEq α]

def SmallCommonResidualV49 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (K : Family α) (V : Finset α) (x : α) (M X Y : Finset α),
    x∈V → 9≤V.card → K.card=V.card+6 → column K x=({X,Y}:Family α) → X≠Y →
    UC (insert M (K\column K x)) → (∀ T∈K\column K x, T⊆M) → M∉K\column K x →
    (∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U) →
    (smallEscapeV18 (K\column K x) X).card≤7 →
    (smallEscapeV18 (K\column K x) Y).card≤7 →
    ((K\column K x).filter (fun T=>T⊆X∩Y)).card≤3 → ReserveResultV49 K V x
theorem pool_existence_from_small_common_v49 (residual : SmallCommonResidualV49 α) : PoolExistenceV49 α := by
  classical
  intro K V x M hx hd hK he hUC hsub hM hdet
  let E := column K x
  let S := K\E
  have hKs : 15≤K.card := by omega
  have hE : E⊆K := fun T hT=>(Finset.mem_filter.mp hT).1
  have hSc := Finset.card_sdiff_add_card_eq_card hE
  change S.card+E.card=K.card at hSc
  have hEc : E.card≤2 := he
  have hS : 7<S.card := by omega
  have hnone : (∀ w∈V, w≠x → (escapePoolV15 K x w).card=0 ∨ 7<(escapePoolV15 K x w).card) →
      ReserveResultV49 K V x := by
    intro hlarge
    apply no_small_pool_reserve_v49 hKs he hUC hsub hM hdet
    intro T hT w hw hne hp
    rcases hlarge w hw hne with h|h
    · exact False.elim ((Finset.not_nonempty_iff_eq_empty.mpr (Finset.card_eq_zero.mp h)) ⟨T,hp⟩)
    · exact h
  rcases exception_shapes_v18 E hEc with h0|⟨X,h1⟩|⟨X,Y,hXY,h2⟩
  · apply hnone
    intro w hw hne
    right
    have hs : escapePoolV15 K x w=S := by
      apply shared_guard_pool_v15
      intro U hU
      change U∈E at hU
      simp [h0] at hU
    rw [hs]; exact hS
  · have hX : X∈column K x := by change X∈E; rw [h1]; simp
    by_cases hb : (smallEscapeV18 S X).Nonempty ∧ (smallEscapeV18 S X).card≤7
    · apply one_small_pool_v49 hKs he hX hUC hsub hdet hb.1 hb.2
      intro Y hY hne
      change Y∈E at hY
      rw [h1] at hY
      exact False.elim (hne (Finset.mem_singleton.mp hY))
    · apply hnone
      intro w hw hn
      rcases singleton_pool_shape_v18 (K:=K) (x:=x) (w:=w) h1 with h|h
      · rw [h]; right; exact hS
      · rw [h]
        by_cases hz : (smallEscapeV18 S X).Nonempty
        · right; apply Classical.byContradiction; intro hle; exact hb ⟨hz,Nat.le_of_not_gt hle⟩
        · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hz))
  · have hX : X∈column K x := by change X∈E; rw [h2]; simp
    have hY : Y∈column K x := by change Y∈E; rw [h2]; simp
    have hmem : ∀ U∈column K x, U=X ∨ U=Y := by
      intro U hU; change U∈E at hU; rw [h2] at hU; simpa using hU
    have hJX : jointEscapeV18 S X Y⊆smallEscapeV18 S X := by
      intro T hT; exact (Finset.mem_inter.mp hT).1
    have hJY : jointEscapeV18 S X Y⊆smallEscapeV18 S Y := by
      intro T hT; exact (Finset.mem_inter.mp hT).2
    by_cases hxsmall : (smallEscapeV18 S X).card≤7 <;> by_cases hysmall : (smallEscapeV18 S Y).card≤7
    · by_cases hc : 4≤(S.filter (fun T=>T⊆X∩Y)).card
      · exact common_part_reserve_v49 h2 hXY hS hdet hc
      · exact residual K V x M X Y hx hd hK h2 hXY hUC hsub hM hdet hxsmall hysmall (by dsimp only [S,E] at hc; omega)
    · by_cases hn : (smallEscapeV18 S X).Nonempty
      · apply one_small_pool_v49 hKs he hX hUC hsub hdet hn hxsmall
        intro U hU hne
        have eq := (hmem U hU).resolve_left hne
        simpa [eq] using (show 7<(smallEscapeV18 S Y).card by omega)
      · have h0 : (smallEscapeV18 S X).card=0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hn]
        have hj : (jointEscapeV18 S X Y).card=0 := by have hh := Finset.card_le_card hJX; omega
        apply hnone
        intro w hw hne
        rcases pair_pool_shape_v18 (K:=K) (x:=x) (w:=w) h2 with h|h|h|h <;> rw [h]
        · exact Or.inr hS
        · exact Or.inl h0
        · exact Or.inr (Nat.lt_of_not_ge hysmall)
        · exact Or.inl hj
    · by_cases hn : (smallEscapeV18 S Y).Nonempty
      · apply one_small_pool_v49 hKs he hY hUC hsub hdet hn hysmall
        intro U hU hne
        have eq := (hmem U hU).resolve_right hne
        simpa [eq] using (show 7<(smallEscapeV18 S X).card by omega)
      · have h0 : (smallEscapeV18 S Y).card=0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hn]
        have hj : (jointEscapeV18 S X Y).card=0 := by have hh := Finset.card_le_card hJY; omega
        apply hnone
        intro w hw hne
        rcases pair_pool_shape_v18 (K:=K) (x:=x) (w:=w) h2 with h|h|h|h <;> rw [h]
        · exact Or.inr hS
        · exact Or.inr (Nat.lt_of_not_ge hxsmall)
        · exact Or.inl h0
        · exact Or.inl hj
    · by_cases hb : (jointEscapeV18 S X Y).Nonempty ∧ (jointEscapeV18 S X Y).card≤7
      · apply small_joint_pool_v49 hKs he hX hY hXY hUC hsub hdet ?_ hb.1 hb.2
        intro U hU
        rcases hmem U hU with eq|eq
        · simpa [eq] using (show 7<(smallEscapeV18 S X).card by omega)
        · simpa [eq] using (show 7<(smallEscapeV18 S Y).card by omega)
      · apply hnone
        intro w hw hne
        rcases pair_pool_shape_v18 (K:=K) (x:=x) (w:=w) h2 with h|h|h|h <;> rw [h]
        · exact Or.inr hS
        · exact Or.inr (Nat.lt_of_not_ge hxsmall)
        · exact Or.inr (Nat.lt_of_not_ge hysmall)
        · by_cases hz : (jointEscapeV18 S X Y).Nonempty
          · right; apply Classical.byContradiction; intro hle; exact hb ⟨hz,Nat.le_of_not_gt hle⟩
          · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hz))

theorem common_fibre_unassigned_unique_v49 {K : Family α} {V : Finset α}
    {x : α} {X Y T U : Finset α} (hE : column K x=({X,Y}:Family α))
    (hS : 7<(K\column K x).card)
    (hdet : ∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U)
    (hT : T∈K\column K x) (hU : U∈K\column K x)
    (hbadT : ¬PoolAssignedV49 K V x T) (hbadU : ¬PoolAssignedV49 K V x U)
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
      exact shared_unassigned_agree_v49 hb hbx hsh hS hT hU hbadT hbadU
    · have hh : b∈outsideCommonV18 X Y T ↔ b∈outsideCommonV18 X Y U := by rw [hf]
      simpa [outsideCommonV18,hi] using hh
theorem small_common_residual_v49 : SmallCommonResidualV49 α := by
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
  have hSlarge : 7<S.card := by omega
  have hpartition := pool_partition_v19 S X Y
  change A.card+B.card+C0.card+J.card=S.card ∧
    A.card+J.card=(smallEscapeV18 S Y).card ∧ B.card+J.card=(smallEscapeV18 S X).card at hpartition
  have hsmallA : A.card+J.card≤7 := by rw [hpartition.2.1]; exact hysmall
  have hsmallB : B.card+J.card≤7 := by rw [hpartition.2.2]; exact hxsmall
  have hsum : A.card+B.card+C0.card+J.card=V.card+4 := hpartition.1.trans hs
  have hc : C0.card≤3 := hcsmall
  have hcounts := small_pool_counts_v49 hd hc hsmallA hsmallB hsum
  have hApos : 0<(A.image f).card := by
    obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<A.card by omega)
    exact Finset.card_pos.mpr ⟨f T,Finset.mem_image.mpr ⟨T,hT,rfl⟩⟩
  have hBpos : 0<(B.image f).card := by
    obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<B.card by omega)
    exact Finset.card_pos.mpr ⟨f T,Finset.mem_image.mpr ⟨T,hT,rfl⟩⟩
  have hprod : (A.image f).card*(B.image f).card≤J.card+1 := pure_projection_product_v18 hUC
  have hbudget := small_pool_fibre_budget_v49 hd hc hsmallA hsmallB hsum hApos hBpos
    (show (A.image f).card≤A.card from Finset.card_image_le)
    (show (B.image f).card≤B.card from Finset.card_image_le) hprod
  have hkey := confined_key_bound_v19 S X Y
  change (C.image f).card≤(A.image f).card+(B.image f).card+1 at hkey
  obtain ⟨R,hRC,hRcard,hcover,hbad⟩ := fibre_representatives_v19 C f
    (fun T=>¬PoolAssignedV49 K V x T) (by
      intro T hT U hU hbT hbU hTU
      exact common_fibre_unassigned_unique_v49 hE hSlarge hdet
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
  have hPc : P.card≤12 := by
    have h1 := Finset.card_union_add_card_inter E J
    have h2 := Finset.card_union_add_card_inter (E∪J) R
    change (E∪J∪R).card≤12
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
  have hall : ∀ T∈K\P, PoolAssignedV49 K V x T := by
    intro T hT
    apply Classical.byContradiction; intro hn
    exact (Finset.mem_sdiff.mp hT).2 (hRP (hbad T (hout T hT) hn))
  have hcK := Finset.card_sdiff_add_card_eq_card hP
  obtain ⟨Q,hQ,hQc⟩ := select_card_subset_v6 (K\P) 3 (by omega)
  exact ⟨P,Q,hP,hQ,hQc,hhit,fun T hT=>hall T (hQ hT)⟩

theorem weak_reserve_v49 : PoolExistenceV49 α := pool_existence_from_small_common_v49 small_common_residual_v49

end Frankl78
