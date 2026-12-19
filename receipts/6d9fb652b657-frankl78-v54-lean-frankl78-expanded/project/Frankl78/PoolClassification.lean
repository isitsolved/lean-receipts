import Frankl78.PoolSmall

/-! V18: exhaustive case split for the last large-dimension offset. Only
the two-small-singleton-pools, small-common-part geometry is still an
explicit input. No theorem here has been elaborated or kernel checked. -/
namespace Frankl78
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {α : Type*} [DecidableEq α]

/-- Escape-pool shapes for one exception. -/
theorem singleton_pool_shape_v18 {K : Family α} {x w : α} {X : Finset α}
    (hE : column K x=({X}:Family α)) :
    escapePoolV15 K x w=K\column K x ∨
    escapePoolV15 K x w=smallEscapeV18 (K\column K x) X := by
  classical
  by_cases hw : w∈X
  · left
    apply shared_guard_pool_v15
    intro Y hY
    rw [hE] at hY
    have eq := Finset.mem_singleton.mp hY
    simpa [eq] using hw
  · right
    have hX : X∈column K x := by rw [hE]; simp
    ext T
    rw [mem_escape_pool_v15]
    simp only [smallEscapeV18,Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · rintro ⟨hT,hxt,hp⟩
      exact ⟨⟨hT,fun h=>hxt (Finset.mem_filter.mp h).2⟩,hp X hX hw⟩
    · rintro ⟨⟨hT,hxt⟩,hnot⟩
      refine ⟨hT,fun h=>hxt (Finset.mem_filter.mpr ⟨hT,h⟩),?_⟩
      intro Y hY hwY hTY
      rw [hE] at hY
      exact hnot ((Finset.mem_singleton.mp hY) ▸ hTY)

/-- All possible guard pools for two exceptions: the full proper layer,
either singleton escape pool, or their intersection. -/
theorem pair_pool_shape_v18 {K : Family α} {x w : α} {X Y : Finset α}
    (hE : column K x=({X,Y}:Family α)) :
    escapePoolV15 K x w=K\column K x ∨
    escapePoolV15 K x w=smallEscapeV18 (K\column K x) X ∨
    escapePoolV15 K x w=smallEscapeV18 (K\column K x) Y ∨
    escapePoolV15 K x w=jointEscapeV18 (K\column K x) X Y := by
  classical
  have hmem : ∀ U, U∈column K x ↔ U=X ∨ U=Y := by intro U; rw [hE]; simp
  have hX : X∈column K x := (hmem X).mpr (Or.inl rfl)
  have hY : Y∈column K x := (hmem Y).mpr (Or.inr rfl)
  by_cases hx : w∈X <;> by_cases hy : w∈Y
  · left
    apply shared_guard_pool_v15
    intro U hU
    rcases (hmem U).mp hU with eq|eq
    · simpa [eq] using hx
    · simpa [eq] using hy
  · right; right; left
    ext T
    rw [mem_escape_pool_v15]
    simp only [smallEscapeV18,Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · rintro ⟨hT,hxt,hp⟩
      exact ⟨⟨hT,fun h=>hxt (Finset.mem_filter.mp h).2⟩,hp Y hY hy⟩
    · rintro ⟨⟨hT,hxt⟩,hnot⟩
      refine ⟨hT,fun h=>hxt (Finset.mem_filter.mpr ⟨hT,h⟩),?_⟩
      intro U hU hwU hTU
      rcases (hmem U).mp hU with eq|eq
      · exact hwU (eq.symm ▸ hx)
      · exact hnot (eq ▸ hTU)
  · right; left
    ext T
    rw [mem_escape_pool_v15]
    simp only [smallEscapeV18,Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · rintro ⟨hT,hxt,hp⟩
      exact ⟨⟨hT,fun h=>hxt (Finset.mem_filter.mp h).2⟩,hp X hX hx⟩
    · rintro ⟨⟨hT,hxt⟩,hnot⟩
      refine ⟨hT,fun h=>hxt (Finset.mem_filter.mpr ⟨hT,h⟩),?_⟩
      intro U hU hwU hTU
      rcases (hmem U).mp hU with eq|eq
      · exact hnot (eq ▸ hTU)
      · exact hwU (eq.symm ▸ hy)
  · right; right; right
    ext T
    rw [mem_escape_pool_v15]
    simp only [jointEscapeV18,smallEscapeV18,Finset.mem_inter,Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · rintro ⟨hT,hxt,hp⟩
      have ht : T∈K ∧ T∉column K x := ⟨hT,fun h=>hxt (Finset.mem_filter.mp h).2⟩
      exact ⟨⟨ht,hp X hX hx⟩,⟨ht,hp Y hY hy⟩⟩
    · rintro ⟨⟨⟨hT,hxt⟩,hnX⟩,⟨_,hnY⟩⟩
      refine ⟨hT,fun h=>hxt (Finset.mem_filter.mpr ⟨hT,h⟩),?_⟩
      intro U hU hwU hTU
      rcases (hmem U).mp hU with eq|eq
      · exact hnX (eq ▸ hTU)
      · exact hnY (eq ▸ hTU)

/-- Exact residual geometry D2: both singleton pools small and at most
three rows confined to both exceptions. -/
def SmallCommonResidualV18 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (K : Family α) (V : Finset α) (x : α) (M X Y : Finset α),
    x∈V → 10≤V.card → K.card=V.card+6 → column K x=({X,Y}:Family α) → X≠Y →
    UC (insert M (K\column K x)) → (∀ T∈K\column K x, T⊆M) → M∉K\column K x →
    (∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U) →
    (smallEscapeV18 (K\column K x) X).card≤8 →
    (smallEscapeV18 (K\column K x) Y).card≤8 →
    ((K\column K x).filter (fun T=>T⊆X∩Y)).card≤3 → ReserveResultV18 K V x

/-- A finite set of at most two exceptions has the three advertised shapes. -/
theorem exception_shapes_v18 (E : Family α) (he : E.card≤2) :
    E=∅ ∨ (∃ X, E={X}) ∨ (∃ X Y, X≠Y ∧ E={X,Y}) := by
  classical
  by_cases h0 : E.Nonempty
  · obtain ⟨X,hX⟩ := h0
    by_cases h1 : E⊆({X}:Family α)
    · right; left
      refine ⟨X,Finset.Subset.antisymm h1 ?_⟩
      intro T hT
      simpa [Finset.mem_singleton.mp hT] using hX
    · have h : ∃ Y∈E, Y≠X := by
        apply Classical.byContradiction; intro hn
        push_neg at hn
        apply h1
        intro Y hY
        simp [hn Y hY]
      obtain ⟨Y,hY,hYX⟩ := h
      right; right
      refine ⟨X,Y,hYX.symm,Finset.Subset.antisymm ?_ ?_⟩
      · intro T hT
        apply Classical.byContradiction; intro hn
        have htx : T≠X := fun eq=>hn (by simp [eq])
        have hty : T≠Y := fun eq=>hn (by simp [eq])
        have hsub : ({T,X,Y}:Family α)⊆E := by
          intro U hU
          simp only [Finset.mem_insert,Finset.mem_singleton] at hU
          rcases hU with eq|eq|eq
          · simpa [eq] using hT
          · simpa [eq] using hX
          · simpa [eq] using hY
        have hc := Finset.card_le_card hsub
        simp [htx,hty,hYX.symm] at hc
        omega
      · intro T hT
        simp only [Finset.mem_insert,Finset.mem_singleton] at hT
        rcases hT with eq|eq
        · simpa [eq] using hX
        · simpa [eq] using hY
  · left; exact Finset.not_nonempty_iff_eq_empty.mp h0

/-- Classify all actual exception pools, leaving only D2. -/
theorem pool_existence_from_small_common_v18 (residual : SmallCommonResidualV18 α) : PoolExistenceV15 α := by
  classical
  intro K V x M hx hd hK he hUC hsub hM hdet
  let E := column K x
  let S := K\E
  have hKs : 16≤K.card := by omega
  have hE : E⊆K := fun T hT=>(Finset.mem_filter.mp hT).1
  have hSc := Finset.card_sdiff_add_card_eq_card hE
  change S.card+E.card=K.card at hSc
  have hEc : E.card≤2 := he
  have hS : 8<S.card := by omega
  have hnone : (∀ w∈V, w≠x → (escapePoolV15 K x w).card=0 ∨ 8<(escapePoolV15 K x w).card) →
      ReserveResultV18 K V x := by
    intro hlarge
    apply no_small_pool_reserve_v15 hKs he hUC hsub hM hdet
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
    by_cases hb : (smallEscapeV18 S X).Nonempty ∧ (smallEscapeV18 S X).card≤8
    · apply one_small_pool_v18 hKs he hX hUC hsub hdet hb.1 hb.2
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
    by_cases hxsmall : (smallEscapeV18 S X).card≤8 <;> by_cases hysmall : (smallEscapeV18 S Y).card≤8
    · by_cases hc : 4≤(S.filter (fun T=>T⊆X∩Y)).card
      · exact common_part_reserve_v15 h2 hXY hS hdet hc
      · exact residual K V x M X Y hx hd hK h2 hXY hUC hsub hM hdet hxsmall hysmall (by dsimp only [S,E] at hc; omega)
    · by_cases hn : (smallEscapeV18 S X).Nonempty
      · apply one_small_pool_v18 hKs he hX hUC hsub hdet hn hxsmall
        intro U hU hne
        have eq := (hmem U hU).resolve_left hne
        simpa [eq] using (show 8<(smallEscapeV18 S Y).card by omega)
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
      · apply one_small_pool_v18 hKs he hY hUC hsub hdet hn hysmall
        intro U hU hne
        have eq := (hmem U hU).resolve_right hne
        simpa [eq] using (show 8<(smallEscapeV18 S X).card by omega)
      · have h0 : (smallEscapeV18 S Y).card=0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hn]
        have hj : (jointEscapeV18 S X Y).card=0 := by have hh := Finset.card_le_card hJY; omega
        apply hnone
        intro w hw hne
        rcases pair_pool_shape_v18 (K:=K) (x:=x) (w:=w) h2 with h|h|h|h <;> rw [h]
        · exact Or.inr hS
        · exact Or.inr (Nat.lt_of_not_ge hxsmall)
        · exact Or.inl h0
        · exact Or.inl hj
    · by_cases hb : (jointEscapeV18 S X Y).Nonempty ∧ (jointEscapeV18 S X Y).card≤8
      · apply small_joint_pool_v18 hKs he hX hY hXY hUC hsub hdet ?_ hb.1 hb.2
        intro U hU
        rcases hmem U hU with eq|eq
        · simpa [eq] using (show 8<(smallEscapeV18 S X).card by omega)
        · simpa [eq] using (show 8<(smallEscapeV18 S Y).card by omega)
      · apply hnone
        intro w hw hne
        rcases pair_pool_shape_v18 (K:=K) (x:=x) (w:=w) h2 with h|h|h|h <;> rw [h]
        · exact Or.inr hS
        · exact Or.inr (Nat.lt_of_not_ge hxsmall)
        · exact Or.inr (Nat.lt_of_not_ge hysmall)
        · by_cases hz : (jointEscapeV18 S X Y).Nonempty
          · right; apply Classical.byContradiction; intro hle; exact hb ⟨hz,Nat.le_of_not_gt hle⟩
          · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hz))

/-- Main-theorem wrapper with D2 exposed instead of all pool geometry.
The q=3 finite checker bridge, twelve-element theorem and terminal
branches remain independent inputs. -/
theorem target78_from_v18_obligations
    (small : SmallGround12 α) (support : ThreeHitSupportV14 α)
    (residual : SmallCommonResidualV18 α) (terminals : MasterTerminalObligations α) : Target78 α := by
  exact target78_from_v17_obligations small support (pool_existence_from_small_common_v18 residual) terminals

#print axioms pool_existence_from_small_common_v18
#print axioms target78_from_v18_obligations
end Frankl78
