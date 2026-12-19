import Frankl78.HighOffsetRefinement


namespace Frankl78
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- A projected fibre has at most 2^(|V|-|W|) physical rows. -/
theorem projected_fibre_bound_v9 {K : Family α} {V W s : Finset α}
    (hW : W ⊆ V)
    (hdet : ∀ T ∈ K, ∀ U ∈ K, (∀ b ∈ V, b ∈ T ↔ b ∈ U) → T = U) :
    (K.filter (fun T => T ∩ W = s)).card ≤ 2 ^ (V.card - W.card) := by
  classical
  let G := K.filter (fun T => T ∩ W = s)
  let f : Finset α → Finset α := fun T => T ∩ (V \ W)
  have hi : Set.InjOn f (↑G : Set (Finset α)) := by
    intro T hT U hU he
    have ht := Finset.mem_filter.mp (show T ∈ G from hT)
    have hu := Finset.mem_filter.mp (show U ∈ G from hU)
    apply hdet T ht.1 U hu.1
    intro b hb
    by_cases hw : b ∈ W
    · have h : b ∈ T ∩ W ↔ b ∈ U ∩ W := by rw [ht.2, hu.2]
      simpa [Finset.mem_inter, hw] using h
    · have h : b ∈ f T ↔ b ∈ f U := by rw [he]
      simpa [f, Finset.mem_inter, Finset.mem_sdiff, hb, hw] using h
  have hsub : G.image f ⊆ (V \ W).powerset := by
    intro T hT
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_powerset.mpr (fun b hb => (Finset.mem_inter.mp hb).2)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hi, Finset.card_powerset] at hc
  have hs := Finset.card_sdiff_add_card_eq_card hW
  have he : (V \ W).card = V.card - W.card := by omega
  simpa [G,he] using hc

/-- An exception whose projection is below coatom rank has a maximal
representative of the same projection containing every zero row. -/
theorem low_exception_fixed_v9 {H E Z : Family α} {W s : Finset α} {x : α}
    (hH : UC H) (hE : E ⊆ H) (hZ : Z ⊆ H)
    (hxE : ∀ X ∈ E, x ∈ X) (hz : ∀ T ∈ Z, T ∩ W = ∅)
    (hpart : ∀ U ∈ H, x ∈ U → U ∈ E ∨ W.card ≤ (U ∩ W).card + 1)
    (hs : s ∈ E.image (fun T => T ∩ W)) (hlow : s.card + 1 < W.card) :
    ∃ X ∈ E, X ∩ W = s ∧ ∀ T ∈ Z, T ⊆ X := by
  classical
  obtain ⟨Y,hY,hYs⟩ := Finset.mem_image.mp hs
  let G := E.filter (fun U => U ∩ W = s)
  have hYG : Y ∈ G := Finset.mem_filter.mpr ⟨hY,hYs⟩
  obtain ⟨X,hX,_⟩ := maximal_above_v8 hYG
  have hXG := max_mem_v8 hX
  have hXE := Finset.mem_filter.mp hXG
  refine ⟨X,hXE.1,hXE.2,?_⟩
  intro T hT
  have hJ := hH X (hE hXE.1) T (hZ hT)
  have hp : (X ∪ T) ∩ W = s := by
    ext b
    have hx : b ∈ X ∩ W ↔ b ∈ s := by rw [hXE.2]
    have ht : ¬ (b ∈ T ∧ b ∈ W) := by
      intro h
      have h' : b ∈ T ∩ W := Finset.mem_inter.mpr h
      rw [hz T hT] at h'
      simpa using h'
    simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢
    tauto
  have hxJ : x ∈ X ∪ T := Finset.mem_union.mpr (Or.inl (hxE X hXE.1))
  have hJE : X ∪ T ∈ E := by
    rcases hpart (X ∪ T) hJ hxJ with h | h
    · exact h
    · rw [hp] at h
      omega
  have hJG : X ∪ T ∈ G := Finset.mem_filter.mpr ⟨hJE,hp⟩
  unfold MaxRows at hX
  have he := (Finset.mem_filter.mp hX).2 (X ∪ T) hJG
    (fun b hb => Finset.mem_union.mpr (Or.inl hb))
  intro b hb
  rw [he]
  exact Finset.mem_union.mpr (Or.inr hb)

/-- If every containment pattern contains C, the free pattern bits are
exactly bounded by |E|-|C|. -/
theorem fixed_pattern_bound_v9 {Z E C : Family α} {P : Finset α → Family α}
    (hC : C ⊆ E) (hP : ∀ T ∈ Z, C ⊆ P T ∧ P T ⊆ E)
    (hinj : Set.InjOn P (↑Z : Set (Finset α))) :
    Z.card ≤ 2 ^ (E.card - C.card) := by
  classical
  let f := fun T => P T \ C
  have hi : Set.InjOn f (↑Z : Set (Finset α)) := by
    intro T ht U hu he
    apply hinj ht hu
    ext X
    by_cases hx : X ∈ C
    · exact iff_of_true ((hP T ht).1 hx) ((hP U hu).1 hx)
    · have hh : X ∈ f T ↔ X ∈ f U := by rw [he]
      simpa [f,Finset.mem_sdiff,hx] using hh
  have hs : Z.image f ⊆ (E \ C).powerset := by
    intro G hG
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hG
    apply Finset.mem_powerset.mpr
    intro X hX
    have h := Finset.mem_sdiff.mp hX
    exact Finset.mem_sdiff.mpr ⟨(hP T hT).2 h.1,h.2⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi, Finset.card_powerset] at hc
  have hh := Finset.card_sdiff_add_card_eq_card hC
  have he : (E \ C).card = E.card - C.card := by omega
  simpa [he] using hc

/-- Select one physical exception for each distinct low-rank projected
mask. Distinct masks give distinct physical rows, even if other
exception projections coincide. -/
theorem low_mask_pattern_bound_v9 {Z E D : Family α} {W : Finset α}
    {chooseRow : Finset α → Finset α}
    (hsel : ∀ s ∈ D, chooseRow s ∈ E ∧ chooseRow s ∩ W = s ∧
       ∀ T ∈ Z, T ⊆ chooseRow s)
    (hinj : Set.InjOn (fun T => E.filter (fun X => T ⊆ X))
       (↑Z : Set (Finset α))) :
    Z.card ≤ 2 ^ (E.card - D.card) := by
  classical
  let C := D.image chooseRow
  have hi : Set.InjOn chooseRow (↑D : Set (Finset α)) := by
    intro s hs t ht he
    calc
      s = chooseRow s ∩ W := (hsel s hs).2.1.symm
      _ = chooseRow t ∩ W := by rw [he]
      _ = t := (hsel t ht).2.1
  have hC : C ⊆ E := by
    intro X hX
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hX
    exact (hsel s hs).1
  have hcc : C.card = D.card := Finset.card_image_of_injOn hi
  have hh := fixed_pattern_bound_v9 (P := fun T => E.filter (fun X => T ⊆ X)) hC
    (by
      intro T hT
      constructor
      · intro X hX
        obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hX
        exact Finset.mem_filter.mpr ⟨(hsel s hs).1,(hsel s hs).2.2 T hT⟩
      · intro X hX
        exact (Finset.mem_filter.mp hX).1) hinj
  simpa [hcc] using hh

#print axioms projected_fibre_bound_v9
#print axioms low_exception_fixed_v9
#print axioms fixed_pattern_bound_v9
#print axioms low_mask_pattern_bound_v9
end Frankl78
