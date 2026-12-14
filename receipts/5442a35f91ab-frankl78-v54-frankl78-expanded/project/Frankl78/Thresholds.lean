import Frankl78.Projection


namespace Frankl78
variable {α : Type*} [DecidableEq α]

/-- Build an upper bound inside a union-closed ambient family, by successive joins. -/
theorem exists_join_bound {H : Family α} (hU : UC H)
    (R : Finset α) (hR : R ∈ H) (S : Family α) :
    S ⊆ H → ∃ T ∈ H, R ⊆ T ∧ ∀ B ∈ S, B ⊆ T := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨R, hR, fun _ h => h, by simp⟩
  | @insert B S hBS ih =>
    intro hsub
    have hBH : B ∈ H := hsub (Finset.mem_insert.mpr (Or.inl rfl))
    have hSH : S ⊆ H := by
      intro C hC
      exact hsub (Finset.mem_insert.mpr (Or.inr hC))
    obtain ⟨T, hTH, hRT, hST⟩ := ih hSH
    refine ⟨T ∪ B, hU T hTH B hBH, ?_, ?_⟩
    · intro x hx
      exact Finset.mem_union.mpr (Or.inl (hRT hx))
    · intro C hC x hx
      rcases Finset.mem_insert.mp hC with he | hCS
      · subst C
        exact Finset.mem_union.mpr (Or.inr hx)
      · exact Finset.mem_union.mpr (Or.inl (hST C hCS hx))

/-- Threshold existence follows from closure of the nonempty absence subfamily. -/
theorem exists_threshold {H : Family α} (hU : UC H) (x : α)
    (hn : ∃ T ∈ H, x ∉ T) : ∃ R, Threshold H x R := by
  classical
  let S : Family α := H.filter (fun T => x ∉ T)
  have hS : UC S := by
    intro A hA B hB
    have ha := Finset.mem_filter.mp hA
    have hb := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨hU A ha.1 B hb.1, by simp [ha.2, hb.2]⟩
  obtain ⟨T, hTH, hxT⟩ := hn
  have hTS : T ∈ S := Finset.mem_filter.mpr ⟨hTH, hxT⟩
  obtain ⟨R, hRS, _, hmax⟩ := exists_join_bound hS T hTS S (fun _ h => h)
  have hr := Finset.mem_filter.mp hRS
  exact ⟨R, hr.1, hr.2, fun B hB hxB => hmax B (Finset.mem_filter.mpr ⟨hB, hxB⟩)⟩

/-- The entire absence ideal, not merely the greatest absent member. -/
theorem absent_iff_below_threshold {H : Family α} {x : α} {R T : Finset α}
    (hR : Threshold H x R) (hT : T ∈ H) : x ∉ T ↔ T ⊆ R := by
  exact ⟨hR.2.2 T hT, fun hsub hx => hR.2.1 (hsub hx)⟩

theorem threshold_unique {H : Family α} {x : α} {R S : Finset α}
    (hR : Threshold H x R) (hS : Threshold H x S) : R = S := by
  exact Finset.Subset.antisymm (hS.2.2 R hR.1 hR.2.1) (hR.2.2 S hS.1 hS.2.1)

/-- Comparing thresholds also compares upper occurrence columns. -/
theorem upper_column_transfer {H : Family α} {b c : α} {Rb Rc : Finset α}
    (hb : Threshold H b Rb) (hc : Threshold H c Rc) (hsub : Rc ⊆ Rb) :
    column H b ⊆ column H c := by
  intro T hT
  have ht := Finset.mem_filter.mp hT
  refine Finset.mem_filter.mpr ⟨ht.1, ?_⟩
  by_contra hnc
  exact hb.2.1 (hsub (hc.2.2 T ht.1 hnc ht.2))

/-- Strict threshold containment gives strictly larger upper frequency. -/
theorem threshold_strict_upper_freq {H : Family α} {b c : α} {Rb Rc : Finset α}
    (hb : Threshold H b Rb) (hc : Threshold H c Rc)
    (hsub : Rc ⊆ Rb) (hne : Rc ≠ Rb) : freq H b < freq H c := by
  classical
  have hcr : c ∈ Rb := by
    by_contra hn
    exact hne (Finset.Subset.antisymm hsub (hc.2.2 Rb hb.1 hn))
  have hmem : Rb ∈ column H c := Finset.mem_filter.mpr ⟨hb.1, hcr⟩
  have hsubset : column H b ⊆ (column H c).erase Rb := by
    intro T hT
    refine Finset.mem_erase.mpr ⟨?_, upper_column_transfer hb hc hsub hT⟩
    intro he
    subst T
    exact hb.2.1 (Finset.mem_filter.mp hT).2
  have hcard := Finset.card_le_card hsubset
  have herase : ((column H c).erase Rb).card + 1 = (column H c).card :=
    Finset.card_erase_add_one hmem
  change (column H b).card < (column H c).card
  omega

/-- Equality of thresholds forces equality of both physical occurrence columns. -/
theorem equal_thresholds_equal_columns {A H : Family α} {b c : α} {R : Finset α}
    (hAbs : Absorbs A H) (hb : Threshold H b R) (hc : Threshold H c R) :
    column H b = column H c ∧ column A b = column A c := by
  have hId : R ⊆ R := fun _ h => h
  constructor
  · exact Finset.Subset.antisymm (upper_column_transfer hb hc hId) (upper_column_transfer hc hb hId)
  · ext T
    constructor
    · intro hT
      have ht := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨ht.1, threshold_transfer hAbs hb hc hId T ht.1 ht.2⟩
    · intro hT
      have ht := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨ht.1, threshold_transfer hAbs hc hb hId T ht.1 ht.2⟩

/-- Tie-breaking in v21 Section 13.5: a maximizer of the lower frequency,
    then of the upper frequency, has a minimal selected threshold.
    Existence of the finite maximizer is separate from this implication. -/
theorem max_anchor_minimal_threshold {A H : Family α} (hAbs : Absorbs A H)
    (V : Finset α) (R : α → Finset α) (x : α) (hx : x ∈ V)
    (hR : ∀ b ∈ V, Threshold H b (R b))
    (hmax : ∀ b ∈ V, freq A b ≤ freq A x)
    (htie : ∀ b ∈ V, freq A b = freq A x → freq H b ≤ freq H x) :
    ∀ c ∈ V, R c ⊆ R x → R c = R x := by
  intro c hc hsub
  have hlo := threshold_frequency hAbs (hR x hx) (hR c hc) hsub
  have heq : freq A c = freq A x := le_antisymm (hmax c hc) hlo
  by_contra hn
  have hhi := threshold_strict_upper_freq (hR x hx) (hR c hc) hsub hn
  exact (not_lt_of_ge (htie c hc heq)) hhi

/-- Varying means both a positive and an absent upper member exist. -/
def Varies (H : Family α) (y : α) : Prop :=
  (∃ T ∈ H, y ∈ T) ∧ (∃ T ∈ H, y ∉ T)

/-- Every other varying coordinate remains nonconstant in the x-positive layer.
    This is an actual family of rows, before erasing x. -/
theorem positive_nonconstant {H : Family α} (hU : UC H)
    {V : Finset α} {R : α → Finset α} {x y : α}
    (hx : x ∈ V) (hy : y ∈ V) (hxy : y ≠ x)
    (hv : ∀ b ∈ V, Varies H b)
    (hR : ∀ b ∈ V, Threshold H b (R b))
    (hinj : ∀ b ∈ V, ∀ c ∈ V, R b = R c → b = c)
    (hmin : ∀ c ∈ V, R c ⊆ R x → R c = R x) :
    Varies (column H x) y := by
  obtain ⟨P, hPH, hxP⟩ := (hv x hx).1
  obtain ⟨Q, hQH, hyQ⟩ := (hv y hy).1
  refine ⟨⟨P ∪ Q, Finset.mem_filter.mpr ⟨hU P hPH Q hQH,
      Finset.mem_union.mpr (Or.inl hxP)⟩, Finset.mem_union.mpr (Or.inr hyQ)⟩, ?_⟩
  by_cases hxyR : x ∈ R y
  · exact ⟨R y, Finset.mem_filter.mpr ⟨(hR y hy).1, hxyR⟩, (hR y hy).2.1⟩
  · have hsub := (hR x hx).2.2 (R y) (hR y hy).1 hxyR
    exact False.elim (hxy (hinj y hy x hx (hmin y hy hsub)))

/-- If two columns agree in the positive layer and both are nonconstant there,
    then they agree in all of H. Any distinguishing row can be joined with
    a positive row omitting both coordinates. -/
theorem positive_alias_extends {H : Family α} (hU : UC H) {x y z : α}
    (hyn : ∃ T ∈ column H x, y ∉ T)
    (halias : ∀ T ∈ column H x, y ∈ T ↔ z ∈ T) : column H y = column H z := by
  obtain ⟨P, hP, hyP⟩ := hyn
  have hp := Finset.mem_filter.mp hP
  have hzP : z ∉ P := fun hz => hyP ((halias P hP).mpr hz)
  ext T
  constructor
  · intro hT
    have ht := Finset.mem_filter.mp hT
    have hj : P ∪ T ∈ column H x := Finset.mem_filter.mpr
      ⟨hU P hp.1 T ht.1, Finset.mem_union.mpr (Or.inl hp.2)⟩
    have hzj := (halias (P ∪ T) hj).mp (Finset.mem_union.mpr (Or.inr ht.2))
    rcases Finset.mem_union.mp hzj with hz | hz
    · exact False.elim (hzP hz)
    · exact Finset.mem_filter.mpr ⟨ht.1, hz⟩
  · intro hT
    have ht := Finset.mem_filter.mp hT
    have hj : P ∪ T ∈ column H x := Finset.mem_filter.mpr
      ⟨hU P hp.1 T ht.1, Finset.mem_union.mpr (Or.inl hp.2)⟩
    have hyj := (halias (P ∪ T) hj).mpr (Finset.mem_union.mpr (Or.inr ht.2))
    rcases Finset.mem_union.mp hyj with hy | hy
    · exact False.elim (hyP hy)
    · exact Finset.mem_filter.mpr ⟨ht.1, hy⟩

/-- Distinctness of upper columns implies distinctness of positive-layer
    columns when both coordinates other than the anchor remain varying. -/
theorem positive_columns_distinct {H : Family α} (hU : UC H) {x y z : α}
    (hv : Varies (column H x) y) (hdist : column H y ≠ column H z) :
    column (column H x) y ≠ column (column H x) z := by
  intro he
  apply hdist
  apply positive_alias_extends hU hv.2
  intro T hT
  constructor
  · intro hy
    have hmem : T ∈ column (column H x) y := Finset.mem_filter.mpr ⟨hT, hy⟩
    rw [he] at hmem
    exact (Finset.mem_filter.mp hmem).2
  · intro hz
    have hmem : T ∈ column (column H x) z := Finset.mem_filter.mpr ⟨hT, hz⟩
    rw [← he] at hmem
    exact (Finset.mem_filter.mp hmem).2

/-- Erasing the anchor preserves membership in each other coordinate. -/
theorem projected_positive_mem {H : Family α} {x y : α} (hy : y ≠ x)
    {T : Finset α} (hT : T ∈ column H x) :
    T.erase x ∈ upper H x ∧ (y ∈ T.erase x ↔ y ∈ T) := by
  exact ⟨Finset.mem_image.mpr ⟨T, hT, rfl⟩, by simp [Finset.mem_erase, hy]⟩

/-- The nonconstant-column condition survives erasing the anchor. -/
theorem projected_positive_varies {H : Family α} {x y : α} (hy : y ≠ x)
    (hv : Varies (column H x) y) : Varies (upper H x) y := by
  obtain ⟨⟨P,hP,hyP⟩,⟨Q,hQ,hyQ⟩⟩ := hv
  have hp := projected_positive_mem hy hP
  have hq := projected_positive_mem hy hQ
  exact ⟨⟨P.erase x,hp.1,hp.2.mpr hyP⟩,
    ⟨Q.erase x,hq.1,fun h => hyQ (hq.2.mp h)⟩⟩

/-- Distinctness also survives projection: compare the lifted row memberships. -/
theorem projected_positive_distinct {H : Family α} {x y z : α}
    (hy : y ≠ x) (hz : z ≠ x)
    (hd : column (column H x) y ≠ column (column H x) z) :
    column (upper H x) y ≠ column (upper H x) z := by
  intro he
  apply hd
  ext T
  constructor
  · intro ht
    have h := Finset.mem_filter.mp ht
    have hyT := projected_positive_mem hy h.1
    have hzT := projected_positive_mem hz h.1
    have hp : T.erase x ∈ column (upper H x) y := Finset.mem_filter.mpr ⟨hyT.1, hyT.2.mpr h.2⟩
    rw [he] at hp
    exact Finset.mem_filter.mpr ⟨h.1, hzT.2.mp (Finset.mem_filter.mp hp).2⟩
  · intro ht
    have h := Finset.mem_filter.mp ht
    have hyT := projected_positive_mem hy h.1
    have hzT := projected_positive_mem hz h.1
    have hp : T.erase x ∈ column (upper H x) z := Finset.mem_filter.mpr ⟨hzT.1, hzT.2.mpr h.2⟩
    rw [← he] at hp
    exact Finset.mem_filter.mpr ⟨h.1, hyT.2.mp (Finset.mem_filter.mp hp).2⟩

/-- Combined mathematical entrance to the positive-layer catalogue.
    Does not claim completeness of an external enumeration. -/
theorem positive_layer_entrance {A H : Family α} (hU : UC H) (hAbs : Absorbs A H)
    (V : Finset α) (R : α → Finset α) (x : α) (hx : x ∈ V)
    (hv : ∀ b ∈ V, Varies H b)
    (hR : ∀ b ∈ V, Threshold H b (R b))
    (hinj : ∀ b ∈ V, ∀ c ∈ V, R b = R c → b = c)
    (hcols : ∀ b ∈ V, ∀ c ∈ V, b ≠ c → column H b ≠ column H c)
    (hmax : ∀ b ∈ V, freq A b ≤ freq A x)
    (htie : ∀ b ∈ V, freq A b = freq A x → freq H b ≤ freq H x) :
    UC (upper H x) ∧ UC (lower H x) ∧ Absorbs (lower H x) (upper H x) ∧
    (upper H x).card = freq H x ∧
    (∀ y ∈ V.erase x, Varies (upper H x) y) ∧
    (∀ y ∈ V.erase x, ∀ z ∈ V.erase x, y ≠ z →
      column (upper H x) y ≠ column (upper H x) z) := by
  have hmin := max_anchor_minimal_threshold hAbs V R x hx hR hmax htie
  have hv' : ∀ y ∈ V.erase x, Varies (column H x) y := by
    intro y hy
    have hy' := Finset.mem_erase.mp hy
    exact positive_nonconstant hU hx hy'.2 hy'.1 hv hR hinj hmin
  refine ⟨upper_UC hU x, lower_UC hU x, cut_absorbs hU x, upper_card H x, ?_, ?_⟩
  · intro y hy
    exact projected_positive_varies (Finset.mem_erase.mp hy).1 (hv' y hy)
  · intro y hy z hz hne
    have hd := hcols y (Finset.mem_erase.mp hy).2 z (Finset.mem_erase.mp hz).2 hne
    exact projected_positive_distinct (Finset.mem_erase.mp hy).1 (Finset.mem_erase.mp hz).1
      (positive_columns_distinct hU (hv' y hy) hd)

/-- The finite maximum and tie-breaker used by the catalogue can be chosen. -/
theorem exists_lex_anchor (A H : Family α) (V : Finset α) (hV : V.Nonempty) :
    ∃ x ∈ V, (∀ b ∈ V, freq A b ≤ freq A x) ∧
      (∀ b ∈ V, freq A b = freq A x → freq H b ≤ freq H x) := by
  classical
  obtain ⟨a,ha,hamax⟩ := Finset.exists_max_image V (freq A) hV
  let W := V.filter (fun b => freq A b = freq A a)
  have hW : W.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨x,hx,hxmax⟩ := Finset.exists_max_image W (freq H) hW
  have hx' := Finset.mem_filter.mp hx
  refine ⟨x,hx'.1,?_,?_⟩
  · intro b hb
    rw [hx'.2]
    exact hamax b hb
  · intro b hb he
    apply hxmax b
    exact Finset.mem_filter.mpr ⟨hb,he.trans hx'.2⟩

/-- The actual cut is sufficient to recover equality of original columns. -/
theorem layers_determine_columns {F : Family α} {z b c : α}
    (hb : b ≠ z) (hc : c ≠ z)
    (hL : column (lower F z) b = column (lower F z) c)
    (hH : column (upper F z) b = column (upper F z) c) :
    column F b = column F c := by
  have hiff : ∀ T ∈ F, b ∈ T ↔ c ∈ T := by
    intro T hTF
    by_cases hz : z ∈ T
    · have hP : T.erase z ∈ upper F z := Finset.mem_image.mpr
        ⟨T, Finset.mem_filter.mpr ⟨hTF,hz⟩,rfl⟩
      constructor
      · intro ht
        have hm : T.erase z ∈ column (upper F z) b := Finset.mem_filter.mpr
          ⟨hP,Finset.mem_erase.mpr ⟨hb,ht⟩⟩
        rw [hH] at hm
        exact (Finset.mem_erase.mp (Finset.mem_filter.mp hm).2).2
      · intro ht
        have hm : T.erase z ∈ column (upper F z) c := Finset.mem_filter.mpr
          ⟨hP,Finset.mem_erase.mpr ⟨hc,ht⟩⟩
        rw [← hH] at hm
        exact (Finset.mem_erase.mp (Finset.mem_filter.mp hm).2).2
    · have hP : T ∈ lower F z := Finset.mem_filter.mpr ⟨hTF,hz⟩
      constructor
      · intro ht
        have hm : T ∈ column (lower F z) b := Finset.mem_filter.mpr ⟨hP,ht⟩
        rw [hL] at hm
        exact (Finset.mem_filter.mp hm).2
      · intro ht
        have hm : T ∈ column (lower F z) c := Finset.mem_filter.mpr ⟨hP,ht⟩
        rw [← hL] at hm
        exact (Finset.mem_filter.mp hm).2
  ext T
  constructor
  · intro ht
    have hm := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hm.1,(hiff T hm.1).mp hm.2⟩
  · intro ht
    have hm := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hm.1,(hiff T hm.1).mpr hm.2⟩

/-- Thresholds of distinct active varying labels in an actual support-minimal
    cut cannot coincide. This discharges a premise of the positive-layer lemma. -/
theorem cut_threshold_distinct {F : Family α} (hS : StrictCounterexample F)
    (hM : SupportMinimal F) {z b c : α} {Rb Rc : Finset α}
    (hb : b ≠ z) (hc : c ≠ z) (hbA : Active F b) (hne : b ≠ c)
    (hRb : Threshold (upper F z) b Rb) (hRc : Threshold (upper F z) c Rc) : Rb ≠ Rc := by
  intro he
  subst Rc
  have h := equal_thresholds_equal_columns (cut_absorbs hS.1 z) hRb hRc
  exact no_duplicate_active_columns hS hM hbA hne (layers_determine_columns hb hc h.2 h.1)

/-- Equal upper occurrence columns give equal thresholds, since both
    absence families then have the same greatest member. -/
theorem equal_upper_columns_equal_thresholds {H : Family α} {b c : α} {Rb Rc : Finset α}
    (hb : Threshold H b Rb) (hc : Threshold H c Rc)
    (he : column H b = column H c) : Rb = Rc := by
  have hiff : ∀ T ∈ H, b ∈ T ↔ c ∈ T := by
    intro T hT
    constructor
    · intro ht
      have hm : T ∈ column H b := Finset.mem_filter.mpr ⟨hT,ht⟩
      rw [he] at hm
      exact (Finset.mem_filter.mp hm).2
    · intro ht
      have hm : T ∈ column H c := Finset.mem_filter.mpr ⟨hT,ht⟩
      rw [← he] at hm
      exact (Finset.mem_filter.mp hm).2
  exact Finset.Subset.antisymm
    (hc.2.2 Rb hb.1 (fun h => hb.2.1 ((hiff Rb hb.1).mpr h)))
    (hb.2.2 Rc hc.1 (fun h => hc.2.1 ((hiff Rc hc.1).mp h)))

#print axioms exists_lex_anchor
#print axioms layers_determine_columns
#print axioms cut_threshold_distinct
#print axioms exists_threshold
#print axioms threshold_strict_upper_freq
#print axioms max_anchor_minimal_threshold
#print axioms positive_layer_entrance

end Frankl78
