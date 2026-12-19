import Frankl78.TraceBudget


namespace Frankl78
variable {α : Type*} [DecidableEq α]

theorem ideal_full_lower {A : Family α} {J I : Finset α} {Q : α → Finset α}
    (hQ : ∀ i ∈ J, Threshold A i (Q i)) (hIJ : I ⊆ J)
    (hdown : ∀ i ∈ I, ∀ q ∈ J, Q q ⊆ Q i → q ∈ I)
    (hinj : ∀ i ∈ J, ∀ q ∈ J, Q i = Q q → i = q) :
    (fullTrace A J).card + (J \ I).card ≤ (fullTrace A I).card := by
  classical
  let G := fullTrace A J
  let L := (J \ I).image Q
  have hG : G ⊆ fullTrace A I := by
    intro T hT
    have ht := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨ht.1, fun x hx => ht.2 (hIJ hx)⟩
  have hL : L ⊆ fullTrace A I := by
    intro T hT
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hT
    have hq' := Finset.mem_sdiff.mp hq
    exact Finset.mem_filter.mpr ⟨(hQ q hq'.1).1,
      outside_threshold_contains_ideal hQ hIJ hdown hq'.1 hq'.2⟩
  have hdis : Disjoint G L := by
    apply Finset.disjoint_left.mpr
    intro T hTG hTL
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hTL
    have hqJ := (Finset.mem_sdiff.mp hq).1
    exact (hQ q hqJ).2.1 ((Finset.mem_filter.mp hTG).2 hqJ)
  have hsub : G ∪ L ⊆ fullTrace A I := by
    intro T hT
    rcases Finset.mem_union.mp hT with ht | ht
    · exact hG ht
    · exact hL ht
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hcard
  have hlc : L.card = (J \ I).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    exact hinj a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1 he
  rw [hlc] at hcard; exact hcard

theorem ideal_proper_sub {A : Family α} {J I : Finset α} {Q : α → Finset α}
    (hQ : ∀ i ∈ J, Threshold A i (Q i)) (hIJ : I ⊆ J)
    (hdown : ∀ i ∈ I, ∀ q ∈ J, Q q ⊆ Q i → q ∈ I) :
    properUnselected A I Q ⊆ properUnselected A J Q := by
  intro T hT
  have ht := Finset.mem_filter.mp hT
  obtain ⟨x,hx⟩ := ht.2.1
  have hx' := Finset.mem_inter.mp hx
  apply Finset.mem_filter.mpr
  refine ⟨ht.1, ⟨x,Finset.mem_inter.mpr ⟨hx'.1,hIJ hx'.2⟩⟩, ?_, ?_⟩
  · intro hfull
    exact ht.2.2.1 (fun i hi => hfull (hIJ hi))
  · intro hsel
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hsel
    by_cases hqi : q ∈ I
    · exact ht.2.2.2 (Finset.mem_image.mpr ⟨q,hqi,he⟩)
    · exact ht.2.2.1 (he ▸ outside_threshold_contains_ideal hQ hIJ hdown hq hqi)

/-- Full Lemma 5.3, with additive inequalities rather than truncated subtraction. -/
theorem ideal_restriction {A : Family α} {J I : Finset α} {Q : α → Finset α}
    (hQ : ∀ i ∈ J, Threshold A i (Q i)) (hIJ : I ⊆ J)
    (hdown : ∀ i ∈ I, ∀ q ∈ J, Q q ⊆ Q i → q ∈ I)
    (hinj : ∀ i ∈ J, ∀ q ∈ J, Q i = Q q → i = q)
    (hI : I.Nonempty) (c t : ℕ)
    (hcap : ∀ i ∈ J, freq A i ≤ c)
    (hbudget : ∀ i ∈ J, freq (properUnselected A J Q) i ≤ t)
    (hpairs : ∀ i ∈ J, 5 ≤ (physicalSources A i).card) :
    (fullTrace A J).card + J.card ≤ (fullTrace A I).card + I.card ∧
    (fullTrace A I).card + I.card ≤ c+1 ∧
    (∀ i ∈ I, freq (properUnselected A I Q) i ≤ t ∧ 5 ≤ (physicalSources A i).card) := by
  have hlo := ideal_full_lower hQ hIJ hdown hinj
  have hd := Finset.card_sdiff_add_card_eq_card hIJ
  obtain ⟨i,hi⟩ := hI
  have hhi := common_trace_budget (J := I) (fun q hq => hQ q (hIJ hq))
    (fun a ha b hb he => hinj a (hIJ ha) b (hIJ hb) he) c
    (fun q hq => hcap q (hIJ hq)) hi
  refine ⟨by omega, by omega, ?_⟩
  intro q hq
  exact ⟨le_trans (freq_mono (ideal_proper_sub hQ hIJ hdown) q) (hbudget q (hIJ hq)), hpairs q (hIJ hq)⟩

def traceOf (I B : Finset α) : Finset α := B ∩ I

def occupied (A : Family α) (I : Finset α) : Family α := A.image (traceOf I)

def fibres (A : Family α) (I : Finset α) (S : Family α) : Family α :=
  A.filter (fun B => traceOf I B ∈ S)

def emptyFibre (A : Family α) (I : Finset α) : Family α := fibres A I {∅}

theorem trace_union (I B C : Finset α) :
    traceOf I (B ∪ C) = traceOf I B ∪ traceOf I C := by
  ext x
  simp only [traceOf, Finset.mem_inter, Finset.mem_union]
  tauto

theorem fibres_UC {A S : Family α} (I : Finset α) (hA : UC A) (hS : UC S) :
    UC (fibres A I S) := by
  intro B hB C hC
  have hb := Finset.mem_filter.mp hB
  have hc := Finset.mem_filter.mp hC
  apply Finset.mem_filter.mpr
  refine ⟨hA B hb.1 C hc.1, ?_⟩
  rw [trace_union]
  exact hS _ hb.2 _ hc.2

theorem fibres_sub (A : Family α) (I : Finset α) (S : Family α) : fibres A I S ⊆ A :=
  fun _ h => (Finset.mem_filter.mp h).1

theorem emptyFibre_sub_selected {A S : Family α} {I : Finset α}
    (he : (∅ : Finset α) ∈ S) : emptyFibre A I ⊆ fibres A I S := by
  intro B hB
  have hb := Finset.mem_filter.mp hB
  have h0 : traceOf I B = ∅ := Finset.mem_singleton.mp hb.2
  exact Finset.mem_filter.mpr ⟨hb.1, h0.symm ▸ he⟩

/-- A half point in a union of retained fibres must occur in the empty
    fibre if that fibre constitutes a strict majority of the retained rows. -/
theorem half_supported_in_empty {A S : Family α} {I : Finset α} {x : α}
    (he : (∅ : Finset α) ∈ S)
    (hmajor : (fibres A I S).card < 2*(emptyFibre A I).card)
    (hx : (fibres A I S).card ≤ 2*freq (fibres A I S) x) :
    ∃ B ∈ emptyFibre A I, x ∈ B := by
  classical
  by_contra hn
  let G := fibres A I S
  let E := emptyFibre A I
  have hd : Disjoint (column G x) E := by
    apply Finset.disjoint_left.mpr
    intro B hb heB
    exact hn ⟨B, heB, (Finset.mem_filter.mp hb).2⟩
  have hsub : column G x ∪ E ⊆ G := by
    intro B hB
    rcases Finset.mem_union.mp hB with hb | hb
    · exact (Finset.mem_filter.mp hb).1
    · exact emptyFibre_sub_selected he hb
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hc
  change freq G x + E.card ≤ G.card at hc
  change G.card < 2 * E.card at hmajor
  change G.card ≤ 2 * freq G x at hx
  omega

/-- Injection from omitted traces to actual omitted x-bearing rows. -/
theorem omitted_fibre_hits {A S : Family α} {I : Finset α} {x : α}
    (hA : UC A) (hx : ∃ B ∈ emptyFibre A I, x ∈ B) :
    (occupied A I \ S).card + freq (fibres A I S) x ≤ freq A x := by
  classical
  obtain ⟨B,hB,hxB⟩ := hx
  have hb := Finset.mem_filter.mp hB
  have h0 : traceOf I B = ∅ := Finset.mem_singleton.mp hb.2
  let O := occupied A I \ S
  have hrep : ∀ T ∈ O, ∃ C : Finset α, C ∈ A ∧ traceOf I C = T := by
    intro T hT
    exact Finset.mem_image.mp (Finset.mem_sdiff.mp hT).1
  let R : Finset α → Finset α := fun T => if ht : T ∈ O then B ∪ Classical.choose (hrep T ht) else ∅
  have hR : ∀ T ∈ O, R T ∈ column A x ∧ traceOf I (R T) = T := by
    intro T ht
    have hc := Classical.choose_spec (hrep T ht)
    have hr : R T = B ∪ Classical.choose (hrep T ht) := dif_pos ht
    rw [hr]
    refine ⟨Finset.mem_filter.mpr ⟨hA B hb.1 _ hc.1, Finset.mem_union.mpr (Or.inl hxB)⟩, ?_⟩
    rw [trace_union, h0, Finset.empty_union, hc.2]
  have hsub : O.image R ∪ column (fibres A I S) x ⊆ column A x := by
    intro T ht
    rcases Finset.mem_union.mp ht with hleft | hright
    · obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hleft
      exact (hR P hP).1
    · have hh := Finset.mem_filter.mp hright
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh.1).1,hh.2⟩
  have hdis : Disjoint (O.image R) (column (fibres A I S) x) := by
    apply Finset.disjoint_left.mpr
    intro T hT hcol
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hT
    have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp hcol).1).2
    rw [(hR P hP).2] at hh
    exact (Finset.mem_sdiff.mp hP).2 hh
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hcard
  have hc : (O.image R).card = O.card := by
    apply Finset.card_image_of_injOn
    intro T hT P hP heq
    have he := congrArg (traceOf I) heq
    rwa [(hR T hT).2, (hR P hP).2] at he
  rw [hc] at hcard
  exact hcard

/-- Lemma 12.3 (physical members, no merging). The strict majority condition
    is equivalent to the population inequality in the paper. -/
theorem selected_fibre_bound {F A S : Family α} {I : Finset α}
    (hM : CardMinimal F) (hA : UC A) (hS : UC S)
    (he : (∅ : Finset α) ∈ S)
    (hE : 2 ≤ (emptyFibre A I).card)
    (hsmall : (fibres A I S).card < F.card)
    (hmajor : (fibres A I S).card < 2*(emptyFibre A I).card) :
    ∃ x, Active (emptyFibre A I) x ∧
      (fibres A I S).card ≤ 2*(freq A x - (occupied A I \ S).card) ∧
      (occupied A I \ S).card ≤ freq A x := by
  have hsize := Finset.card_le_card (emptyFibre_sub_selected (A := A) (I := I) he)
  have hn : HasNonemptyMember (fibres A I S) := nontrivial_of_card_ge_two (by omega)
  obtain ⟨x,_,hh⟩ := half_of_not_strict (fibres_UC I hA hS) hn (hM.2 _ hsmall)
  have hx := half_supported_in_empty he hmajor hh
  have hcount := omitted_fibre_hits (S := S) hA hx
  exact ⟨x,hx,by omega,by omega⟩

/-- The two extreme traces form a union-closed trace selection. -/
theorem extreme_traces_UC (I : Finset α) : UC ({∅, I} : Family α) := by
  intro B hB C hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hB hC ⊢
  rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;> simp

theorem extreme_fibres_eq (A : Family α) (I : Finset α) :
    fibres A I {∅,I} = emptyFibre A I ∪ fullTrace A I := by
  ext B
  simp only [fibres, emptyFibre, fullTrace, traceOf, Finset.mem_filter, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  have hI : B ∩ I = I ↔ I ⊆ B := by
    constructor
    · intro h x hx
      have hh : x ∈ B ∩ I := h.symm ▸ hx
      exact (Finset.mem_inter.mp hh).1
    · intro h
      ext x
      simp only [Finset.mem_inter]
      exact ⟨And.right, fun hx => ⟨h hx,hx⟩⟩
  rw [hI]
  tauto

theorem extreme_fibres_card (A : Family α) {I : Finset α} (hI : I.Nonempty) :
    (fibres A I {∅,I}).card = (emptyFibre A I).card + (fullTrace A I).card := by
  rw [extreme_fibres_eq]
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro B hB hF
  obtain ⟨x,hx⟩ := hI
  have hxB := (Finset.mem_filter.mp hF).2 hx
  have hzero : traceOf I B = ∅ := Finset.mem_singleton.mp (Finset.mem_filter.mp hB).2
  have hp : x ∈ traceOf I B := Finset.mem_inter.mpr ⟨hxB,hx⟩
  simpa [hzero] using hp

/-- Lemma 5.4, with e+g ≤ 2(f-p), equivalent to f ≥ ceil((e+g)/2)+p.
    The assumption that the extreme subfamily is nontrivial is derived
    from e > g and g ≥ 1, as in the paper. -/
theorem extreme_fibre_bound {F A : Family α} {I : Finset α}
    (hM : CardMinimal F) (hA : UC A) (hI : I.Nonempty)
    (hg : 1 ≤ (fullTrace A I).card)
    (heg : (fullTrace A I).card < (emptyFibre A I).card)
    (hsmall : A.card < F.card) :
    ∃ x, Active (emptyFibre A I) x ∧
      (emptyFibre A I).card + (fullTrace A I).card ≤
        2*(freq A x - (occupied A I \ ({∅,I} : Family α)).card) ∧
      (occupied A I \ ({∅,I} : Family α)).card ≤ freq A x := by
  have hc := extreme_fibres_card A hI
  have hs := Finset.card_le_card (fibres_sub A I ({∅,I} : Family α))
  obtain ⟨x,hx,hf,hp⟩ := selected_fibre_bound (I := I) (S := ({∅,I} : Family α)) hM hA
    (extreme_traces_UC I) (by simp) (by omega) (by omega) (by omega)
  exact ⟨x,hx,by omega,hp⟩

#print axioms ideal_restriction
#print axioms selected_fibre_bound
#print axioms extreme_fibre_bound
end Frankl78
