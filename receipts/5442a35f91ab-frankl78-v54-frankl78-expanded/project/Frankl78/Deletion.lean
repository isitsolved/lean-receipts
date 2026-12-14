import Frankl78.Thresholds


namespace Frankl78
variable {α : Type*} [DecidableEq α]

theorem column_union_eq (F G : Family α) (x : α) :
    column (F ∪ G) x = column F x ∪ column G x := by
  ext T
  simp only [column, Finset.mem_filter, Finset.mem_union]
  tauto

theorem column_inter_eq (F G : Family α) (x : α) :
    column (F ∩ G) x = column F x ∩ column G x := by
  ext T
  simp only [column, Finset.mem_filter, Finset.mem_inter]
  tauto

theorem freq_union_inter (F G : Family α) (x : α) :
    freq (F ∪ G) x + freq (F ∩ G) x = freq F x + freq G x := by
  unfold freq
  rw [column_union_eq, column_inter_eq]
  exact Finset.card_union_add_card_inter _ _

theorem freq_le_card (F : Family α) (x : α) : freq F x ≤ F.card := by
  apply Finset.card_le_card
  intro T hT
  exact (Finset.mem_filter.mp hT).1

theorem freq_erase_of_hit {F : Family α} {R : Finset α} {x : α}
    (hR : R ∈ F) (hx : x ∈ R) : freq (F.erase R) x + 1 = freq F x := by
  have he : column (F.erase R) x = (column F x).erase R := by
    ext T
    simp only [column, Finset.mem_filter, Finset.mem_erase]
    tauto
  unfold freq
  rw [he]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hR,hx⟩)

theorem freq_erase_of_miss {F : Family α} {R : Finset α} {x : α}
    (hx : x ∉ R) : freq (F.erase R) x = freq F x := by
  have he : column (F.erase R) x = column F x := by
    ext T
    simp only [column, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hTF⟩, hxT⟩
      exact ⟨hTF,hxT⟩
    · rintro ⟨hTF,hxT⟩
      refine ⟨⟨?_,hTF⟩,hxT⟩
      intro h
      exact hx (h ▸ hxT)
  simp [freq, he]

/-- A minimum-cardinality member of any finite nonempty class exists. -/
theorem exists_min_rank (S : Family α) (hn : S.Nonempty) :
    ∃ R ∈ S, ∀ T ∈ S, R.card ≤ T.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hn
  | @insert B S hBS ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨R,hRS,hmin⟩ := ih hs
      by_cases h : B.card ≤ R.card
      · refine ⟨B,Finset.mem_insert_self _ _,?_⟩
        intro T hT
        rcases Finset.mem_insert.mp hT with he | hTS
        · subst T; exact le_rfl
        · exact le_trans h (hmin T hTS)
      · refine ⟨R,Finset.mem_insert.mpr (Or.inr hRS),?_⟩
        intro T hT
        rcases Finset.mem_insert.mp hT with he | hTS
        · subst T; omega
        · exact hmin T hTS
    · refine ⟨B,Finset.mem_insert_self _ _,?_⟩
      intro T hT
      rcases Finset.mem_insert.mp hT with he | hTS
      · subst T; exact le_rfl
      · exact False.elim (hs ⟨T,hTS⟩)

/-- A class is deletion-safe if a union in the class always has an operand
    in the class. This covers guarded classes and lower-only classes. -/
def OperandClass (F : Family α) (C : Finset α → Prop) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, C (A ∪ B) → C A ∨ C B

theorem erase_min_class_UC {F : Family α} {C : Finset α → Prop}
    {R : Finset α} (hU : UC F) (hC : OperandClass F C) (hR : C R)
    (hmin : ∀ T ∈ F, C T → R.card ≤ T.card) : UC (F.erase R) := by
  intro A hA B hB
  obtain ⟨hneA,hAF⟩ := Finset.mem_erase.mp hA
  obtain ⟨hneB,hBF⟩ := Finset.mem_erase.mp hB
  refine Finset.mem_erase.mpr ⟨?_,hU A hAF B hBF⟩
  intro he
  have hcl : C (A ∪ B) := he.symm ▸ hR
  rcases hC A hAF B hBF hcl with hcA | hcB
  · have hsub : A ⊆ R := by
      intro a ha
      rw [← he]
      exact Finset.mem_union.mpr (Or.inl ha)
    exact hneA (Finset.eq_of_subset_of_card_le hsub (hmin A hAF hcA))
  · have hsub : B ⊆ R := by
      intro b hb
      rw [← he]
      exact Finset.mem_union.mpr (Or.inr hb)
    exact hneB (Finset.eq_of_subset_of_card_le hsub (hmin B hBF hcB))

/-- Each step deletes a minimum-rank current member of a deletion-safe class.
    The output has exactly r fewer members and loses exactly r occurrences
    for every point carried by every eligible member of the original family. -/
theorem safe_packet {F : Family α} {C : Finset α → Prop} [DecidablePred C]
    (hU : UC F) (hC : OperandClass F C) (r : ℕ)
    (hr : r ≤ (F.filter C).card) :
    ∃ G : Family α, G ⊆ F ∧ UC G ∧ G.card + r = F.card ∧
      (∀ T ∈ F, T ∉ G → C T) ∧
      (∀ x : α, (∀ T ∈ F, C T → x ∈ T) → freq G x + r = freq F x) := by
  classical
  induction r generalizing F with
  | zero =>
    refine ⟨F,fun _ h => h,hU,by simp,?_,?_⟩
    · intro T hT hn; exact False.elim (hn hT)
    · intro x hx; simp
  | succ r ih =>
    have hn : (F.filter C).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨R,hR,hmin⟩ := exists_min_rank (F.filter C) hn
    have hRF : R ∈ F := (Finset.mem_filter.mp hR).1
    have hRC : C R := (Finset.mem_filter.mp hR).2
    let F' := F.erase R
    have hsub : F' ⊆ F := fun T hT => (Finset.mem_erase.mp hT).2
    have hU' : UC F' := erase_min_class_UC hU hC hRC
      (fun T hT hCT => hmin T (Finset.mem_filter.mpr ⟨hT,hCT⟩))
    have hC' : OperandClass F' C := fun A hA B hB => hC A (hsub hA) B (hsub hB)
    have hf : F'.filter C = (F.filter C).erase R := by
      ext T
      simp only [F',Finset.mem_filter,Finset.mem_erase]
      tauto
    have hc : (F'.filter C).card + 1 = (F.filter C).card := by
      rw [hf]
      exact Finset.card_erase_add_one hR
    obtain ⟨G,hGF,hGU,hGC,hdel,hfreq⟩ := ih hU' hC' (by omega : r ≤ (F'.filter C).card)
    have hfc : F'.card + 1 = F.card := Finset.card_erase_add_one hRF
    refine ⟨G,fun T hT => hsub (hGF hT),hGU,by omega,?_,?_⟩
    · intro T hTF hTG
      by_cases he : T = R
      · subst T; exact hRC
      · exact hdel T (Finset.mem_erase.mpr ⟨he,hTF⟩) hTG
    · intro x hx
      have h1 := hfreq x (fun T hT hCT => hx T (hsub hT) hCT)
      have h2 := freq_erase_of_hit hRF (hx R hRF hRC)
      change freq F' x + 1 = freq F x at h2
      omega

/-- At least two distinct members force a nonempty member. -/
theorem nontrivial_of_card_ge_two {F : Family α} (hc : 2 ≤ F.card) :
    HasNonemptyMember F := by
  classical
  by_contra hn
  have hsub : F ⊆ ({∅} : Family α) := by
    intro T hT
    have he : T = ∅ := by
      ext x
      have hx : x ∉ T := fun h => hn ⟨x,T,hT,h⟩
      simp [hx]
    simp [he]
  have h := Finset.card_le_card hsub
  simp at h
  omega

#print axioms safe_packet
#print axioms erase_min_class_UC
end Frankl78
