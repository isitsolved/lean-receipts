import Frankl78.HighOffset


namespace Frankl78
open scoped Classical
variable {α : Type*} [DecidableEq α]

noncomputable def MaxRows (S : Family α) : Family α := by
  classical
  exact S.filter (fun C => ∀ T ∈ S, C ⊆ T → C = T)

theorem exists_max_rank_v8 (S : Family α) (hn : S.Nonempty) :
    ∃ R∈S, ∀ T∈S, T.card ≤ R.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hn
  | @insert B S hBS ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨R,hRS,hmax⟩ := ih hs
      by_cases h : R.card ≤ B.card
      · refine ⟨B,Finset.mem_insert_self _ _,?_⟩
        intro T hT
        rcases Finset.mem_insert.mp hT with he | ht
        · subst T; exact le_rfl
        · exact le_trans (hmax T ht) h
      · refine ⟨R,Finset.mem_insert.mpr (Or.inr hRS),?_⟩
        intro T hT
        rcases Finset.mem_insert.mp hT with he | ht
        · subst T; omega
        · exact hmax T ht
    · refine ⟨B,Finset.mem_insert_self _ _,?_⟩
      intro T hT
      rcases Finset.mem_insert.mp hT with he | ht
      · subst T; exact le_rfl
      · exact False.elim (hs ⟨T,ht⟩)

/-- Every row has a maximal row above it. -/
theorem maximal_above_v8 {S : Family α} {T : Finset α} (hT : T∈S) :
    ∃ C∈MaxRows S, T⊆C := by
  classical
  let P := S.filter (fun U => T⊆U)
  obtain ⟨C,hC,hmax⟩ := exists_max_rank_v8 P ⟨T,Finset.mem_filter.mpr ⟨hT,fun _ h=>h⟩⟩
  have hc := Finset.mem_filter.mp hC
  refine ⟨C,?_,hc.2⟩
  unfold MaxRows
  refine Finset.mem_filter.mpr ⟨hc.1,?_⟩
  intro U hU hCU
  have hp : U∈P := Finset.mem_filter.mpr ⟨hU,fun a ha=>hCU (hc.2 ha)⟩
  exact Finset.eq_of_subset_of_card_le hCU (hmax U hp)

theorem max_mem_v8 {S : Family α} {C : Finset α} (h : C∈MaxRows S) : C∈S := by
  classical
  unfold MaxRows at h
  exact (Finset.mem_filter.mp h).1

/-- Any union with a maximal proper row that strictly enlarges it is the top. -/
theorem join_maximal_top_v8 {S : Family α} {M C T : Finset α}
    (hU : UC (insert M S)) (hC : C∈MaxRows S) (hT : T∈S) (hnot : ¬ T⊆C) : C∪T=M := by
  classical
  have hJ := hU C (Finset.mem_insert.mpr (Or.inr (max_mem_v8 hC))) T (Finset.mem_insert.mpr (Or.inr hT))
  rcases Finset.mem_insert.mp hJ with he | he
  · exact he
  · unfold MaxRows at hC
    have hh := (Finset.mem_filter.mp hC).2 (C∪T) he (fun a ha=>Finset.mem_union.mpr (Or.inl ha))
    exact False.elim (hnot (fun a ha=>by rw [hh]; exact Finset.mem_union.mpr (Or.inr ha)))

theorem distinct_max_join_v8 {S : Family α} {M C D : Finset α}
    (hU : UC (insert M S)) (hC : C∈MaxRows S) (hD : D∈MaxRows S) (hne : C≠D) : C∪D=M := by
  classical
  have hnot : ¬ D⊆C := by
    intro hsub
    have hCS := max_mem_v8 hC
    unfold MaxRows at hD
    exact hne ((Finset.mem_filter.mp hD).2 C hCS hsub).symm
  exact join_maximal_top_v8 hU hC (max_mem_v8 hD) hnot

/-- One or two maximal proper rows suffice to cover every occurring bit
when their unions with the top are closed. -/
theorem one_hit_from_maxima_v8 {S : Family α} {M : Finset α}
    (hU : UC (insert M S)) (hsub : ∀ T∈S, T⊆M) :
    ∃ P : Family α, P⊆S ∧ P.card≤2 ∧ ∀ b, 0<freq S b → 0<freq P b := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨T,hT⟩ := hn
    obtain ⟨C,hC,_⟩ := maximal_above_v8 hT
    have hc := max_mem_v8 hC
    by_cases hd : ∃ D∈MaxRows S, D≠C
    · obtain ⟨D,hD,hne⟩ := hd
      have hcd := distinct_max_join_v8 hU hC hD hne.symm
      refine ⟨{C,D},?_,by simp [hne.symm],?_⟩
      · intro U hU
        simp only [Finset.mem_insert,Finset.mem_singleton] at hU
        rcases hU with hU | hU
        · simpa [hU] using hc
        · simpa [hU] using max_mem_v8 hD
      · intro b hb
        obtain ⟨U,hU⟩ := Finset.card_pos.mp (show 0<(column S b).card from hb)
        have hu := Finset.mem_filter.mp hU
        have hbm := hsub U hu.1 hu.2
        rw [← hcd] at hbm
        rcases Finset.mem_union.mp hbm with hb | hb
        · exact freq_pos_of_active ⟨C,by simp,hb⟩
        · exact freq_pos_of_active ⟨D,by simp,hb⟩
    · refine ⟨{C},?_,by simp,?_⟩
      · intro U hU
        have he : U=C := Finset.mem_singleton.mp hU
        simpa [he] using hc
      · intro b hb
        obtain ⟨U,hU⟩ := Finset.card_pos.mp (show 0<(column S b).card from hb)
        have hu := Finset.mem_filter.mp hU
        obtain ⟨D,hD,hUD⟩ := maximal_above_v8 hu.1
        have he : D=C := by by_contra h; exact hd ⟨D,hD,h⟩
        exact freq_pos_of_active ⟨C,by simp,he ▸ hUD hu.2⟩
  · refine ⟨∅,by simp,by simp,?_⟩
    intro b hb
    have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he,freq,column] at hb

/-- Two actual distinct rows bearing b establish two hits. -/
theorem two_distinct_hits_v8 {P : Family α} {C D : Finset α} {b : α}
    (hC : C∈P) (hD : D∈P) (hne : C≠D) (hbC : b∈C) (hbD : b∈D) : 2≤freq P b := by
  classical
  have hs : ({C,D}:Family α) ⊆ column P b := by
    intro T hT
    simp only [Finset.mem_insert,Finset.mem_singleton] at hT
    rcases hT with h | h
    · subst T; exact Finset.mem_filter.mpr ⟨hC,hbC⟩
    · subst T; exact Finset.mem_filter.mpr ⟨hD,hbD⟩
  have hc := Finset.card_le_card hs
  simpa [hne,freq] using hc

/-- Three distinct maximal rows cover every observed coordinate twice. -/
theorem three_max_two_reserve_v8 {S P : Family α} {M : Finset α}
    (hU : UC (insert M S)) (hsub : ∀ T∈S, T⊆M)
    (hP : P⊆MaxRows S) (hsize : P.card=3) :
    ∀ b, min 2 (freq S b) ≤ freq P b := by
  classical
  intro b
  by_cases hb : 0<freq S b
  · obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<(column S b).card from hb)
    have ht := Finset.mem_filter.mp hT
    have hm := hsub T ht.1 ht.2
    let Z := P.filter (fun C=>b∉C)
    have hz : Z.card≤1 := by
      by_cases hn : Z.Nonempty
      · obtain ⟨C,hC⟩ := hn
        have hc := Finset.mem_filter.mp hC
        have hs : Z⊆({C}:Family α) := by
          intro D hD
          have hd := Finset.mem_filter.mp hD
          have he : D=C := by
            by_contra hne
            have hJ := distinct_max_join_v8 hU (hP hd.1) (hP hc.1) hne
            have hmem : b∈D∪C := hJ.symm ▸ hm
            rcases Finset.mem_union.mp hmem with h | h
            · exact hd.2 h
            · exact hc.2 h
          simp [he]
        simpa using Finset.card_le_card hs
      · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
    have hsum := Finset.card_filter_add_card_filter_not (s:=P) (fun C=>b∈C)
    change freq P b+Z.card=P.card at hsum
    have hmin : min 2 (freq S b) ≤ 2 := min_le_left _ _
    omega
  · have h0 : freq S b=0 := by omega
    simp [h0]

/-- Single maximal row: recursively reserve one hit below it and the
maximal row itself. -/
theorem one_max_two_reserve_v8 {S : Family α} {M C : Finset α}
    (hU : UC (insert M S)) (hsub : ∀ T∈S, T⊆M) (hM : M∉S)
    (hC : C∈S) (hdom : ∀ T∈S, T⊆C) :
    ∃ P : Family α, P⊆S ∧ P.card≤3 ∧ ∀ b, min 2 (freq S b) ≤ freq P b := by
  classical
  let S0 := S.erase C
  have hU0 : UC S := by
    intro T hT U hU'
    have hJ := hU T (Finset.mem_insert.mpr (Or.inr hT)) U (Finset.mem_insert.mpr (Or.inr hU'))
    rcases Finset.mem_insert.mp hJ with he | he
    · have hMC : M⊆C := by
        intro b hb
        have hh : b∈T∪U := he.symm ▸ hb
        rcases Finset.mem_union.mp hh with hh | hh
        · exact hdom T hT hh
        · exact hdom U hU' hh
      have hCM : C=M := Finset.Subset.antisymm (hsub C hC) hMC
      exact False.elim (hM (hCM ▸ hC))
    · exact he
  have hins : insert C S0=S := Finset.insert_erase hC
  obtain ⟨R,hR,hRc,hRhit⟩ := one_hit_from_maxima_v8 (M:=C) (S:=S0)
    (by rw [hins]; exact hU0) (fun T hT=>hdom T (Finset.mem_erase.mp hT).2)
  let P := insert C R
  have hP : P⊆S := by
    intro T hT
    rcases Finset.mem_insert.mp hT with he | he
    · simpa [he] using hC
    · exact (Finset.mem_erase.mp (hR he)).2
  have hPc : P.card≤3 := by
    have hh : P.card≤R.card+1 := Finset.card_insert_le _ _
    omega
  refine ⟨P,hP,hPc,?_⟩
  intro b
  by_cases hb : b∈C
  · by_cases h2 : 2≤freq S b
    · have hf := freq_erase_of_hit hC hb
      have hh : 0<freq S0 b := by change freq S0 b+1=freq S b at hf; omega
      obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<(column R b).card from hRhit b hh)
      have ht := Finset.mem_filter.mp hT
      have hne := (Finset.mem_erase.mp (hR ht.1)).1
      have h := two_distinct_hits_v8 (P:=P) (Finset.mem_insert_self _ _) (Finset.mem_insert.mpr (Or.inr ht.1)) hne.symm hb ht.2
      exact le_trans (min_le_left _ _) h
    · have hf := freq_pos_of_active (F:=P) ⟨C,Finset.mem_insert_self _ _,hb⟩
      have h := min_le_right 2 (freq S b)
      omega
  · have h0 : freq S b=0 := freq_eq_zero_of_not_active (fun ⟨T,hT,hbT⟩=>hb (hdom T hT hbT))
    simp [h0]

/-- At most one chosen row, and a representative if the class is nonempty. -/
theorem choose_one_row_v8 (S : Family α) :
    ∃ R : Family α, R⊆S ∧ R.card≤1 ∧ (S.Nonempty → R.Nonempty) := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨T,hT⟩ := hn
    exact ⟨{T},by intro U hU; simpa [Finset.mem_singleton.mp hU] using hT,by simp,by simp⟩
  · exact ⟨∅,by simp,by simp,fun h=>False.elim (hn h)⟩

/-- The private part of one of two coatoms is carried in its entirety by
any row not below the other coatom. -/
theorem private_part_hit_v8 {S : Family α} {M C D T : Finset α} {b : α}
    (hU : UC (insert M S)) (hsub : ∀ T∈S, T⊆M)
    (hC : C∈S) (hD : D∈MaxRows S) (hT : T∈S) (hn : ¬ T⊆D)
    (hbC : b∈C) (hbD : b∉D) : b∈T := by
  have hJ := join_maximal_top_v8 hU hD hT hn
  have hbM := hsub C hC hbC
  have hbJ : b∈D∪T := hJ.symm ▸ hbM
  rcases Finset.mem_union.mp hbJ with h | h
  · exact False.elim (hbD h)
  · exact h

/-- Two coatoms: add one further row for each nonempty private class. -/
theorem two_max_two_reserve_v8 {S : Family α} {M C D : Finset α}
    (hU : UC (insert M S)) (hsub : ∀ T∈S, T⊆M)
    (hC : C∈MaxRows S) (hD : D∈MaxRows S) (hne : C≠D)
    (hdom : ∀ T∈S, T⊆C ∨ T⊆D) :
    ∃ P : Family α, P⊆S ∧ P.card≤4 ∧ ∀ b, min 2 (freq S b) ≤ freq P b := by
  classical
  let SC := (S.erase C).filter (fun T=>¬ T⊆D)
  let SD := (S.erase D).filter (fun T=>¬ T⊆C)
  obtain ⟨RC,hRC,hRCc,hRCne⟩ := choose_one_row_v8 SC
  obtain ⟨RD,hRD,hRDc,hRDne⟩ := choose_one_row_v8 SD
  let P := insert C (insert D (RC∪RD))
  have hc := max_mem_v8 hC
  have hd := max_mem_v8 hD
  have hP : P⊆S := by
    intro T hT
    rcases Finset.mem_insert.mp hT with he | ht
    · simpa [he] using hc
    rcases Finset.mem_insert.mp ht with he | ht
    · simpa [he] using hd
    rcases Finset.mem_union.mp ht with ht | ht
    · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hRC ht)).1).2
    · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hRD ht)).1).2
  have hPc : P.card≤4 := by
    have hu := Finset.card_union_add_card_inter RC RD
    have h1 : (insert D (RC∪RD)).card≤(RC∪RD).card+1 := Finset.card_insert_le _ _
    have h2 : P.card≤(insert D (RC∪RD)).card+1 := Finset.card_insert_le _ _
    omega
  have hCP : C∈P := by simp [P]
  have hDP : D∈P := by simp [P]
  refine ⟨P,hP,hPc,?_⟩
  intro b
  have privateHit : ∀ C' D' : Finset α, ∀ R' : Family α,
      C'∈MaxRows S → D'∈MaxRows S → C'∈P →
      R'⊆(S.erase C').filter (fun T=>¬ T⊆D') → R'⊆P →
      (((S.erase C').filter (fun T=>¬ T⊆D')).Nonempty → R'.Nonempty) →
      b∈C' → b∉D' → min 2 (freq S b)≤freq P b := by
    intro C' D' R' hC' hD' hC'P hR' hRP hRne hbC' hbD'
    by_cases hf : 2≤freq S b
    · have hfreq := freq_erase_of_hit (max_mem_v8 hC') hbC'
      have hpos : 0<freq (S.erase C') b := by omega
      obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<(column (S.erase C') b).card from hpos)
      have ht := Finset.mem_filter.mp hT
      have hclass : ((S.erase C').filter (fun T=>¬ T⊆D')).Nonempty :=
        ⟨T,Finset.mem_filter.mpr ⟨ht.1,fun hs=>hbD' (hs ht.2)⟩⟩
      obtain ⟨U,hU'⟩ := hRne hclass
      have hu := Finset.mem_filter.mp (hR' hU')
      have hu' := Finset.mem_erase.mp hu.1
      have hbU := private_part_hit_v8 hU hsub (max_mem_v8 hC') hD' hu'.2 hu.2 hbC' hbD'
      exact le_trans (min_le_left _ _) (two_distinct_hits_v8 hC'P (hRP hU') hu'.1.symm hbC' hbU)
    · have hp := freq_pos_of_active (F:=P) ⟨C',hC'P,hbC'⟩
      have hm := min_le_right 2 (freq S b)
      omega
  by_cases hbC : b∈C <;> by_cases hbD : b∈D
  · exact le_trans (min_le_left _ _) (two_distinct_hits_v8 hCP hDP hne hbC hbD)
  · exact privateHit C D RC hC hD hCP hRC (fun T hT=>by simp [P,hT]) hRCne hbC hbD
  · exact privateHit D C RD hD hC hDP hRD (fun T hT=>by simp [P,hT]) hRDne hbD hbC
  · have h0 : freq S b=0 := freq_eq_zero_of_not_active (by
      rintro ⟨T,hT,hb⟩
      rcases hdom T hT with hs | hs
      · exact hbC (hs hb)
      · exact hbD (hs hb))
    simp [h0]

/-- Complete case split by number of maximal proper rows. -/
theorem two_reserve_proper_rows_v8 {S : Family α} {M : Finset α}
    (hU : UC (insert M S)) (hsub : ∀ T∈S, T⊆M) (hM : M∉S) :
    ∃ P : Family α, P⊆S ∧ P.card≤4 ∧ ∀ b, min 2 (freq S b)≤freq P b := by
  classical
  by_cases h3 : 3≤(MaxRows S).card
  · obtain ⟨P,hP,hPc⟩ := select_card_subset_v6 (MaxRows S) 3 h3
    exact ⟨P,fun T hT=>max_mem_v8 (hP hT),by omega,three_max_two_reserve_v8 hU hsub hP hPc⟩
  · by_cases hS : S.Nonempty
    · obtain ⟨T,hT⟩ := hS
      obtain ⟨C,hC,_⟩ := maximal_above_v8 hT
      by_cases hD : ∃ D∈MaxRows S, D≠C
      · obtain ⟨D,hD,hne⟩ := hD
        have hp : ({C,D}:Family α)⊆MaxRows S := by
          intro T hT
          simp only [Finset.mem_insert,Finset.mem_singleton] at hT
          rcases hT with hT | hT
          · simpa [hT] using hC
          · simpa [hT] using hD
        have hc : ({C,D}:Family α).card=2 := by simp [hne.symm]
        have he : ({C,D}:Family α)=MaxRows S := Finset.eq_of_subset_of_card_le hp (by omega)
        have hdom : ∀ T∈S, T⊆C ∨ T⊆D := by
          intro U hU'
          obtain ⟨B,hB,hUB⟩ := maximal_above_v8 hU'
          rw [←he] at hB
          simp only [Finset.mem_insert,Finset.mem_singleton] at hB
          rcases hB with h | h
          · exact Or.inl (h ▸ hUB)
          · exact Or.inr (h ▸ hUB)
        exact two_max_two_reserve_v8 hU hsub hC hD hne.symm hdom
      · have hdom : ∀ T∈S, T⊆C := by
          intro U hU'
          obtain ⟨B,hB,hUB⟩ := maximal_above_v8 hU'
          have he : B=C := by by_contra hn; exact hD ⟨B,hB,hn⟩
          exact he ▸ hUB
        obtain ⟨P,hP,hPc,hPh⟩ := one_max_two_reserve_v8 hU hsub hM (max_mem_v8 hC) hdom
        exact ⟨P,hP,by omega,hPh⟩
    · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      exact ⟨∅,by simp,by simp,by intro b; simp [he,freq,column]⟩

#print axioms maximal_above_v8
#print axioms distinct_max_join_v8
#print axioms three_max_two_reserve_v8
#print axioms one_max_two_reserve_v8
#print axioms two_max_two_reserve_v8
#print axioms two_reserve_proper_rows_v8
end Frankl78
