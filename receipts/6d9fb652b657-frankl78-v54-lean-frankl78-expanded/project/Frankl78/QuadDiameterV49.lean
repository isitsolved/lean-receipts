import Frankl78.TenBudgetV49

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem quad_union_defect_v49 {A B C : Finset α}
    (ha : A.card=4) (hb : B.card=4) (hc : C.card=4)
    (hca : (C ∪ A).card ≤ 5) (hcb : (C ∪ B).card ≤ 5)
    (ho : ¬C ⊆ A ∪ B) : 3 ≤ (C ∩ (A ∩ B)).card := by
  have h1 := Finset.card_union_add_card_inter C A
  have h2 := Finset.card_union_add_card_inter C B
  have h3 := Finset.card_union_add_card_inter (C ∩ A) (C ∩ B)
  have hu : (C ∩ A) ∪ (C ∩ B) = C ∩ (A ∪ B) := by ext; simp; tauto
  have hi : (C ∩ A) ∩ (C ∩ B) = C ∩ (A ∩ B) := by ext; simp; tauto
  rw [hu,hi] at h3
  have h4 : (C ∩ (A ∪ B)).card < C.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,?_⟩
    intro he
    apply ho
    exact he ▸ (show C ∩ (A ∪ B) ⊆ A ∪ B from Finset.inter_subset_right)
  omega

theorem quad_diameter_v49 {U : Finset α} (hU : U.card=10)
    (hf : ∀ A∈F, A.card=4 ∧ A ⊆ U)
    (hpair : ∀ A∈F, ∀ B∈F, (A ∪ B).card ≤ 6)
    (huniq : ∀ A∈F, ∀ B∈F, (A ∪ B).card=6 →
      ∀ C∈F, ∀ D∈F, (C ∪ D).card=6 → A ∪ B=C ∪ D) :
    F.card ≤ 15 := by
  classical
  by_cases hm : ∃ A∈F, ∃ B∈F, (A ∪ B).card=6
  · obtain ⟨A,hA,B,hB,h6⟩ := hm
    have hsub : F ⊆ (A∪B).powersetCard 4 := by
      intro C hC
      refine Finset.mem_powersetCard.mpr ⟨?_,(hf C hC).1⟩
      by_contra hn
      have hs : ∀ T∈F, (C∪T).card≤5 := by
        intro T hT
        have hp := hpair C hC T hT
        by_contra h
        have he := huniq A hA B hB h6 C hC T hT (by omega)
        apply hn
        rw [he]
        exact Finset.subset_union_left
      have ha := (hf A hA).1
      have hb := (hf B hB).1
      have h3 := quad_union_defect_v49 ha hb (hf C hC).1 (hs A hA) (hs B hB) hn
      have h2 := Finset.card_union_add_card_inter A B
      have hi := Finset.card_le_card (show C∩(A∩B) ⊆ A∩B from Finset.inter_subset_right)
      omega
    have h := Finset.card_le_card hsub
    rw [Finset.card_powersetCard,h6] at h
    exact h.trans (by decide)
  have hs : ∀ A∈F, ∀ B∈F, (A∪B).card≤5 := by
    intro A hA B hB
    have hp := hpair A hA B hB
    by_contra h
    exact hm ⟨A,hA,B,hB,by omega⟩
  by_cases h0 : F.card ≤ 1
  · omega
  obtain ⟨A,hA⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  have he := Finset.card_erase_add_one hA
  obtain ⟨B,hB'⟩ := Finset.card_pos.mp (show 0 < (F.erase A).card by omega)
  obtain ⟨hne,hB⟩ := Finset.mem_erase.mp hB'
  have ha := (hf A hA).1
  have hb := (hf B hB).1
  have h5 : (A∪B).card=5 := by
    have hu := hs A hA B hB
    by_contra h
    have haa : A=A∪B := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    have hbb : B=A∪B := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
    exact hne (hbb.trans haa.symm)
  have h3 : (A∩B).card=3 := by have := Finset.card_union_add_card_inter A B; omega
  have hsub : F ⊆ (A∪B).powersetCard 4 ∪ U.image (fun x => insert x (A∩B)) := by
    intro C hC
    have hc := (hf C hC).1
    by_cases h : C ⊆ A∪B
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_powersetCard.mpr ⟨h,hc⟩))
    have hcut := quad_union_defect_v49 ha hb hc (hs C hC A hA) (hs C hC B hB) h
    have hsC : A∩B ⊆ C := by
      have heq : C∩(A∩B) = A∩B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact heq ▸ (show C∩(A∩B) ⊆ C from Finset.inter_subset_left)
    have hh := Finset.card_sdiff_add_card_eq_card hsC
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (C \ (A∩B)).card by omega)
    obtain ⟨hxC,hxAB⟩ := Finset.mem_sdiff.mp hx
    apply Finset.mem_union.mpr
    refine Or.inr (Finset.mem_image.mpr ⟨x,(hf C hC).2 hxC,?_⟩)
    exact Finset.eq_of_subset_of_card_le (Finset.insert_subset hxC hsC)
      (by rw [Finset.card_insert_of_not_mem hxAB];omega)
  have ht := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_powersetCard,h5] at ht
  have hi := Finset.card_image_le (s:=U) (f:=fun x => insert x (A∩B))
  have h54 : Nat.choose 5 4=5 := by decide
  omega


/-- If a union has size at least seven, the other four-set contains
some fixed three-subset of the difference. -/
theorem quad_large_union_v49 {U A D : Finset α}
    (hU : U.card=10) (hA : A.card=4) (hs : A⊆D) (hD : 7≤D.card)
    (hd : D⊆U) :
    ∃ T : Family α, T.card ≤ 7 ∧ ∀ C : Finset α, C.card=4 → C∪A=D → C∈T := by
  have hda := Finset.card_sdiff_add_card_eq_card hs
  obtain ⟨X,hX,hX3⟩ := select_card_subset_v6 (D\A) 3 (by omega)
  have hXU : X ⊆ U := fun _ hx => hd (Finset.mem_sdiff.mp (hX hx)).1
  have hx7 := Finset.card_sdiff_add_card_eq_card hXU
  refine ⟨(U\X).image (fun x => insert x X),Finset.card_image_le.trans (by omega),?_⟩
  intro C hc he
  have hCX : X⊆C := by
    intro y hy
    obtain ⟨hyD,hyA⟩ := Finset.mem_sdiff.mp (hX hy)
    rw [←he] at hyD
    exact (Finset.mem_union.mp hyD).resolve_right hyA
  have hh := Finset.card_sdiff_add_card_eq_card hCX
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (C\X).card by omega)
  obtain ⟨hxC,hxX⟩ := Finset.mem_sdiff.mp hx
  have hxD : x∈D := by rw [←he]; exact Finset.mem_union.mpr (Or.inl hxC)
  refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hd hxD,hxX⟩,?_⟩
  exact Finset.eq_of_subset_of_card_le (Finset.insert_subset hxC hCX)
    (by rw [Finset.card_insert_of_not_mem hxX];omega)

/-- One exceptional union of rank six through eight still bounds the
number of four-sets. The statement only counts physical members of F. -/
theorem root_quad_diameter_v49 (R : Root F) (hn : (activeGround F).card=10)
    {G : Family α} (hG : G⊆F)
    (hs : (F.filter (fun T => 6≤T.card ∧ T.card≤8)).card≤1) :
    (G.filter (fun A=>A.card=4)).card≤15 := by
  let H := G.filter (fun A => A.card=4)
  let Y := F.filter (fun T => 6≤T.card ∧ T.card≤8)
  have hh : ∀ A∈H, A.card=4 ∧ A ∈ F := by
    intro A hA
    exact ⟨(Finset.mem_filter.mp hA).2,hG (Finset.mem_filter.mp hA).1⟩
  have hf : ∀ A∈H, A.card=4 ∧ A ⊆ activeGround F :=
    fun A hA => ⟨(hh A hA).1,crown_member_ground (hh A hA).2⟩
  have hy : ∀ A∈H, ∀ B∈H, 6≤(A∪B).card → A∪B ∈ Y := by
    intro A hA B hB h6
    have ha := (hh A hA).1
    have hb := (hh B hB).1
    have hu := Finset.card_union_le A B
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A (hh A hA).2 B (hh B hB).2,h6,by omega⟩
  have hu : ∀ A∈Y, ∀ B∈Y, A=B := Finset.card_le_one.mp hs
  change H.card≤15
  by_cases hm : ∃ A∈H, ∃ B∈H, 7≤(A∪B).card
  · obtain ⟨A,hA,B,hB,h7⟩ := hm
    have hD := hy A hA B hB (by omega)
    have hsub := Finset.union_subset (hf A hA).2 (hf B hB).2
    have ha := (hf A hA).1
    have hb := (hf B hB).1
    obtain ⟨P,hP,hp⟩ := quad_large_union_v49 hn ha Finset.subset_union_left h7 hsub
    obtain ⟨Q,hQ,hq⟩ := quad_large_union_v49 hn hb Finset.subset_union_right h7 hsub
    have hHQ : H ⊆ P ∪ Q := by
      intro C hC
      have hc := (hh C hC).1
      by_cases hp' : 6≤(C∪A).card
      · exact Finset.mem_union.mpr (Or.inl (hp C hc (hu _ (hy C hC A hA hp') _ hD)))
      by_cases hq' : 6≤(C∪B).card
      · exact Finset.mem_union.mpr (Or.inr (hq C hc (hu _ (hy C hC B hB hq') _ hD)))
      have h1 := Finset.card_union_add_card_inter C A
      have h2 := Finset.card_union_add_card_inter C B
      have h3 := Finset.card_union_add_card_inter (C ∩ A) (C ∩ B)
      have h4 := Finset.card_union_add_card_inter A B
      have h5 := Finset.card_le_card (show (C∩A)∪(C∩B)⊆C from
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      have h6 := Finset.card_le_card (show (C∩A)∩(C∩B)⊆A∩B from
        Finset.inter_subset_inter Finset.inter_subset_right Finset.inter_subset_right)
      omega
    have h14 := (Finset.card_le_card hHQ).trans (Finset.card_union_le _ _)
    omega
  · apply quad_diameter_v49 hn hf
    · intro A hA B hB
      by_contra h
      exact hm ⟨A,hA,B,hB,by omega⟩
    · intro A hA B hB hab C hC D hD hcd
      exact hu _ (hy A hA B hB hab.ge) _ (hy C hC D hD hcd.ge)

#print axioms root_quad_diameter_v49
end Frankl78
