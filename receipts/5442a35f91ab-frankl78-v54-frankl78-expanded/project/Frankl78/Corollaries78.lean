import Frankl78.MainV54

/- A formulation with no equality instance or custom predicate in the
   statement. The output includes the witnessing subfamily itself. -/
theorem frankl78_witness {α : Type*} (F : Finset (Finset α))
    (hu : ∀ A ∈ F, ∀ B ∈ F, ∃ C ∈ F, ∀ x, x ∈ C ↔ x ∈ A ∨ x ∈ B)
    (hne : ∃ A ∈ F, ∃ x, x ∈ A) (hc : F.card ≤ 78) :
    ∃ x, ∃ G : Finset (Finset α), G ⊆ F ∧ (∀ A ∈ G, x ∈ A) ∧ F.card ≤ 2 * G.card := by
  classical
  have uc : Frankl78.UC F := by
    intro A hA B hB
    obtain ⟨C,hC,h⟩ := hu A hA B hB
    have he : C = A ∪ B := by
      ext x
      rw [Finset.mem_union]
      exact h x
    exact he ▸ hC
  obtain ⟨A,hA,x,hx⟩ := hne
  obtain ⟨p,_,hp⟩ := Frankl78.frankl_at_most_78_v54 uc ⟨x,A,hA,hx⟩ hc
  exact ⟨p,F.filter (fun A=>p∈A),Finset.filter_subset _ _,fun _ h=>(Finset.mem_filter.mp h).2,hp⟩

theorem frankl78_exact {α : Type*} (F : Finset (Finset α))
    (hu : ∀ A ∈ F, ∀ B ∈ F, ∃ C ∈ F, ∀ x, x ∈ C ↔ x ∈ A ∨ x ∈ B)
    (hc : F.card = 78) :
    ∃ x, ∃ G : Finset (Finset α), G ⊆ F ∧ (∀ A ∈ G, x ∈ A) ∧ 39 ≤ G.card := by
  classical
  have hne : ∃ A ∈ F, ∃ x, x ∈ A := by
    by_contra! h
    have hb : F ⊆ {∅} := by
      intro A hA
      apply Finset.mem_singleton.mpr
      exact Finset.not_nonempty_iff_eq_empty.mp (fun ⟨x,hx⟩=>h A hA x hx)
    have h1 := Finset.card_le_card hb
    rw [Finset.card_singleton] at h1
    omega
  obtain ⟨x,G,hG,ha,hg⟩ := frankl78_witness F hu hne hc.le
  exact ⟨x,G,hG,ha,by omega⟩

#check frankl78_witness
#print axioms frankl78_witness
#check frankl78_exact
#print axioms frankl78_exact
