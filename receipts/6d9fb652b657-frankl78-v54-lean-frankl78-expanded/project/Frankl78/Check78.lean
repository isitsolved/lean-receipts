import Frankl78.MainV54

/- The bounded result with all family predicates expanded.
No project-specific premise is needed. -/
theorem frankl78_expanded {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty)
    (hc : F.card ≤ 78) :
    ∃ x ∈ F.biUnion id, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card := by
  obtain ⟨A,hA,x,hx⟩ := hne
  obtain ⟨y,hy,hfreq⟩ := Frankl78.frankl_at_most_78_v54 hu ⟨x,A,hA,hx⟩ hc
  exact ⟨y,Frankl78.mem_activeGround.mpr hy,hfreq⟩

#check frankl78_expanded
#print axioms frankl78_expanded
