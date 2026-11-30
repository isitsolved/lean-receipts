import CarpetFaces
import CarpetGeometry

namespace Carpet

theorem dupHits_unique {N : ℕ} (hN : 3 ≤ N) {p : Port} {s t : Dir}
    (hs : DupHits N p s) (ht : DupHits N p t) : s=t := by
  obtain ⟨b,d⟩ := p
  obtain ⟨i,his,hi⟩ := hs
  obtain ⟨j,hjt,hj⟩ := ht
  have e := his.symm.trans hjt
  have hiN := i.isLt
  have hjN := j.isLt
  fin_cases d <;> fin_cases s <;> fin_cases t <;> first | rfl | (simp [edge] at e hi hj <;> omega)

private theorem endCases {N : ℕ} {p : Port} {s : Dir} (h : EndHits N p s) :
    s=p.2 ∨ (s=p.2+3 ∧ p.1=edge N p.2 0) ∨ (s=p.2+1 ∧ p.1=edge N p.2 ((N:ℤ)-1)) := by
  rcases h with ⟨i,rfl⟩ | rfl | rfl
  · exact Or.inl rfl
  · right; right
    fin_cases s <;> simp [edge]
  · right; left
    fin_cases s <;> simp [edge]

private theorem endpoints_ne {N : ℕ} (hN : 3 ≤ N) (s : Dir) :
    edge N s 0 ≠ edge N s ((N:ℤ)-1) := by
  fin_cases s <;> simp [edge] <;> omega

open Classical in
theorem endHits_card_le {N : ℕ} (hN : 3 ≤ N) (p : Port) :
    (Finset.univ.filter (fun s => EndHits N p s)).card ≤ 2 := by
  by_cases h : p.1=edge N p.2 0
  · have sub : (Finset.univ.filter (fun s => EndHits N p s)) ⊆ {p.2,p.2+3} := by
      intro s hs
      rcases endCases (Finset.mem_filter.mp hs).2 with h1|⟨h1,_⟩|⟨_,he⟩
      · simp [h1]
      · simp [h1]
      · exact (endpoints_ne hN p.2 (h.symm.trans he)).elim
    exact (Finset.card_le_card sub).trans (Finset.card_le_two)
  · have sub : (Finset.univ.filter (fun s => EndHits N p s)) ⊆ {p.2,p.2+1} := by
      intro s hs
      rcases endCases (Finset.mem_filter.mp hs).2 with h1|⟨_,he⟩|⟨h1,_⟩
      · simp [h1]
      · exact (h he).elim
      · simp [h1]
    exact (Finset.card_le_card sub).trans (Finset.card_le_two)

open Classical in
theorem endHits_card_eq_two {N : ℕ} {p : Port}
    (hc : (Finset.univ.filter fun s => EndHits N p s).card=2) :
    p.1=edge N p.2 0 ∨ p.1=edge N p.2 ((N:ℤ)-1) := by
  by_contra! h
  have sub : (Finset.univ.filter fun s => EndHits N p s) ⊆ {p.2} := by
    intro s hs
    rcases endCases (Finset.mem_filter.mp hs).2 with h1|⟨_,he⟩|⟨_,he⟩
    · simpa using h1
    · exact (h.1 he).elim
    · exact (h.2 he).elim
  have hb := Finset.card_le_card sub
  simp [hc] at hb

end Carpet
