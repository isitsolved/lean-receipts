import DecayClassification
import DecayEdgeRefinement

namespace DecayClassification

/-- From strict excess on some finite prefix of each tail, construct the actual
first-crossing blocks and obtain arbitrarily large simultaneous cutoffs. -/
theorem good_blocks (d b : ℕ → ℝ) (hd : Antitone d) (hd0 : ∀ i, 0 ≤ d i)
    (hb : ∀ j, 0 < b j)
    (excess : ∀ s, ∃ l ≥ s, ∑ i ∈ Finset.Icc s l, d i > ∑ i ∈ Finset.Icc s l, 20*b i) :
    ∀ N, ∃ J ≥ N, 4*b J ≤ d J ∧
      ∀ j ≤ J, d j < 4*b j → ∃ B ⊆ Finset.Icc j J,
        16*b j ≤ ∑ i ∈ B, d i ∧ ∀ i ∈ B, d i ≤ 4*b j := by
  classical
  have first : ∀ j, ∃ l, j ≤ l ∧ 16*b j ≤ ∑ i ∈ Finset.Icc j l, d i := by
    intro j
    obtain ⟨l, hjl, h⟩ := excess j
    have term := Finset.single_le_sum (s := Finset.Icc j l) (f := fun i => 20*b i)
      (fun i _ => by linarith [hb i]) (Finset.mem_Icc.mpr ⟨le_rfl,hjl⟩)
    exact ⟨l,hjl, by linarith [hb j]⟩
  let m (j : ℕ) := Nat.find (first j)
  let block (j : ℕ) := if d j < 4*b j then Finset.Icc j (m j) else ∅
  have left : ∀ j i, i ∈ block j → j ≤ i := by
    intro j i hi
    by_cases h : d j < 4*b j
    · exact (Finset.mem_Icc.mp (by simpa [block,h] using hi)).1
    · simp [block,h] at hi
  have interval : ∀ j i k, i ∈ block j → j ≤ k → k ≤ i → k ∈ block j := by
    intro j i k hi hjk hki
    by_cases h : d j < 4*b j
    · simp only [block,h,if_true,Finset.mem_Icc] at hi ⊢
      exact ⟨hjk,hki.trans hi.2⟩
    · simp [block,h] at hi
  have cost : ∀ j, ∑ i ∈ block j, d i ≤ 20*b j := by
    intro j
    by_cases h : d j < 4*b j
    · simp only [block,h,if_true]
      have hjm : j ≤ m j := (Nat.find_spec (first j)).1
      by_cases eq : j = m j
      · rw [← eq]; simp; linarith [hb j]
      · obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m j ≠ 0)
        have hjv : j ≤ v := by omega
        have prev := Nat.find_min (first j) (m := v) (by change v < m j; omega)
        have below : ∑ i ∈ Finset.Icc j v, d i < 16*b j := by
          by_contra! hn; exact prev ⟨hjv,hn⟩
        have split : Finset.Icc j (v+1) = insert (v+1) (Finset.Icc j v) := by
          ext i
          simp only [Finset.mem_insert,Finset.mem_Icc]
          omega
        rw [hv, split, Finset.sum_insert]
        · have dl : d (v+1) ≤ d j := hd (by omega)
          linarith
        · simp
    · simp [block,h]; linarith [hb j]
  intro N
  obtain ⟨J,hJN,hJ⟩ := DecayRamseyPacking.unbounded_uncovered d b hd0 block left interval cost
    (fun s => (excess s).imp (fun l h => h.2)) N
  have inside (j : ℕ) (h : d j < 4*b j) : j ∈ block j := by
    simp [block,h,(Nat.find_spec (first j)).1, m]
  have good : 4*b J ≤ d J := le_of_not_gt (fun h => hJ J (inside J h))
  refine ⟨J,hJN,good,?_⟩
  intro j hj h
  refine ⟨block j, ?_, ?_, ?_⟩
  · intro i hi
    exact Finset.mem_Icc.mpr ⟨left _ _ hi, le_of_not_gt (fun hlt => hJ j (interval j i J hi hj hlt.le))⟩
  · simpa [block,h,m] using (Nat.find_spec (first j)).2
  · exact fun i hi => (hd (left _ _ hi)).trans h.le

end DecayClassification
