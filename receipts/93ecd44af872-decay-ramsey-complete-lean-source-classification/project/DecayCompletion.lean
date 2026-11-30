import DecayEdgeRefinement
import DecayClassification

namespace DecayClassification

/-- If finitely many integer capacities can accommodate the entire edge set,
any partial coloring respecting all capacities extends without recoloring
already colored edges. Colors of the partial coloring may lie outside pool. -/
theorem extend_partial {α : Type*} [DecidableEq α] (E F : Finset α) (sub : F ⊆ E)
    (c : α → ℕ) (cap : ℕ → ℕ) (pool : Finset ℕ)
    (partial_ok : ∀ i, (F.filter (fun e => c e = i)).card ≤ cap i)
    (capacity : E.card ≤ ∑ i ∈ pool, cap i) :
    ∃ c' : α → ℕ, (∀ e ∈ F, c' e = c e) ∧
      ∀ i, (E.filter fun e => c' e = i).card ≤ cap i := by
  classical
  let left := E \ F
  let used i := (F.filter (fun e => c e = i)).card
  let free i := cap i - used i
  have hused : ∑ i ∈ pool, used i ≤ F.card := by
    dsimp [used]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have split : (∑ i ∈ pool, free i) + (∑ i ∈ pool, used i) = ∑ i ∈ pool, cap i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (partial_ok i))
  have hleft : left.card ≤ ∑ i ∈ pool, free i := by
    dsimp [left]; rw [Finset.card_sdiff_of_subset sub]; omega
  obtain ⟨f,hinj,hrange⟩ := DecayEdgeRefinement.assign_one left pool free hleft
  let c' e := if e ∈ F then c e else (f e).1
  refine ⟨c',fun e he => by simp [c',he],?_⟩
  intro i
  have hnew : (left.filter (fun e => (f e).1 = i)).card ≤ free i := by
    calc
      _ ≤ (Finset.range (free i)).card := by
        apply Finset.card_le_card_of_injOn (fun e => (f e).2)
        · intro e he
          obtain ⟨he,eq⟩ := Finset.mem_filter.mp he
          exact Finset.mem_range.mpr (eq ▸ (hrange e he).2)
        · intro e he z hz eq
          obtain ⟨he,ei⟩ := Finset.mem_filter.mp he
          obtain ⟨hz,zi⟩ := Finset.mem_filter.mp hz
          exact hinj he hz (Prod.ext (ei.trans zi.symm) eq)
      _ = _ := Finset.card_range _
  have cover : E.filter (fun e => c' e = i) ⊆
      (F.filter (fun e => c e = i)) ∪ (left.filter (fun e => (f e).1 = i)) := by
    intro e he
    obtain ⟨he,eq⟩ := Finset.mem_filter.mp he
    by_cases old : e ∈ F
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨old,by simpa [c',old] using eq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨he,old⟩,by simpa [c',old] using eq⟩)
  have card := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  change _ ≤ used i + _ at card
  have hsum : free i + used i = cap i := Nat.sub_add_cancel (partial_ok i)
  omega

/-- A fixed finite prefix of the original positive caps has enough integer
slots for all edges once the number of edges is large enough. -/
theorem eventual_capacity (a : ℕ → ℝ) (m : ℕ) (hm : 1 < ∑ i ∈ Finset.range m, a i) :
    ∃ B : ℕ, ∀ E ≥ B, E ≤ ∑ i ∈ Finset.range m, ⌊a i*E⌋₊ := by
  let total := ∑ i ∈ Finset.range m, a i
  have pos : 0 < total-1 := by dsimp [total]; linarith
  obtain ⟨B,hB⟩ := exists_nat_gt ((m:ℝ)/(total-1))
  refine ⟨B,?_⟩
  intro E hE
  have hBE : (B:ℝ) ≤ E := by exact_mod_cast hE
  have room := (div_lt_iff₀ pos).mp (hB.trans_le hBE)
  have floors := Finset.sum_le_sum (s := Finset.range m) (fun i (_ : i ∈ Finset.range m) =>
    (Nat.lt_floor_add_one (a i * (E:ℝ))).le)
  rw [← Finset.sum_mul, Finset.sum_add_distrib] at floors
  have hreal : (E:ℝ) ≤ ∑ i ∈ Finset.range m, (⌊a i*E⌋₊:ℝ) := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at floors
    dsimp [total] at room
    nlinarith
  exact_mod_cast hreal

#print axioms extend_partial

end DecayClassification
