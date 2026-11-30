import DecayRegularFamily
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace DecayClassification

theorem edges_card_choose_two (n : ℕ) : (edges n).card = n.choose 2 := by
  classical
  apply le_antisymm (edge_count_le n)
  let S := (Finset.univ : Finset (Fin n)).powersetCard 2
  have h : S.card ≤ (edges n).card := by
    apply Finset.card_le_card_of_surjOn fun e => ({e.1,e.2} : Finset (Fin n))
    intro s hs
    change s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 at hs
    obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    rcases ne.lt_or_gt with h | h
    · exact ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    · exact ⟨(y,x),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,Finset.pair_comm ..⟩
  simpa [S] using h

/-- The budget in the source is the fraction of unordered complete-graph edges. -/
theorem bounded_iff_choose_two {n : ℕ} (a : ℕ → ℝ) (c : Fin n × Fin n → ℕ) :
    Bounded a c ↔ ∀ i, (((edges n).filter fun e => c e = i).card : ℝ) ≤ a i * (n.choose 2 : ℝ) := by
  simp only [Bounded, edges_card_choose_two]

/-- The source uses positive color labels; after r colors the first remaining
index is r in the zero-based representation. Summability excludes infinite tails. -/
def SmallTails (a : ℕ → ℝ) : Prop :=
  Summable a ∧ ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ r : ℕ, r ≥ max 2 N ∧
    (∑' j, a (r+j)) < (r:ℝ)^(-(C*(r:ℝ)))

private theorem shift_sum {a : ℕ → ℝ} {r : ℕ} {u : ℝ} (ha : ∀ i, 0 ≤ a i)
    (bounds : ∀ l, ∑ i ∈ Finset.Ico r l, a i ≤ u) :
    Summable a ∧ (∑' j, a (r+j)) ≤ u := by
  have h : ∀ m, ∑ j ∈ Finset.range m, a (r+j) ≤ u := by
    intro m
    simpa [Finset.sum_Ico_eq_sum_range] using bounds (r+m)
  have s := summable_of_sum_range_le (fun j => ha (r+j)) h
  refine ⟨(summable_nat_add_iff r).mp ?_,s.tsum_le_of_sum_range_le h⟩
  simpa only [Nat.add_comm] using s

theorem tail_test_iff_small_tails (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    TailTest a ↔ SmallTails a := by
  constructor
  · intro test
    obtain ⟨r,_,u,_,hu⟩ := test 1 (by decide) 2
    refine ⟨(shift_sum ha hu).1,?_⟩
    intro C hC N
    obtain ⟨p,hp⟩ := exists_nat_gt C
    have p0 : 0 < p := by exact_mod_cast (hC.trans hp)
    obtain ⟨r,hr,u,hu,hb⟩ := test p p0 N
    refine ⟨r,hr,?_⟩
    have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have pos : 0 < (r:ℝ)^(p*r) := pow_pos (by linarith) _
    have inv : u < ((r:ℝ)^(p*r))⁻¹ := by rw [← one_div]; exact (lt_div_iff₀ pos).mpr hu
    have base : ((r:ℝ)^(p*r))⁻¹ = (r:ℝ)^(-((p:ℝ)*r)) := by
      rw [Real.rpow_neg (by linarith)]
      norm_cast
    apply ((shift_sum ha hb).2.trans_lt inv).trans_le
    rw [base]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by nlinarith [mul_le_mul_of_nonneg_right hp.le (Nat.cast_nonneg r)])
  · rintro ⟨summ,prop⟩ p hp N
    obtain ⟨r,hr,h⟩ := prop p (by exact_mod_cast hp) N
    let t := ∑' j, a (r+j)
    refine ⟨r,hr,t,?_,?_⟩
    · have hr0 : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
      have e : (r:ℝ)^(-((p:ℝ)*r)) = 1/((r:ℝ)^(p*r)) := by
        rw [Real.rpow_neg hr0.le,one_div]
        norm_cast
      rw [e] at h
      exact (lt_div_iff₀ (pow_pos hr0 _)).mp h
    · intro l
      have tail : Summable (fun j => a (r+j)) := by
        simpa only [Nat.add_comm] using (summable_nat_add_iff r).mpr summ
      rw [Finset.sum_Ico_eq_sum_range]
      exact tail.sum_le_tsum _ (fun j _ => ha (r+j))

/-- Full classification with real exponents and the ordinary infinite tail sum,
for all source-admissible sequences, including sequences of divergent sum. -/
theorem source_classification (a : ℕ → ℝ) (ha : Admissible a) :
    DecayRamsey a ↔ Summable a ∧ ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ r : ℕ, r ≥ max 2 N ∧
      (∑' j, a (r+j)) < (r:ℝ)^(-(C*(r:ℝ))) :=
  (decay_ramsey_iff_tail_test a ha).trans (tail_test_iff_small_tails a fun i => (ha.2.1 i).le)

#print axioms source_classification

end DecayClassification
