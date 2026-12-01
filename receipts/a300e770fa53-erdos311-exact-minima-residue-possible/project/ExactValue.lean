import Minimum61

namespace ReciprocalMinimum

theorem total_eq_sum (pick : ℕ → Bool) (ds : List ℕ) (h : ds.Nodup) :
    total pick ds = ∑ n ∈ ds.toFinset, if pick n then weight n else 0 := by
  induction ds with
  | nil => simp [total]
  | cons n ds ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp h
    simp [total, ih htail, Finset.sum_insert, hnot]

theorem scaled_sum (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 61) :
    (total (fun d => decide (d ∈ A)) denominators : ℝ) =
      (common : ℝ) * ∑ d ∈ A, (1 : ℝ) / d := by
  have nd : denominators.Nodup := by decide
  have allD : denominators.toFinset = Finset.Icc 1 61 := by decide
  have divs : ∀ d ∈ denominators, d ∣ common := by decide
  rw [total_eq_sum _ _ nd, allD]
  simp only [decide_eq_true_eq, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA,
    Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hmem := hA hd
  have hdpos : 0 < d := (Finset.mem_Icc.mp hmem).1
  have hn : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hin : d ∈ denominators := by simpa [← allD] using hmem
  rw [weight, Nat.cast_div (divs d hin) hn, mul_one_div]

theorem error_formula (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 61) :
    |1 - ∑ d ∈ A, (1 : ℝ) / d| =
    |(common : ℝ) - total (fun d => decide (d ∈ A)) denominators| / common := by
  have hc : (0 : ℝ) < common := by norm_num [common]
  calc
    _ = |((common : ℝ) - total (fun d => decide (d ∈ A)) denominators) / common| := by
      congr 1
      apply (eq_div_iff hc.ne').2
      rw [scaled_sum A hA]
      ring
    _ = _ := by rw [abs_div, abs_of_pos hc]


theorem gap_le_error (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 61)
    (hnz : |1 - ∑ d ∈ A, (1 : ℝ) / d| ≠ 0) :
    (gap : ℝ) / common ≤ |1 - ∑ d ∈ A, (1 : ℝ) / d| := by
  have hc : (0 : ℝ) < common := by norm_num [common]
  rw [error_formula A hA] at hnz ⊢
  apply (div_le_div_iff_of_pos_right hc).mpr
  let pick (d : ℕ) := decide (d ∈ A)
  change (gap : ℝ) ≤ |(common : ℝ) - (total pick denominators : ℝ)|
  by_contra! hsmall
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hsmall
  have hu : total pick denominators ≤ common + gap := by
    exact_mod_cast (show (total pick denominators : ℝ) ≤ (common : ℝ) + gap by linarith)
  have hl : common ≤ total pick denominators + gap := by
    exact_mod_cast (show (common : ℝ) ≤ (total pick denominators : ℝ) + gap by linarith)
  rcases near_one pick (by omega) hu with h | h
  · change |(common : ℝ) - (total pick denominators : ℝ)| / common ≠ 0 at hnz
    simp [h] at hnz
  · rw [h, Nat.cast_add] at hhi hlo
    linarith

theorem witness_error : |1 - ∑ d ∈ witness.toFinset, (1 : ℝ) / d| = (gap : ℝ) / common := by
  have hs : witness.toFinset ⊆ Finset.Icc 1 61 := by decide
  rw [error_formula _ hs]
  have h : total (fun d => decide (d ∈ witness.toFinset)) denominators = common + gap := by
    decide +kernel
  rw [h, Nat.cast_add, sub_add_cancel_left, abs_neg, abs_of_nonneg (by positivity)]

/-- The infimum used in the Formal Conjectures statement, specialized to N = 61. -/
theorem delta_61 :
    sInf {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Finset.Icc (1 : ℕ) 61,
      x = |1 - ∑ d ∈ A, (1 : ℝ) / d|} = 1 / 65852004707580 := by
  have value : (gap : ℝ) / common = 1 / 65852004707580 := by norm_num [gap, common]
  rw [← value]
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨by norm_num [gap, common], witness.toFinset, by decide, witness_error.symm⟩
  · rintro x ⟨hpos, A, hA, rfl⟩
    exact gap_le_error A hA hpos

end ReciprocalMinimum
