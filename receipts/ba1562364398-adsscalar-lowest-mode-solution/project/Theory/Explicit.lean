import Theory.AdSAnalyticEvolution

/-! A direct quantitative statement for the regular fields, with the radii and data explicit. -/
namespace Theory.AdSAnalytic
noncomputable section
set_option autoImplicit false
open Set Theory.AdSConverge Theory.DoubleSeries

/-- Uniform time of existence for the lowest-mode family, on the full radial interval. -/
theorem lowest_mode_solution {c : ℝ} (hc : |c| ≤ 1 / 400000) :
    (F c).Solves (1 / 60000) 2 ∧ (∀ y ∈ Icc (0 : ℝ) 1, (F c).Ψ (0, y) = c) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, (F c).X (0, y) = 0) ∧
      ∀ t ∈ Ioo (-(1 / 60000 : ℝ)) (1 / 60000), ∀ y ∈ Icc (0 : ℝ) 1,
        99 / 100 ≤ (F c).A (t, y) := by
  have hall := hyp_all hc
  refine solves_of_converges (b := 30000) c (by norm_num) (by norm_num)
    (DoubleSeriesEval.evalCalculus _ _) (converges_box fun M => (hall M).psi)
    (converges_box fun M => (hall M).chi) (converges_box fun M => tame_A (hall M) hc)
    (converges_box fun M => tame_δ (hall M)) (converges_box fun M => tame_P (hall M) hc)
    (converges_box fun M => tame_Mm (hall M) hc) (by norm_num) (by norm_num) ?_
  intro m n
  have h := (tame_one_sub_A (hall m) hc).coeff_le le_rfl (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 4) n
  rw [show (60000 : ℝ) / (4 - 2) = 30000 by norm_num] at h
  exact h

/-- The centre value begins at c with quadratic time coefficient -8c. -/
theorem centre_coefficient (c : ℝ) : coeff₂ (AdSSeries.psi c) 2 0 = -8 * c :=
  AdSSeries.coeff₂_psi_two_zero c

end
end Theory.AdSAnalytic
