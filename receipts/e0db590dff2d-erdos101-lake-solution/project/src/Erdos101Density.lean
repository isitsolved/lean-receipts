import FormalConjectures.ErdosProblems.«101»

/-! Extract actual finite positive-density witnesses from failure of the exact original asymptotic statement. -/

namespace Erdos101Adapter
open EuclideanGeometry Filter Asymptotics

theorem finiteWitnesses
    (h : ¬ ((fun n => (Erdos101.numLinesWithFourPointMax n : ℝ)) =o[atTop]
      (fun n => (n : ℝ)^2))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ m : ℕ,
      ∃ (n : ℕ) (S : Set ℝ²), m ≤ n ∧ S.ncard = n ∧ S.Finite ∧
        NonCollinearFor 5 S ∧ δ * (n : ℝ)^2 < ((linesWithPointsFor 4 S).ncard : ℝ) := by
  classical
  rw [Asymptotics.isLittleO_iff] at h
  push Not at h
  obtain ⟨c, hc, hfreq⟩ := h
  let δ : ℝ := min c 1
  refine ⟨δ, lt_min hc zero_lt_one, min_le_right _ _, ?_⟩
  intro m
  obtain ⟨n, hn, he⟩ : ∃ n : ℕ, m ≤ n ∧
      ¬ ‖(Erdos101.numLinesWithFourPointMax n : ℝ)‖ ≤ c * ‖(n : ℝ)^2‖ := by
    by_contra! habs
    exact hfreq (eventually_atTop.mpr ⟨m, fun b hb => not_lt_of_ge (habs b hb)⟩)
  have hpow : (0 : ℝ) ≤ (n : ℝ)^2 := sq_nonneg _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpow] at he
  have hlarge : δ * (n : ℝ)^2 < (Erdos101.numLinesWithFourPointMax n : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) hpow) (lt_of_not_ge he)
  by_contra! hnone
  have hnone' (S : Set ℝ²) (hS₁ : S.ncard = n) (hS₂ : S.Finite)
      (hS₃ : NonCollinearFor 5 S) : ((linesWithPointsFor 4 S).ncard : ℝ) ≤ δ * (n : ℝ)^2 :=
    hnone n S hn hS₁ hS₂ hS₃
  let k := ⌊δ * (n : ℝ)^2⌋₊
  have hk : ∀ b ∈ {((linesWithPointsFor 4 S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}, b ≤ k := by
    rintro _ ⟨S, hS₁, hS₂, hS₃, rfl⟩
    exact Nat.le_floor (hnone' S hS₁ hS₂ hS₃)
  have hs : Erdos101.numLinesWithFourPointMax n ≤ k := by
    unfold Erdos101.numLinesWithFourPointMax
    exact (csSup_le_iff' ⟨k, hk⟩).mpr hk
  exact (not_le_of_gt hlarge)
    ((show (Erdos101.numLinesWithFourPointMax n : ℝ) ≤ (k : ℝ) by exact_mod_cast hs).trans
      (Nat.floor_le (mul_nonneg (le_of_lt (lt_min hc zero_lt_one)) hpow)))

end Erdos101Adapter
