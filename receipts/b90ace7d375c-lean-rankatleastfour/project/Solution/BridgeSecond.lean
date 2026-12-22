import Mathlib
import Solution.Bridge
import Solution.SecondForm

/-!
# Remark 2, second form: the bridge to the source's curve at `k = k₂(m)`
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace Solution

lemma V_ne : (19 * mK ^ 2 - 259 : Qm) ≠ 0 := by
  have := qd'_ne_zero (α := 19) (β := -259) (by norm_num); simpa [sub_eq_add_neg] using this

/-- `u = 1/(19m² - 259)`. -/
noncomputable def vInv : Qm := (19 * mK ^ 2 - 259)⁻¹

lemma split_source_second : IsSplit (Defs.E4k (k2Of mK)).toAffine
    (vInv ^ 2 * Second.E1) (vInv ^ 2 * Second.E2) (vInv ^ 2 * Second.E3) := by
  have h1 : vInv ^ 2 * Second.E1 = -(Defs.b (k2Of mK) * Defs.c (k2Of mK)) := by
    rw [Second.E_eq_scaled.1, vInv]; field_simp [V_ne]; rfl
  have h2 : vInv ^ 2 * Second.E2 = -(Defs.a (k2Of mK) * Defs.c (k2Of mK)) := by
    rw [Second.E_eq_scaled.2.1, vInv]; field_simp [V_ne]; rfl
  have h3 : vInv ^ 2 * Second.E3 = -(Defs.a (k2Of mK) * Defs.b (k2Of mK)) := by
    rw [Second.E_eq_scaled.2.2, vInv]; field_simp [V_ne]; rfl
  rw [h1, h2, h3]
  exact ⟨rfl, rfl, by show _ = _; simp only [Defs.E4k]; ring,
    by show _ = _; simp only [Defs.E4k]; ring, by show _ = _; simp only [Defs.E4k]; ring⟩

/-- **Remark 2 (second form).** `rank E_{4,k₂(m)}(ℚ(m)) ≥ 4` for the source's curve at
`k₂(m) = (63 - 5m²)/(19m² - 259)`. -/
theorem rankAtLeastFour_second :
    (4 : Cardinal) ≤ Module.rank ℤ (Defs.E4k (k2Of mK)).toAffine.Point := by
  have li := Second.rank_ge_four_points.map'
    (scaleHom Second.split1 split_source_second (inv_ne_zero V_ne)).toIntLinearMap
    (LinearMap.ker_eq_bot.2 (scaleHom_injective Second.split1 split_source_second (inv_ne_zero V_ne)))
  simpa using li.cardinal_le_rank

end Solution
