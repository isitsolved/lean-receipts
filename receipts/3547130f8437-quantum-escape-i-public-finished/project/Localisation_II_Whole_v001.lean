import Localisation_II_Absolute_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter.Line

variable {W : ℤ → ℝ} {K : ℝ}

def exterior (r : ℝ) (z : States) := ‖z - crop r z‖^2

theorem exterior_eq (r : ℝ) (z : States) : exterior r z = ‖z‖^2 - ‖crop r z‖^2 := by
  rw [eq_sub_iff_add_eq, exterior, sq_norm, sq_norm, sq_norm,
    ← (sq_sum _).tsum_add (sq_sum _)]
  apply tsum_congr
  intro j
  change ‖z j - crop r z j‖^2 + ‖crop r z j‖^2 = _
  rw [crop_at]
  split <;> simp

theorem exterior_sum (r : ℝ) (z : States) :
    exterior r z = ∑' j : ℤ, if r < |(j:ℝ)| then ‖z j‖^2 else 0 := by
  rw [exterior, sq_norm]
  apply tsum_congr
  intro j
  change ‖z j - crop r z j‖^2 = _
  rw [crop_at]
  by_cases h : r < |(j:ℝ)|
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

theorem exterior_lower (hw : ∀ j, |W j| ≤ K) (z a : States) (t r : ℝ) :
    ‖z‖^2 - (‖crop r (U (H hw) t a)‖ + ‖z-a‖)^2 ≤ exterior r (U (H hw) t z) := by
  rw [exterior_eq, U_norm (self hw)]
  apply sub_le_sub_left
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    _ = ‖crop r (U (H hw) t a) + crop r (U (H hw) t (z-a))‖ := by
      rw [← map_add, ← map_add, add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans
      (add_le_add le_rfl ((crop_le r _).trans_eq (U_norm (self hw) t (z-a))))

theorem mixed_escape (hw : ∀ j, |W j| ≤ K) (z : States)
    {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    ‖proj (self hw) z‖^2 ≤
      liminf (fun t => exterior (R t) (U (H hw) t z)) (cocompact ℝ) := by
  let a := proj (self hw) z
  have ht := escape hw a (proj_ac (self hw) z) hR hr
  have hl := (((ht.add_const ‖z-a‖).pow 2).const_sub (‖z‖^2))
  have he : ‖z‖^2 - (0 + ‖z-a‖)^2 = ‖a‖^2 := by
    rw [zero_add, proj_split (self hw) z]
    exact add_sub_cancel_left _ _
  rw [he] at hl
  change ‖a‖^2 ≤ _
  rw [← hl.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall (fun t => exterior_lower hw z a t (R t)))
    hl.isBoundedUnder_ge ?_
  apply isCoboundedUnder_ge_of_le _ (x := ‖z‖^2)
  intro t
  rw [exterior_eq, U_norm (self hw)]
  exact sub_le_self _ (sq_nonneg _)

theorem positive_speed (hw : ∀ j, |W j| ≤ K) (z : States) {b : ℝ}
    (hb : b < ‖proj (self hw) z‖^2) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ t in cocompact ℝ, b ≤ exterior (v * |t|) (U (H hw) t z) := by
  apply Lattice.speed_of_windows (F := fun t r => exterior r (U (H hw) t z))
  intro R hR hr
  have ht := mixed_escape hw z hR hr
  exact (eventually_lt_of_lt_liminf (hb.trans_le ht)
    ⟨0, eventually_map.mpr (Eventually.of_forall (fun _ => sq_nonneg _))⟩).mono (fun _ h' => h'.le)

/-- The extended second moment permits infinite moments. -/
def secondMoment (z : States) : ℝ≥0∞ :=
  ∑' j : ℤ, ENNReal.ofReal ((j:ℝ)^2 * ‖z j‖^2)

theorem moment_tail {r : ℝ} (hr : 0 ≤ r) (z : States) :
    ENNReal.ofReal (r^2 * exterior r z) ≤ secondMoment z := by
  let u := z - crop r z
  have hs : Summable (fun j : ℤ => ‖u j‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp u).summable (by norm_num)
  have he : exterior r z = ∑' j, ‖u j‖^2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, exterior, u] using
      lp.norm_rpow_eq_tsum (by norm_num) u
  rw [he, ENNReal.ofReal_mul (sq_nonneg r), ENNReal.ofReal_tsum_of_nonneg
    (fun _ => sq_nonneg _) hs, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [← ENNReal.ofReal_mul (sq_nonneg r)]
  apply ENNReal.ofReal_le_ofReal
  change r^2 * ‖z j - crop r z j‖^2 ≤ _
  rw [crop_at]
  split
  · simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  · rename_i hj
    rw [sub_zero]
    have he : r < |(j:ℝ)| := lt_of_not_ge hj
    have he' := pow_le_pow_left₀ hr he.le 2
    rw [sq_abs] at he'
    exact mul_le_mul_of_nonneg_right he' (sq_nonneg _)

theorem ballistic_lower (hw : ∀ j, |W j| ≤ K) (z : States) (ha : 0 < ‖proj (self hw) z‖^2) :
    ∃ v c : ℝ, 0 < v ∧ 0 < c ∧ ∀ᶠ t in cocompact ℝ,
      ‖proj (self hw) z‖^2 / 2 ≤ exterior (v * |t|) (U (H hw) t z) ∧
      ENNReal.ofReal (c * t^2) ≤ secondMoment (U (H hw) t z) := by
  obtain ⟨v, hv, he⟩ := positive_speed hw z (half_lt_self ha)
  refine ⟨v, v^2 * (‖proj (self hw) z‖^2 / 2), hv, mul_pos (sq_pos_of_pos hv) (half_pos ha), ?_⟩
  filter_upwards [he] with t ht
  refine ⟨ht, le_trans ?_ (moment_tail (mul_nonneg hv.le (abs_nonneg t)) (U (H hw) t z))⟩
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow, sq_abs, mul_right_comm (v^2)]
  exact mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end LocalisationII.Scatter.Line
