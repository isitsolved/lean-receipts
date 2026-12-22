import Localisation_II_Line_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter.Line

variable {W : ℤ → ℝ} {K : ℝ}

def mask (r : ℝ) (j : ℤ) : ℝ := if |(j:ℝ)| ≤ r then 1 else 0

theorem mask_bound (r : ℝ) : ∀ j, |mask r j| ≤ 1 := by
  intro j
  unfold mask
  split <;> simp

def crop (r : ℝ) : States →L[ℂ] States := diagonal (mask_bound r)

theorem crop_at (r : ℝ) (z : States) (j : ℤ) :
    crop r z j = if |(j:ℝ)| ≤ r then z j else 0 := by
  change (mask r j : ℂ) * z j = _
  unfold mask
  split <;> simp

theorem sq_sum {ι : Type} (z : lp (fun _ : ι => ℂ) 2) :
    Summable (fun j => ‖z j‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp z).summable (by norm_num)

theorem sq_norm {ι : Type} (z : lp (fun _ : ι => ℂ) 2) : ‖z‖^2 = ∑' j, ‖z j‖^2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num) z

theorem crop_le (r : ℝ) (z : States) : ‖crop r z‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_norm, sq_norm]
  apply (sq_sum _).tsum_le_tsum _ (sq_sum _)
  intro j
  rw [crop_at]
  split
  · exact le_rfl
  · simp

theorem split_square (z : States) : ‖z‖^2 = ‖right z‖^2 + ‖left z‖^2 := by
  rw [sq_norm,sq_norm,sq_norm]
  exact split_sum (sq_sum (right z)) (sq_sum (left z))

theorem window_bound (z : States) (r : ℝ) :
    ‖crop r z‖^2 ≤ ‖Lattice.window r (right z)‖^2 + ‖Lattice.window r (left z)‖^2 := by
  rw [split_square]
  apply add_le_add
  · rw [sq_norm,sq_norm]
    apply (sq_sum _).tsum_le_tsum _ (sq_sum _)
    intro j
    rw [right_at, crop_at, Lattice.window_site, right_at, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg _)]
    split
    · rename_i hj
      rw [ite_eq_left (Nat.le_floor hj)]
    · simp
  · rw [sq_norm,sq_norm]
    apply (sq_sum _).tsum_le_tsum _ (sq_sum _)
    intro j
    rw [left_at, crop_at, Lattice.window_site, left_at, Int.cast_sub, Int.cast_neg,
      Int.cast_natCast, Int.cast_one, abs_of_nonpos (by linarith [(Nat.cast_nonneg (α := ℝ) j)])]
    split
    · rename_i hj
      rw [ite_eq_left (Nat.le_floor (show (j:ℝ) ≤ r by linarith))]
    · simp

theorem half_bound (x y : Lattice.Space) (r : ℝ) :
    ‖Lattice.window r x‖ ≤ ‖Lattice.window r y‖ + dist x y := by
  rw [dist_eq_norm]
  have he : x = y + (x-y) := (add_sub_cancel _ _).symm
  exact calc
    _ = ‖Lattice.window r y + Lattice.window r (x-y)‖ := by rw [← Lattice.window_add, ← he]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (Lattice.window_le _ _))

theorem half_transfer {l : Filter ℝ} (hl : l ≤ cocompact ℝ)
    {V : ℕ → ℝ} (hv : ∀ j, |V j| ≤ K) {p : Lattice.Space}
    (hp : Lattice.stateMeasure hv p ≪ volume) {x : ℝ → Lattice.Space}
    (hd : Tendsto (fun t => dist (x t) (U (Lattice.operator hv) t p)) l (𝓝 0))
    {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t) (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => ‖Lattice.window (R t) (x t)‖) l (𝓝 0) := by
  have he := (Lattice.escape_norm hv p hp hR hr).mono_left hl
  have hu (t : ℝ) : U (Lattice.operator hv) t = Lattice.evolution hv t := U_eq _ t
  simp_rw [hu] at hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto _ l (𝓝 (0:ℝ)) from (zero_add (0:ℝ) ▸ he.add hd))
  · exact fun _ => norm_nonneg _
  · exact fun _ => half_bound _ _ _

theorem one_side {l : Filter ℝ} (hl : l ≤ cocompact ℝ) (hw : ∀ j, |W j| ≤ K) (z : States)
    (hs : Scattered hw z l) {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => ‖crop (R t) (U (H hw) t z)‖^2) l (𝓝 0) := by
  obtain ⟨p,m,⟨h1,h2⟩,hp,hm,_⟩ := hs
  have hx := half_transfer hl (plusBound hw) hp (x := fun t => right (U (H hw) t z)) h1 hR hr
  have hy := half_transfer hl (minusBound hw) hm (x := fun t => left (U (H hw) t z)) h2 hR hr
  have hu := (hx.pow 2).add (hy.pow 2)
  norm_num at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => sq_nonneg _) (fun _ => window_bound _ _)

theorem escape (hw : ∀ j, |W j| ≤ K) (z : States)
    (hz : endpointMeasure (self hw) z ≪ volume) {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => ‖crop (R t) (U (H hw) t z)‖) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨hp,hm⟩ := scattering hw z hz
  have he : Tendsto (fun t => ‖crop (R t) (U (H hw) t z)‖^2) (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    exact ⟨one_side (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left) hw z hm hR hr,
      one_side (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right) hw z hp hR hr⟩
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using he.sqrt

end LocalisationII.Scatter.Line
