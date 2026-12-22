import Localisation_II_PacketData_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! A fixed launch with absolutely continuous time autocorrelation measure.
The spectral measure can have unbounded support. -/

def window (R : ℝ) (z : Space) : Lp ℂ 2 (volume.restrict (Icc 0 R)) :=
  (local_mem z R).toLp _

theorem window_sq (R : ℝ) (z : Space) :
    ‖window R z‖^2 = ∫ x in Icc 0 R, ‖z x‖^2 := by
  rw [norm_square]
  apply integral_congr_ae
  filter_upwards [(local_mem z R).coeFn_toLp] with x hx
  unfold window
  rw [hx]

theorem window_le (R : ℝ) (z : Space) : ‖window R z‖ ≤ ‖z‖ := by
  have h := local_sq z R
  rw [← window_sq] at h
  nlinarith [norm_nonneg z]

theorem window_compare (R : ℝ) (z u : Space) :
    ‖window R z‖ ≤ ‖window R u‖ + ‖z-u‖ := by
  have he : window R z - window R u = window R (z-u) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (window R z) (window R u), (local_mem z R).coeFn_toLp,
      (local_mem u R).coeFn_toLp,(local_mem (z-u) R).coeFn_toLp,
      ae_mono (local_le R) (Lp.coeFn_sub z u)] with x h1 h2 h3 h4 h5
    rw [h1,Pi.sub_apply]
    unfold window
    rw [h2,h3,h4,h5,Pi.sub_apply]
  rw [add_comm]
  exact (norm_le_norm_sub_add (window R z) (window R u)).trans
    (add_le_add ((congrArg norm he).le.trans (window_le R (z-u))) le_rfl)

variable {V : ℝ → Space →L[ℂ] Space} {z : Space}

theorem escape_norm (hW : Potential W M) (hv : Dynamics V) (hd : DirichletFlow hW V)
    (hz : Law V z μ) (hac : μ ≪ volume)
    {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => ‖window (r t) (V t z)‖) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨J,hJ⟩ := cyclic hv hz
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (norm_nonneg _),?_⟩
  intro ε hε
  have ht := tail_zero (memLp_const (μ := μ) (p := 2) (1:ℂ))
  obtain ⟨B,hB,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  let S := Icc (-B) B
  let ρ := μ.restrict S
  let L := J.comp (put μ (show MeasurableSet S from measurableSet_Icc))
  have hL (t f) : V t (L f) = L (rotate ρ t f) := by
    change V t (J (put μ measurableSet_Icc f)) = J (put μ measurableSet_Icc _)
    rw [transport hv hJ,put_rotate]
  have hI : ∀ᵐ E ∂ρ, |E| ≤ B := (ae_restrict_mem measurableSet_Icc).mono fun _ h => abs_le.mpr h
  have ha : ρ ≪ volume := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hac
  have he := band_escape hW hB hI L hd hL ha hr hl
  have hs : Tendsto (fun t => ‖window (r t) (L (char ρ t))‖) (cocompact ℝ) (𝓝 0) := by
    simpa only [← window_sq,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using he.sqrt
  filter_upwards [hs.eventually (gt_mem_nhds (half_pos hε))] with t ht'
  refine (window_compare _ _ (L (char ρ t))).trans_lt
    ((add_lt_add ht' ?_).trans_eq (add_halves ε))
  rw [← hJ]
  change ‖J (char μ t) - J (put μ measurableSet_Icc (char ρ t))‖ < _
  rw [← map_sub,J.norm_map,← Real.sqrt_sq (norm_nonneg _),tail]
  exact hb

theorem escape (hW : Potential W M) (hv : Dynamics V) (hd : DirichletFlow hW V)
    (hz : Law V z μ) (hac : μ ≪ volume)
    {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    Tendsto (fun t => ∫ x in Icc 0 (r t), ‖V t z x‖^2) (atBot ⊔ atTop) (𝓝 0) := by
  rw [← cocompact_eq_atBot_atTop] at hl ⊢
  simpa only [window_sq,zero_pow (by decide : 2 ≠ 0)] using (escape_norm hW hv hd hz hac hr hl).pow 2

end LocalisationII.Orbit
