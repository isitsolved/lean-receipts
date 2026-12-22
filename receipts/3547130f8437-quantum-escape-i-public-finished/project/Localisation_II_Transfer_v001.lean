import Localisation_II_Polynomial_v001
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# Uniform transfer of the polynomial estimate

A variable family of tests can be approximated almost everywhere in the
spectral measure. The error allowance at a given time is common to all
tests, while the exceptional null set and the polynomial can depend on
the test. All suprema below are bounded real suprema.
-/

namespace LocalisationII

variable {ν : Measure ℝ} {h b : ℝ → ℂ}

/-- Magnitude of the oscillatory spectral pairing. -/
def response (ν : Measure ℝ) (h : ℝ → ℂ) (t : ℝ) (b : ℝ → ℂ) : ℝ :=
  ‖∫ x, wave t h b x ∂ν‖

theorem mem_unit (hb : eLpNorm b 2 ν ≤ 1) : MemLp b 2 ν :=
  (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (hb.trans_lt (by norm_num))

theorem wave_integrable (hh : MemLp h 2 ν) (hb : MemLp b 2 ν) (t : ℝ) :
    Integrable (wave t h b) ν := by
  have hi : Integrable (fun x => ‖h x‖ * ‖b x‖) ν := hh.norm.integrable_mul hb.norm
  exact hi.mono' (((phase_cont t).aestronglyMeasurable.mul hh.aestronglyMeasurable).mul
    (Complex.continuous_conj.comp_aestronglyMeasurable hb.aestronglyMeasurable))
    (Eventually.of_forall fun x => (wave_norm t h b x).le)

theorem unit_radius (hb : eLpNorm b 2 ν ≤ 1) :
    Real.sqrt (∫ x, ‖b x‖ ^ 2 ∂ν) ≤ 1 := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (mem_unit hb),
    ENNReal.ofReal_le_iff_le_toReal (by norm_num)] at hb
  simpa only [ENNReal.toReal_ofNat, ENNReal.toReal_one, Real.rpow_two,
    Real.sqrt_eq_rpow, one_div] using hb

theorem unit_of_square (hb : MemLp b 2 ν) (hu : (∫ x, ‖b x‖^2 ∂ν) ≤ 1) :
    eLpNorm b 2 ν ≤ 1 := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hb,
    ENNReal.ofReal_le_iff_le_toReal (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_one, Real.rpow_two, ← one_div,
    ← Real.sqrt_eq_rpow, Real.sqrt_le_iff, one_pow]
  exact ⟨zero_le_one, hu⟩

theorem response_bound (hh : MemLp h 2 ν) (hb : eLpNorm b 2 ν ≤ 1) (t : ℝ) :
    response ν h t b ≤ Real.sqrt (∫ x, ‖h x‖^2 ∂ν) := by
  have hc := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp h (ENNReal.ofReal 2) ν by simpa using hh)
    (show MemLp b (ENNReal.ofReal 2) ν by simpa using mem_unit hb)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hc
  apply (norm_integral_le_integral_norm _).trans
  simp only [wave_norm]
  exact hc.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (unit_radius hb))

variable [IsFiniteMeasure ν]

theorem perturbation (hh : MemLp h 2 ν) (hb : MemLp b 2 ν)
    {p : ℂ[X]} (hp : eLpNorm (val p) 2 ν ≤ 2) {δ : ℝ}
    (he : ∀ᵐ x ∂ν, ‖b x - val p x‖ ≤ δ) (t : ℝ) :
    response ν h t b ≤ (∫ x, ‖h x‖ ∂ν) * δ + response ν h t (val p) := by
  unfold response
  apply (norm_le_norm_sub_add _ _).trans
  apply add_le_add_left
  rw [← integral_sub (wave_integrable hh hb t) (wave_int hh hp t), ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hh.integrable (by norm_num)).norm.mul_const δ)
  filter_upwards [he] with x hx
  rw [wave, wave, ← mul_sub, ← map_sub, norm_mul, norm_mul, phase_norm, one_mul,
    Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

omit [IsFiniteMeasure ν] in
theorem radius_transfer {p : ℂ[X]} (hb : eLpNorm b 2 ν ≤ 1) {δ : ℝ}
    (hd : ν univ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal δ ≤ 1)
    (he : ∀ᵐ x ∂ν, ‖b x - val p x‖ ≤ δ) :
    eLpNorm (val p) 2 ν ≤ 2 := by
  have hm : AEStronglyMeasurable (val p - b) ν :=
    (val_cont p).aestronglyMeasurable.sub (mem_unit hb).aestronglyMeasurable
  have hdiff : eLpNorm (val p - b) 2 ν ≤ 1 := by
    apply (eLpNorm_le_of_ae_bound (p := 2) (C := δ) hm ?_).trans
    · simpa only [ENNReal.toReal_ofNat] using hd
    filter_upwards [he] with x hx
    rw [Pi.sub_apply, norm_sub_rev]
    exact hx
  calc
    _ = eLpNorm (val p - b + b) 2 ν := by rw [sub_add_cancel]
    _ ≤ _ := (eLpNorm_add_le (by norm_num)).trans
      ((add_le_add hdiff hb).trans (by norm_num))

/-- Uniform approximation hypotheses. The witness may be selected after t and b. -/
def NearTests (ν : Measure ℝ) (n : ℕ) (δ : ℝ) (b : ℝ → ℂ) : Prop :=
  eLpNorm b 2 ν ≤ 1 ∧ ∃ p : ℂ[X], p.natDegree ≤ n ∧
    ∀ᵐ x ∂ν, ‖b x - val p x‖ ≤ δ

theorem transfer_uniform (hac : ν ≪ volume) (hh : MemLp h 2 ν) {n : ℝ → ℕ}
    (hn : Tendsto (fun t => (n t : ℝ)/|t|) (cocompact ℝ) (𝓝 0))
    {δ : ℝ → ℝ} (hδ : Tendsto δ (cocompact ℝ) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in cocompact ℝ, ∀ b, NearTests ν (n t) (δ t) b → response ν h t b < ε := by
  have ht : Tendsto (fun t => ν univ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (δ t))
      (cocompact ℝ) (𝓝 0) := by
    have hf : ν univ ^ (2 : ℝ)⁻¹ ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)).ne
    simpa only [ENNReal.ofReal_zero, mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hδ) (Or.inr hf)
  have he := hδ.const_mul (∫ x, ‖h x‖ ∂ν)
  rw [mul_zero] at he
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    he.eventually (gt_mem_nhds (half_pos hε)),
    polynomial_tests_uniform hac hh hn (half_pos hε)] with t ht' he' htst
  rintro b ⟨hb, p, hp, hbp⟩
  have hr := radius_transfer hb (le_of_lt ht') hbp
  exact (perturbation hh (mem_unit hb) hr hbp t).trans_lt
    ((add_lt_add he' (htst p hp hr)).trans_eq (add_halves ε))

/-- Adjoin zero so the supremum is nonempty even for an empty class of unit tests. -/
def envelope (ν : Measure ℝ) (h : ℝ → ℂ) (t : ℝ) (B : Set (ℝ → ℂ)) : ℝ :=
  sSup (insert 0 (response ν h t '' B))

omit [IsFiniteMeasure ν] in
theorem envelope_bounded (hh : MemLp h 2 ν) (t : ℝ) {B : Set (ℝ → ℂ)}
    (hB : ∀ b ∈ B, eLpNorm b 2 ν ≤ 1) : BddAbove (insert 0 (response ν h t '' B)) := by
  refine ⟨Real.sqrt (∫ x, ‖h x‖^2 ∂ν), ?_⟩
  rintro a (rfl | ⟨b, hb, rfl⟩)
  · exact Real.sqrt_nonneg _
  · exact response_bound hh (hB b hb) t

theorem transfer_limit (hac : ν ≪ volume) (hh : MemLp h 2 ν) {n : ℝ → ℕ}
    (hn : Tendsto (fun t => (n t : ℝ)/|t|) (cocompact ℝ) (𝓝 0))
    {δ : ℝ → ℝ} (hδ : Tendsto δ (cocompact ℝ) (𝓝 0))
    (B : ℝ → Set (ℝ → ℂ)) (hB : ∀ t, ∀ b ∈ B t, NearTests ν (n t) (δ t) b) :
    Tendsto (fun t => envelope ν h t (B t)) (cocompact ℝ) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun t => ha.trans_le
    (le_csSup (envelope_bounded hh t (fun b hb => (hB t b hb).1)) (mem_insert _ _)), ?_⟩
  intro ε hε
  filter_upwards [transfer_uniform hac hh hn hδ (half_pos hε)] with t ht
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply csSup_le ⟨0, mem_insert _ _⟩
  rintro a (rfl | ⟨b, hb, rfl⟩)
  · exact (half_pos hε).le
  · exact (ht b (hB t b hb)).le

end LocalisationII
