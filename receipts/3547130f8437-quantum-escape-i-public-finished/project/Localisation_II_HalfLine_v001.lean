import Localisation_II_Spectral_v001
import Localisation_II_Packets_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# Moving-window mass for half-line spectral packets

For each time separately, the local packet, divided by its norm when
nonzero, is an admissible spatial test. The result controls the actual
sum or integral of squared amplitudes, including the case of zero mass.
-/
namespace LocalisationII

variable {ν μ : Measure ℝ} {h : ℝ → ℂ} {W : ℕ → ℝ} {U : ℝ → ℝ}
  {M B K : ℝ}

private theorem normalize {a : ℝ} (ha : 0 ≤ a) :
    ‖((Real.sqrt a : ℂ)⁻¹)‖^2 * a ≤ 1 ∧
    ‖((Real.sqrt a : ℂ)⁻¹) * (a : ℂ)‖ = Real.sqrt a := by
  rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg (Real.sqrt_nonneg _)]
  generalize hr : Real.sqrt a = r
  have he : r^2 = a := hr ▸ Real.sq_sqrt ha
  rw [← he]
  by_cases hz : r = 0
  · simp [hz]
  · constructor
    · exact le_of_eq (by field_simp)
    · field_simp

def sitePacket (W : ℕ → ℝ) (ν : Measure ℝ) (h : ℝ → ℂ) (t : ℝ) (j : ℕ) : ℂ :=
  ∫ E, wave t h (fun y => Complex.ofReal ((jac W j).eval y)) E ∂ν

theorem site_pairing (hm : JacobiMeasure W μ) (hν : ν ≤ μ)
    (hh : MemLp h 2 ν) (t : ℝ) (m : ℕ) (v : ℕ → ℂ) :
    response ν h t (latticeTest W m v) =
      ‖∑ j ∈ Finset.range (m+1), conj (v j) * sitePacket W ν h t j‖ := by
  let F := fun j => wave t h (fun y => Complex.ofReal ((jac W j).eval y))
  have hi (j : ℕ) : Integrable (fun E => conj (v j) * F j E) ν :=
    (wave_integrable hh ((hm.mem j).mono_measure hν) t).const_mul _
  have he (E : ℝ) : wave t h (latticeTest W m v) E =
      ∑ j ∈ Finset.range (m+1), conj (v j) * F j E := by
    rw [wave, latticeTest, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    unfold F wave
    ring
  unfold response
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp only [integral_const_mul, F, sitePacket]

theorem site_test (z : ℕ → ℂ) (m : ℕ) :
    ∃ v : ℕ → ℂ, (∑ j ∈ Finset.range (m+1), ‖v j‖^2) ≤ 1 ∧
      ‖∑ j ∈ Finset.range (m+1), conj (v j) * z j‖ =
        Real.sqrt (∑ j ∈ Finset.range (m+1), ‖z j‖^2) := by
  let a := ∑ j ∈ Finset.range (m+1), ‖z j‖^2
  let c := ((Real.sqrt a : ℂ)⁻¹)
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨fun j => c * z j, ?_, ?_⟩
  · simp only [norm_mul, mul_pow, ← Finset.mul_sum]
    exact (normalize ha).1
  · have he (j : ℕ) : conj (c * z j) * z j = c * (↑(‖z j‖^2) : ℂ) := by
      rw [map_mul, mul_assoc, mul_comm (conj (z j)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [c, map_inv₀, Complex.conj_ofReal]
    simp_rw [he]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum]
    exact (normalize ha).2

theorem lattice_mass (hw : ∀ j, |W j| ≤ K) (hν : ν ≤ Lattice.spectral hw)
    (hac : ν ≪ volume) (hh : MemLp h 2 ν) {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => ∑ j ∈ Finset.range (⌊R t⌋₊+1), ‖sitePacket W ν h t j‖^2)
      (cocompact ℝ) (𝓝 0) := by
  let m := fun t => ⌊R t⌋₊
  let a := fun t => ∑ j ∈ Finset.range (m t + 1), ‖sitePacket W ν h t j‖^2
  have hn (t : ℝ) : 0 ≤ a t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu : Tendsto (fun t => Real.sqrt (a t)) (cocompact ℝ) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Lattice.limit hw hν hac hh hR hr) (fun _ => Real.sqrt_nonneg _)
    intro t
    obtain ⟨v, hv, he⟩ := site_test (sitePacket W ν h t) (m t)
    have hm := Lattice.spectral_gram hw
    apply le_csSup (envelope_bounded hh t (fun b hb => (lattice_near hm hν _ b hb).1))
    exact mem_insert_of_mem _ ⟨latticeTest W (m t) v, ⟨v, hv, rfl⟩,
      (site_pairing hm hν hh t (m t) v).trans he⟩
  simpa only [Real.sq_sqrt (hn _), zero_pow (by decide : 2 ≠ 0)] using hu.pow 2

/-- No energy cutoff is required for the bounded lattice. -/
theorem lattice_ac_mass (hw : ∀ j, |W j| ≤ K)
    (hh : MemLp h 2 (volume.withDensity ((Lattice.spectral hw).rnDeriv volume)))
    {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => ∑ j ∈ Finset.range (⌊R t⌋₊+1), ‖sitePacket W
      (volume.withDensity ((Lattice.spectral hw).rnDeriv volume)) h t j‖^2)
      (cocompact ℝ) (𝓝 0) :=
  lattice_mass hw (Measure.withDensity_rnDeriv_le _ _) (withDensity_absolutelyContinuous _ _) hh hR hr
theorem segment_test {w : ℝ → ℂ} {r : ℝ}
    (hw : MemLp w 2 (volume.restrict (Icc 0 r))) :
    ∃ v : ℝ → ℂ, UnitSegment r v ∧
      ‖∫ x in Icc 0 r, w x * conj (v x)‖ =
        Real.sqrt (∫ x in Icc 0 r, ‖w x‖^2) := by
  let a := ∫ x in Icc 0 r, ‖w x‖^2
  let c := (Real.sqrt a : ℂ)⁻¹
  have ha : 0 ≤ a := integral_nonneg fun x => sq_nonneg _
  refine ⟨fun x => c * w x, ⟨hw.const_mul c, ?_⟩, ?_⟩
  · simp only [norm_mul, mul_pow, integral_const_mul]
    exact (normalize ha).1
  · have he (x : ℝ) : w x * conj (c * w x) = c * (↑(‖w x‖^2) : ℂ) := by
      rw [map_mul, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [c, map_inv₀, Complex.conj_ofReal]
    simp_rw [he]
    rw [integral_const_mul, integral_complex_ofReal]
    exact (normalize ha).2

theorem mass_from_pairings {w : ℝ → ℝ → ℂ} {R : ℝ → ℝ} {s : ℝ → ℝ → ℂ}
    (hh : MemLp h 2 ν) (hμ : Bessel s ν) (hR : ∀ t, 0 ≤ R t)
    (hw : ∀ t, MemLp (w t) 2 (volume.restrict (Icc 0 (R t))))
    (hp : ∀ t v, UnitSegment (R t) v →
      response ν h t (endpoint s (R t) v) = ‖∫ x in Icc 0 (R t), w t x * conj (v x)‖)
    (he : Tendsto (fun t => envelope ν h t (continuumBall s (R t))) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => ∫ x in Icc 0 (R t), ‖w t x‖^2) (cocompact ℝ) (𝓝 0) := by
  let a := fun t => ∫ x in Icc 0 (R t), ‖w t x‖^2
  have hn (t : ℝ) : 0 ≤ a t := integral_nonneg fun _ => sq_nonneg _
  have hu : Tendsto (fun t => Real.sqrt (a t)) (cocompact ℝ) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => Real.sqrt_nonneg _)
    intro t
    obtain ⟨v, hv, ht⟩ := segment_test (hw t)
    refine le_csSup (envelope_bounded hh t ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hμ (R t) (hR t) z hz
    · exact mem_insert_of_mem _ ⟨endpoint s (R t) v, ⟨v, hv, rfl⟩, (hp t v hv).trans ht⟩
  simpa only [Real.sq_sqrt (hn _), zero_pow (by decide : 2 ≠ 0)] using hu.pow 2

theorem continuum_mass [IsFiniteMeasure ν] (hU : Potential U M)
    (hb : Bessel (kernel U) ν) (hB : 0 < B) (hI : ∀ᵐ E ∂ν, |E| ≤ B)
    (hac : ν ≪ volume) (hh : MemLp h 2 ν) {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => ∫ x in Icc 0 (R t), ‖packet U ν h t x‖^2) (cocompact ℝ) (𝓝 0) :=
  mass_from_pairings hh hb hR (fun t => packet_local hU hB hI hh t (R t))
    (fun t _ => packet_pairing hU hB hI hh t)
    (continuum_limit hU (kernel_dirichlet hU) hb le_rfl hB hI hac hh hR hr)

theorem continuum_interval_mass [IsFiniteMeasure ν] (hU : Potential U M)
    (ha : IntervalApprox (kernel U) ν) (hB : 0 < B) (hI : ∀ᵐ E ∂ν, |E| ≤ B)
    (hac : ν ≪ volume) (hh : MemLp h 2 ν) {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => ∫ x in Icc 0 (R t), ‖packet U ν h t x‖^2) (cocompact ℝ) (𝓝 0) :=
  continuum_mass hU (interval_bessel hU (kernel_dirichlet hU) ha hI) hB hI hac hh hR hr

end LocalisationII
