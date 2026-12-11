import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Continuous-time Cesàro convergence and its application to attracting points. -/

open Filter Set MeasureTheory
open scoped Topology

namespace PalisBasin

/-- A continuous Banach-valued path converging to zero has Cesàro mean converging to zero. -/
theorem continuous_cesaro_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : ℝ → E} (hu : Continuous u) (h : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => T⁻¹ • (∫ t in (0 : ℝ)..T, u t)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  obtain ⟨s, hs⟩ := eventually_atTop.1 (h (ε / 2) (by linarith))
  let a := max 0 s
  let C := ‖∫ t in (0 : ℝ)..a, u t‖
  have ha : 0 ≤ a := le_max_left _ _
  have hsa : s ≤ a := le_max_right _ _
  have he : 0 < ε / 2 := by linarith
  filter_upwards [eventually_ge_atTop a, eventually_gt_atTop (max 0 (C / (ε / 2)))]
    with T haT hT
  have hTpos : 0 < T := lt_of_le_of_lt (le_max_left _ _) hT
  have hCT : C < (ε / 2) * T := by
    have hquota : C / (ε / 2) < T := lt_of_le_of_lt (le_max_right _ _) hT
    simpa [mul_comm] using (div_lt_iff₀ he).1 hquota
  have htail : ‖∫ t in a..T, u t‖ ≤ (ε / 2) * (T - a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr haT)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le haT] at ht
    simpa only [dist_zero_right] using (hs t (hsa.trans ht.1.le)).le
  have hsum : (∫ t in (0 : ℝ)..a, u t) + (∫ t in a..T, u t) =
      ∫ t in (0 : ℝ)..T, u t :=
    intervalIntegral.integral_add_adjacent_intervals (hu.intervalIntegrable 0 a)
      (hu.intervalIntegrable a T)
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hTpos),
    inv_mul_eq_div]
  apply (div_lt_iff₀ hTpos).2
  rw [← hsum]
  refine (norm_add_le _ _).trans_lt ?_
  change C + ‖∫ t in a..T, u t‖ < ε * T
  have htail' : ‖∫ t in a..T, u t‖ ≤ (ε / 2) * T :=
    htail.trans (mul_le_mul_of_nonneg_left (sub_le_self T ha) he.le)
  linarith

/-- Pointwise convergence of a continuous path implies convergence of its Cesàro mean. -/
theorem continuous_cesaro {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : ℝ → E} {p : E} (hu : Continuous u) (h : Tendsto u atTop (𝓝 p)) :
    Tendsto (fun T : ℝ => T⁻¹ • (∫ t in (0 : ℝ)..T, u t)) atTop (𝓝 p) := by
  have hzero : Tendsto (fun t => u t - p) atTop (𝓝 (0 : E)) := by
    simpa only [sub_self] using h.sub (tendsto_const_nhds (x := p))
  have havg := (continuous_cesaro_zero (hu.sub continuous_const) hzero).add
    (tendsto_const_nhds (x := p) (f := (atTop : Filter ℝ)))
  rw [zero_add] at havg
  apply havg.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral.integral_sub (hu.intervalIntegrable 0 T)
    (continuous_const.intervalIntegrable 0 T),
    intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
    inv_mul_cancel₀ hT.ne', one_smul, sub_add_cancel]

/-- For a continuous periodic observable, the long-run average is the one-period average. -/
theorem periodic_cesaro {f : ℝ → ℝ} {P : ℝ} (hf : Continuous f)
    (hp : Function.Periodic f P) (hP : 0 < P) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, f t) / T) atTop
      (𝓝 ((∫ t in (0 : ℝ)..P, f t) / P)) := by
  let m := (∫ t in (0 : ℝ)..P, f t) / P
  let g := fun t => f t - m
  have hg : Continuous g := hf.sub continuous_const
  have hgper : Function.Periodic g P := fun t => by simp only [g, hp t]
  have hsplit (T : ℝ) : (∫ t in (0 : ℝ)..T, g t) = (∫ t in (0 : ℝ)..T, f t) - T * m := by
    simp only [g, intervalIntegral.integral_sub (hf.intervalIntegrable 0 T)
      (continuous_const.intervalIntegrable 0 T), intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  have hz : (∫ t in (0 : ℝ)..P, g t) = 0 := by
    rw [hsplit, show m = (∫ t in (0 : ℝ)..P, f t) / P from rfl, mul_div_cancel₀ _ hP.ne', sub_self]
  have hLo (T : ℝ) := hgper.sInf_add_zsmul_le_integral_of_pos (hg.intervalIntegrable 0 P) hP T
  have hHi (T : ℝ) := hgper.integral_le_sSup_add_zsmul_of_pos (hg.intervalIntegrable 0 P) hP T
  simp only [hz, zsmul_zero, add_zero] at hLo hHi
  have hcentered := tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall hLo) (Eventually.of_forall hHi) (tendsto_id (x := atTop))
  have havg := hcentered.add (tendsto_const_nhds (x := m))
  rw [zero_add] at havg
  apply havg.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  change (∫ t in (0 : ℝ)..T, g t) / T + m = (∫ t in (0 : ℝ)..T, f t) / T
  rw [hsplit, sub_div, mul_comm T m, mul_div_cancel_right₀ _ hT.ne', sub_add_cancel]

variable {X : Type*} [TopologicalSpace X]

/-- Initial conditions whose scalar time averages equal integration against `δ_p`. -/
def diracBasin (flow : ℝ → X → X) (p : X) : Set X :=
  {x | ∀ g : X → ℝ, Continuous g →
    Tendsto (fun T : ℝ => T⁻¹ • (∫ t in (0 : ℝ)..T, g (flow t x))) atTop (𝓝 (g p))}

/-- Every orbit converging to a point has that point's Dirac occupation limit. -/
theorem mem_diracBasin_of_tendsto {flow : ℝ → X → X} {x p : X}
    (hcont : Continuous (fun t => flow t x)) (hpoint : Tendsto (fun t => flow t x) atTop (𝓝 p)) :
    x ∈ diracBasin flow p := by
  intro g hg
  exact continuous_cesaro (hg.comp hcont) (hg.continuousAt.tendsto.comp hpoint)

/-- A finite range of orbit limits on a full-measure set gives finite statistical-basin coverage. -/
theorem ae_finite_diracBasin_cover [MeasurableSpace X] {m : Measure X} {flow : ℝ → X → X}
    (hcont : ∀ x, Continuous (fun t => flow t x)) (sinks : Finset X)
    (hpoint : ∀ᵐ x ∂m, ∃ p ∈ sinks, Tendsto (fun t => flow t x) atTop (𝓝 p)) :
    ∀ᵐ x ∂m, ∃ p ∈ sinks, x ∈ diracBasin flow p := by
  filter_upwards [hpoint] with x hx
  obtain ⟨p, hp, hxp⟩ := hx
  exact ⟨p, hp, mem_diracBasin_of_tendsto (hcont x) hxp⟩

/-- For `x' = -x` in the real stereographic coordinate, all finite coordinates give
Dirac time averages for every continuous observable in the chart. -/
theorem exponential_sink_diracBasin (x : ℝ) :
    x ∈ diracBasin (fun t z : ℝ => Real.exp (-t) * z) 0 := by
  apply mem_diracBasin_of_tendsto
  · exact (Real.continuous_exp.comp continuous_neg).mul continuous_const
  · simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul tendsto_const_nhds

#print axioms continuous_cesaro
#print axioms periodic_cesaro
#print axioms ae_finite_diracBasin_cover
#print axioms exponential_sink_diracBasin

end PalisBasin
