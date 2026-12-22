import Localisation_II_Intervals_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# Continuum packets in the physical variable

Joint measurability and absolute integrability justify exchanging the two
integrals. This file uses no premise identifying the packet with a particular
operator's time evolution.
-/
namespace LocalisationII
variable {U : ℝ → ℝ} {M B R : ℝ} {ν : Measure ℝ} {h v : ℝ → ℂ}

theorem pic_measurable (hU : Potential U M) (n : ℕ) :
    Measurable (fun z : ℝ × ℝ => pic U n z.1 z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let S := {p : (ℝ × ℝ) × ℝ | p.2 ∈ Icc 0 p.1.2}
    have hS : MeasurableSet S :=
      (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd)
    let F := fun p : (ℝ × ℝ) × ℝ =>
      ((p.1.2 : ℂ) - p.2) * (((U p.2 : ℂ) - p.1.1) * pic U n p.1.1 p.2)
    have hF : Measurable F :=
      ((Complex.measurable_ofReal.comp measurable_fst.snd).sub
        (Complex.measurable_ofReal.comp measurable_snd)).mul
      (((Complex.measurable_ofReal.comp (hU.meas.comp measurable_snd)).sub
        (Complex.measurable_ofReal.comp measurable_fst.fst)).mul
          (ih.comp (measurable_fst.fst.prodMk measurable_snd)))
    have he (z : ℝ × ℝ) : pic U (n+1) z.1 z.2 =
        (z.2 : ℂ) + ∫ y, S.indicator F (z,y) := by
      rw [pic, vol, ← integral_indicator measurableSet_Icc]
      congr 1
    simp_rw [he]
    exact (Complex.measurable_ofReal.comp measurable_snd).add
      ((hF.indicator hS).stronglyMeasurable.integral_prod_right').measurable

theorem kernel_measurable (hU : Potential U M) :
    Measurable (fun z : ℝ × ℝ => kernel U z.1 z.2) :=
  Measurable.tsum fun n => (pic_measurable hU (n+1)).sub (pic_measurable hU n)

def density (U : ℝ → ℝ) (h : ℝ → ℂ) (t E x : ℝ) : ℂ :=
  phase t E * h E * conj (kernel U E x)

def packet (U : ℝ → ℝ) (ν : Measure ℝ) (h : ℝ → ℂ) (t x : ℝ) : ℂ :=
  ∫ E, density U h t E x ∂ν

private theorem majorant (hU : Potential U M) (hB : 0 < B)
    (t : ℝ) (h : ℝ → ℂ) {E x : ℝ} (hI : |E| ≤ B) (hx : x ∈ Icc 0 R) :
    ‖density U h t E x‖ ≤ ‖h E‖ * (2 * Real.exp (rate (M+B)*R)) := by
  have ha := add_pos_of_nonneg_of_pos hU.nonneg hB
  rw [density, norm_mul, norm_mul, phase_norm, one_mul, RCLike.norm_conj]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (sol_bound (kernel_dirichlet hU) ha hx.1 (fun y hy =>
    (abs_sub _ _).trans (add_le_add (hU.bounded y hy.1) hI))).trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hx.2 (by unfold rate; positivity))) (by norm_num)

variable [IsFiniteMeasure ν]

theorem packet_product (hU : Potential U M) (hB : 0 < B) (hI : ∀ᵐ E ∂ν, |E| ≤ B)
    (hh : MemLp h 2 ν) (t : ℝ) (hv : IntegrableOn v (Icc 0 R)) :
    Integrable (fun z : ℝ × ℝ => density U h t z.1 z.2 * conj (v z.2))
      (ν.prod (volume.restrict (Icc 0 R))) := by
  let C := 2 * Real.exp (rate (M+B)*R)
  have hg := (phase_cont t).aestronglyMeasurable (μ := ν) |>.mul hh.aestronglyMeasurable
  have hs := Complex.continuous_conj.comp_aestronglyMeasurable
    (kernel_measurable hU).aestronglyMeasurable (μ := ν.prod (volume.restrict (Icc 0 R)))
  have hv' := Complex.continuous_conj.comp_aestronglyMeasurable hv.aestronglyMeasurable
  apply ((hh.integrable (by norm_num)).norm.mul_prod (hv.norm.const_mul C)).mono'
    ((hg.comp_fst.mul hs).mul hv'.comp_snd)
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hI,
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (ae_restrict_mem (measurableSet_Icc (a := (0:ℝ)) (b := R)))] with z he hx
  change ‖density U h t z.1 z.2 * conj (v z.2)‖ ≤ _
  rw [norm_mul, RCLike.norm_conj, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (majorant hU hB t h he hx) (norm_nonneg _)

theorem packet_local (hU : Potential U M) (hB : 0 < B) (hI : ∀ᵐ E ∂ν, |E| ≤ B)
    (hh : MemLp h 2 ν) (t R : ℝ) :
    MemLp (packet U ν h t) 2 (volume.restrict (Icc 0 R)) := by
  have hi : IntegrableOn (fun _ => (1:ℂ)) (Icc 0 R) := integrable_const 1
  have ha := (packet_product hU hB hI hh t hi).integral_prod_right
  simp only [map_one, mul_one] at ha
  let C := 2 * Real.exp (rate (M+B)*R)
  apply MemLp.of_bound ha.aestronglyMeasurable (∫ E, ‖h E‖ * C ∂ν)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact norm_integral_le_of_norm_le ((hh.integrable (by norm_num)).norm.mul_const C)
    (hI.mono fun E he => majorant hU hB t h he hx)

theorem packet_pairing (hU : Potential U M) (hB : 0 < B) (hI : ∀ᵐ E ∂ν, |E| ≤ B)
    (hh : MemLp h 2 ν) (t : ℝ) (hv : UnitSegment R v) :
    response ν h t (endpoint (kernel U) R v) =
      ‖∫ x in Icc 0 R, packet U ν h t x * conj (v x)‖ := by
  let F := fun E x => density U h t E x * conj (v x)
  have hF : Integrable (Function.uncurry F) (ν.prod (volume.restrict (Icc 0 R))) :=
    packet_product hU hB hI hh t (hv.1.integrable (by norm_num))
  apply congrArg norm
  calc
    _ = ∫ E, (∫ x in Icc 0 R, F E x) ∂ν := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro E
      rw [wave, endpoint, ← integral_conj, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [F, density, map_mul, mul_assoc]
    _ = _ := by
      rw [integral_integral_swap hF]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => integral_mul_const _ _

end LocalisationII
