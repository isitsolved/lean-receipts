import Localisation_II_Match_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

open Scatter
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {L : ℝ}

/-! The source operator for an individual energy band. -/

omit [IsFiniteMeasure μ] in
theorem energy_self (hi : ∀ᵐ E ∂μ, |E| ≤ L) : IsSelfAdjoint (energy hi) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪energy hi f,g⟫_ℂ = ⟪f,energy hi g⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [energy_ae hi f,energy_ae hi g] with E h1 h2
  rw [RCLike.inner_apply,RCLike.inner_apply,h1,h2,map_mul,Complex.conj_ofReal]
  ring

omit [IsFiniteMeasure μ] in
theorem char_law (hi : ∀ᵐ E ∂μ, |E| ≤ L) (f : Lp ℂ 2 μ) :
    endpointMeasure (energy_self hi) f = weighted f := by
  apply Measure.ext_of_charFun
  funext t
  rw [characteristic,← rotate_eq hi,L2.inner_def,charFun_apply_real,weighted,
    integral_withDensity_eq_integral_toReal_smul (weight_meas f)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [rotate_ae (-t) f] with E he
  rw [he,RCLike.inner_apply,weight,ENNReal.toReal_ofReal (sq_nonneg _),
    Complex.real_smul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,phase]
  simp only [neg_neg,Complex.ofReal_mul]
  ring

omit [IsFiniteMeasure μ] in
theorem energy_ac (hi : ∀ᵐ E ∂μ, |E| ≤ L) (hac : μ ≪ volume) (f : Lp ℂ 2 μ) :
    endpointMeasure (energy_self hi) f ≪ volume := by
  rw [char_law]
  exact (weighted_ac f).trans hac

theorem weak_char (hac : μ ≪ volume) (f : Lp ℂ 2 μ) :
    Tendsto (fun t => ‖⟪f,char μ t⟫_ℂ‖) (cocompact ℝ) (𝓝 0) := by
  have hm : MemLp (fun E => conj (f E)) 2 μ :=
    Complex.conjCLE.toContinuousLinearMap.lipschitzWith.comp_memLp (map_zero _) (Lp.memLp f)
  have hc := clipped_ac hac hm (L := 1) zero_le_one (n := fun _ => 0)
    (by simp) (fun _ => 1) (by simp)
  refine hc.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [L2.inner_def]
  apply congrArg norm
  apply integral_congr_ae
  filter_upwards [char_ae μ t] with E he
  rw [wave,clipped,val,eval_one,cap_eq (by simp : ‖(1:ℂ)‖ ≤ 1),
    map_one,mul_one,RCLike.inner_apply,he]

end LocalisationII.Separation
