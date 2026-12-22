import Mathlib.Analysis.SpecialFunctions.Exponential
import Localisation_II_Transform_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Lattice
variable {W : ℕ → ℝ} {K : ℝ}

/-!
# Time evolution

The exponential below is the normed algebra exponential of the bounded
operator on the physical Hilbert space. Its spectral form will follow from
the power series for that very exponential.
-/

def evolution (hw : ∀ j, |W j| ≤ K) (t : ℝ) : Space →L[ℂ] Space :=
  NormedSpace.exp ((-Complex.I * (t:ℂ)) • operator hw)

theorem evolution_unitary (hw : ∀ j, |W j| ≤ K) (t : ℝ) :
    evolution hw t ∈ unitary (Space →L[ℂ] Space) := by
  let +nondep : NormedAlgebra ℚ (Space →L[ℂ] Space) := .restrictScalars ℚ ℂ _
  have hc : -Complex.I * (t:ℂ) ∈ skewAdjoint ℂ := by
    change conj (-Complex.I * (t:ℂ)) = -(-Complex.I * (t:ℂ))
    simp
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    ((chain hw).selfadj.smul_mem_skewAdjoint hc)

theorem transform_power (hw : ∀ j, |W j| ≤ K) (c : ℂ) (z : Space) (n : ℕ) :
    ∀ᵐ E ∂spectral hw, transform hw (((c • operator hw)^n) z) E =
      (c * (E:ℂ))^n * transform hw z E := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Eventually.of_forall fun E => by rw [pow_zero, one_mul]; rfl
  | succ n ih =>
    let w := ((c • operator hw)^n) z
    rw [pow_succ']
    change ∀ᵐ E ∂spectral hw, transform hw (c • operator hw w) E = _
    filter_upwards [transform_scale hw c (operator hw w),
      transform_operator hw w, ih] with E ha hb hc
    change transform hw w E = _ at hc
    rw [ha, hb, hc, pow_succ']
    ring

theorem transform_exponential (hw : ∀ j, |W j| ≤ K) (c : ℂ) (z : Space) :
    ∀ᵐ E ∂spectral hw, transform hw (NormedSpace.exp (c • operator hw) z) E =
      Complex.exp (c * (E:ℂ)) * transform hw z E := by
  let A := c • operator hw
  let d := fun n : ℕ => (n.factorial : ℂ)⁻¹
  let F := fun n : ℕ => ∑ k ∈ Finset.range n, d k • ((A^k) z)
  let u := fun (n : ℕ) (E : ℝ) =>
    (∑ k ∈ Finset.range n, d k * (c * (E:ℂ))^k) * transform hw z E
  have ha := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).tendsto_sum_nat
  have ht : Tendsto F atTop (𝓝 (NormedSpace.exp A z)) := by
    have happ : Continuous (fun T : Space →L[ℂ] Space => T z) := continuous_id.clm_apply continuous_const
    have hc := (happ.tendsto _).comp ha
    apply hc.congr'
    apply Eventually.of_forall
    intro n
    change (∑ k ∈ Finset.range n, d k • A^k) z = ∑ k ∈ Finset.range n, d k • ((A^k) z)
    generalize Finset.range n = S
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
    | @insert a S h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]; rfl
  apply ae_limit (u := u) (((transform hw).continuous.tendsto _).comp ht)
  · intro n
    filter_upwards [transform_sum hw (Finset.range n) (fun k => d k • ((A^k) z)),
      ae_all_iff.mpr (fun k => transform_scale hw (d k) ((A^k) z)),
      ae_all_iff.mpr (fun k => transform_power hw c z k)] with E h1 h2 h3
    change transform hw (F n) E = u n E
    unfold F u
    rw [h1, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [h2 k, mul_assoc]
    exact congrArg (fun w => d k * w) (h3 k)
  · apply Eventually.of_forall
    intro E
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c * (E:ℂ))).tendsto_sum_nat.mul_const _

theorem transform_evolution (hw : ∀ j, |W j| ≤ K) (z : Space) (t : ℝ) :
    ∀ᵐ E ∂spectral hw, transform hw (evolution hw t z) E =
      phase t E * transform hw z E := by
  filter_upwards [transform_exponential hw (-Complex.I * (t:ℂ)) z] with E he
  unfold evolution
  rw [he, phase, show -Complex.I * (t:ℂ) * (E:ℂ) = ↑(-t*E) * Complex.I by push_cast; ring]

end LocalisationII.Lattice
