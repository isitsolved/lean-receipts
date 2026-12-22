import Localisation_II_Smooth_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

/-! A tail estimate uniform in the second factor. -/
def amplitude (A : H →L[ℂ] H) (z a : H) (s : ℝ) := ‖⟪a,U A s z⟫_ℂ‖

@[fun_prop] theorem amp_cont (A : H →L[ℂ] H) (z a : H) : Continuous (amplitude A z a) := by
  unfold amplitude
  fun_prop

theorem small_product {z : H} {C : ℝ} (hs : Smooth A z C) (a : H) {D ε : ℝ}
    (hD : 0 ≤ D) (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ L : ℝ, 0 ≤ L → ∀ g : ℝ → ℝ, Continuous g →
      (∫ x in (0:ℝ)..L, (g x)^2) ≤ D →
      (∫ x in (0:ℝ)..L, amplitude A z a (t+x) * g x) < ε := by
  let δ := ε / (D+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ * D < ε := by
    have heq : δ * (D+1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  filter_upwards [hs.tail a (mul_pos hd he)] with t ht
  intro L hL g hg hg'
  let f := fun x => amplitude A z a (t+x)
  have hf : Continuous f := (amp_cont A z a).comp (continuous_const.add continuous_id)
  have h1 : (∫ x in (0:ℝ)..L, (f x)^2) < δ * ε := by
    change (∫ x in (0:ℝ)..L, powerAt A z a (t+x)) < _
    rw [intervalIntegral.integral_comp_add_left, add_zero]
    exact ht _ (le_add_of_nonneg_right hL)
  have h2 := intervalIntegral.integral_mono_on (μ := volume) (f := fun x => 2*δ*(f x*g x))
    (g := fun x => (f x)^2 + δ^2*(g x)^2) hL
    ((continuous_const.mul (hf.mul hg) : Continuous (fun x => 2*δ*(f x*g x))).intervalIntegrable _ _)
    (((hf.pow 2).add (continuous_const.mul (hg.pow 2)) :
      Continuous (fun x => f x ^ 2 + δ^2 * g x ^ 2)).intervalIntegrable _ _)
    (fun x _ => by nlinarith [sq_nonneg (f x - δ*g x)])
  rw [intervalIntegral.integral_add (f := fun x => (f x)^2)
      (g := fun x => δ^2*(g x)^2) ((hf.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul (hg.pow 2)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h2
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*δ by positivity)
  apply h2.trans_lt
  nlinarith [mul_le_mul_of_nonneg_left hg' (sq_nonneg δ), mul_lt_mul_of_pos_left hd' hd]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {B : G →L[ℂ] G}

def waveMap (A : H →L[ℂ] H) (B : G →L[ℂ] G) (J : H →L[ℂ] G) (z : H) (t : ℝ) :=
  U B (-t) (J (U A t z))

def edge (A : H →L[ℂ] H) (B : G →L[ℂ] G) (a : H) (b : G) (z : H) (t : ℝ) :=
  (-Complex.I * ⟪a,U A t z⟫_ℂ) • U B (-t) b

@[fun_prop] theorem wave_cont (A : H →L[ℂ] H) (B : G →L[ℂ] G)
    (J : H →L[ℂ] G) (z : H) : Continuous (waveMap A B J z) := by
  unfold waveMap
  fun_prop

@[fun_prop] theorem edge_cont (A : H →L[ℂ] H) (B : G →L[ℂ] G)
    (a : H) (b : G) (z : H) : Continuous (edge A B a b z) := by
  unfold edge
  fun_prop

theorem wave_deriv {J : H →L[ℂ] G} {a : H} {b : G}
    (hj : ∀ x, J (A x) = B (J x) + ⟪a,x⟫_ℂ • b) (z : H) (t : ℝ) :
    HasDerivAt (waveMap A B J z) (edge A B a b z t) t := by
  have d : HasDerivAt (fun s => J (U A s z)) (J ((-Complex.I) • A (U A t z))) t :=
    (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (U_vec A z t)
  have w := apply_deriv (U_back B t) d
  change HasDerivAt (waveMap A B J z) (U B (-t) (Complex.I • B (J (U A t z))) +
      U B (-t) (J ((-Complex.I) • A (U A t z)))) t at w
  rw [map_smul J, hj, smul_add, map_add, map_smul, map_smul, neg_smul, ← add_assoc,
    add_neg_cancel, zero_add, smul_smul, map_smul] at w
  exact w

theorem edge_norm (hb : IsSelfAdjoint B) (a : H) (b : G) (z : H) (t : ℝ) :
    ‖edge A B a b z t‖ = amplitude A z a t * ‖b‖ := by
  rw [edge, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, U_norm hb]
  rfl

theorem edge_pair (hb : IsSelfAdjoint B) (J : H →L[ℂ] G)
    (a : H) (b : G) (z : H) (s t x : ℝ) :
    ‖⟪edge A B a b z (s+x), waveMap A B J z (t+x)⟫_ℂ‖ =
      amplitude A z a (s+x) *
      amplitude A z ((ContinuousLinearMap.adjoint J) (U B (t + -s) b)) (t+x) := by
  rw [edge, waveMap, inner_smul_left, norm_mul, RCLike.norm_conj, norm_mul, norm_neg,
    Complex.norm_I, one_mul, ← U_inner hb (t+x), ← U_add, ← U_add, add_neg_cancel,
    U_zero, show t + x + -(s+x) = t + -s by ring]
  unfold amplitude
  rw [ContinuousLinearMap.adjoint_inner_left]
end LocalisationII.Scatter
