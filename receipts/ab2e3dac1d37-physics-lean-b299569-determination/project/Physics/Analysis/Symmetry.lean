import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Physics.Analysis.Polynomials

section
/-! ## Geometry behind signed Weyl evolution
The conformal factor is read off the hyperboloid pullback. The round-frame
square is computed before any spectral theorem is used. -/

namespace FieldTheory.Vacuum.Geometry

open scoped BigOperators

/-- The differentials of the two time-dependent chart factors. -/
theorem chart_derivatives (H η : ℝ) (H0 : H ≠ 0) (cos0 : Real.cos η ≠ 0) :
    HasDerivAt (fun a => Real.sin a / (H * Real.cos a))
      (1 / (H * (Real.cos η)^2)) η ∧
    HasDerivAt (fun a => 1 / (H * Real.cos a))
      (Real.sin η / (H * (Real.cos η)^2)) η := by
  have c := (Real.hasDerivAt_cos η).const_mul H
  have hc : H * Real.cos η ≠ 0 := mul_ne_zero H0 cos0
  constructor
  · convert (Real.hasDerivAt_sin η).div c hc using 1
    field_simp
    linear_combination - Real.sin_sq_add_cos_sq η
  · convert (hasDerivAt_const η (1:ℝ)).div c hc using 1
    field_simp
    ring

/-- Differentiating the de Sitter spinor weight yields minus the conformal
connection coefficient `(3/2) Ω'/Ω`, with `Ω'/Ω = tan η`. -/
theorem deSitter_weight_derivative {H η : ℝ} (H0 : H ≠ 0) (cpos : 0 < Real.cos η)
    (hpos : 0 < H) :
    let Ω := fun a => 1 / (H * Real.cos a)
    let w := fun a => Ω a ^ (-3/2 : ℝ)
    HasDerivAt w (-(3/2 * (Real.sin η / Real.cos η)) * w η) η := by
  dsimp only
  have hp : 0 < 1 / (H * Real.cos η) := by positivity
  have h := (chart_derivatives H η H0 cpos.ne').2
  convert h.rpow_const (p := (-3/2 : ℝ)) (Or.inl hp.ne') using 1
  rw [Real.rpow_sub_one hp.ne']
  field_simp

/-- Removing the conformal connection term is the product rule, not an
assumption about mode frequencies. Once the time connection has coefficient
`(3/2) tan η`, the spatial generator passes through the scalar weight. -/
theorem conformal_equation_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : E →ₗ[ℝ] E) {η k w : ℝ} {weight : ℝ → ℝ} {s : ℝ → E} {s' : E}
    (hw : weight η = w) (dw : HasDerivAt weight (-k*w) η)
    (ds : HasDerivAt s s' η) :
    ∃ v : E, HasDerivAt (fun a => weight a • s a) v η ∧
      v + k • (weight η • s η) + K (weight η • s η) = w • (s' + K (s η)) := by
  refine ⟨_, dw.smul ds, ?_⟩
  rw [hw, map_smul]
  module

/-- Right multiplication by the three imaginary quaternion units, in
the coordinates (real, i, j, k). These are left-invariant tangent fields. -/
noncomputable def roundX (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![-x 1,x 0,x 3,-x 2]
noncomputable def roundY (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![-x 2,-x 3,x 0,x 1]
noncomputable def roundZ (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![-x 3,x 2,-x 1,x 0]

noncomputable def dot (x y : Fin 4 → ℝ) : ℝ := ∑ i, x i*y i

/-- Direct check that the quaternion fields are the global orthonormal
tangent frame of the unit round sphere. -/
theorem round_frame_gram (x : Fin 4 → ℝ) (unit : dot x x = 1) :
    dot x (roundX x) = 0 ∧ dot x (roundY x) = 0 ∧ dot x (roundZ x) = 0 ∧
    dot (roundX x) (roundY x) = 0 ∧ dot (roundY x) (roundZ x) = 0 ∧
    dot (roundZ x) (roundX x) = 0 ∧ dot (roundX x) (roundX x) = 1 ∧
    dot (roundY x) (roundY x) = 1 ∧ dot (roundZ x) (roundZ x) = 1 := by
  simp [dot, Fin.sum_univ_succ, roundX, roundY, roundZ] at unit ⊢
  repeat' first | constructor | ring1 | linear_combination unit

/-- Complex rank-two quaternion generators in the left Clifford module. -/
noncomputable def spinA : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, 0; 0, -Complex.I]
noncomputable def spinB : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
noncomputable def spinC : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I; Complex.I, 0]

/-- The Clifford table in a genuine two-component complex spinor fibre. -/
theorem spin_clifford_table :
    spinA*spinA = -1 ∧ spinB*spinB = -1 ∧ spinC*spinC = -1 ∧
    spinA*spinB = spinC ∧ spinB*spinC = spinA ∧ spinC*spinA = spinB ∧
    spinB*spinA = -spinC ∧ spinC*spinB = -spinA ∧ spinA*spinC = -spinB := by
  repeat' constructor
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, spinA, spinB, spinC, ← pow_two]

section RoundSpin
variable {R : Type*} [Ring R]

private theorem pure_sq {a x : R} (comm : Commute x a) (cliff : a*a = -1) :
    (a*x)*(a*x) = -(x*x) := by
  calc
    (a*x)*(a*x) = a*(x*a)*x := by noncomm_ring
    _ = (a*a)*(x*x) := by rw [comm.eq]; noncomm_ring
    _ = _ := by rw [cliff, neg_one_mul]

private theorem pure_cross {a b x y : R} (comm₁ : Commute x b) (comm₂ : Commute y a)
    (anti : b*a = -(a*b)) :
    (a*x)*(b*y) + (b*y)*(a*x) = (a*b)*(x*y-y*x) := by
  calc
    (a*x)*(b*y) + (b*y)*(a*x) = a*(x*b)*y + b*(y*a)*x := by noncomm_ring
    _ = (a*b)*(x*y)+(b*a)*(y*x) := by rw [comm₁.eq, comm₂.eq]; noncomm_ring
    _ = _ := by rw [anti]; noncomm_ring

theorem round_frame_principal_square (X Y Z a b c : R)
    (xx : a*a = -1) (yy : b*b = -1) (zz : c*c = -1)
    (ab : a*b = c) (bc : b*c = a) (ca : c*a = b)
    (ba : b*a = -c) (cb : c*b = -a) (ac : a*c = -b)
    (XY : X*Y-Y*X = 2*Z) (YZ : Y*Z-Z*Y = 2*X) (ZX : Z*X-X*Z = 2*Y)
    (mx : ∀ u ∈ [a,b,c], Commute X u) (my : ∀ u ∈ [a,b,c], Commute Y u)
    (mz : ∀ u ∈ [a,b,c], Commute Z u) :
    (a*X+b*Y+c*Z)^2 = -(X*X+Y*Y+Z*Z)+2*(a*X+b*Y+c*Z) := by
  let P := a*X+b*Y+c*Z
  change P^2 = -(X*X+Y*Y+Z*Z)+2*P
  calc
    P^2 = (a*X)*(a*X)+(b*Y)*(b*Y)+(c*Z)*(c*Z) +
        ((a*X)*(b*Y)+(b*Y)*(a*X)) + ((b*Y)*(c*Z)+(c*Z)*(b*Y)) +
        ((c*Z)*(a*X)+(a*X)*(c*Z)) := by dsimp [P]; noncomm_ring
    _ = _ := by
      rw [pure_sq (mx _ (by simp)) xx, pure_sq (my _ (by simp)) yy,
        pure_sq (mz _ (by simp)) zz,
        pure_cross (mx _ (by simp)) (my _ (by simp)) (by rw [ab,ba]),
        pure_cross (my _ (by simp)) (mz _ (by simp)) (by rw [bc,cb]),
        pure_cross (mz _ (by simp)) (mx _ (by simp)) (by rw [ca,ac]),
        XY,YZ,ZX,ab,bc,ca]
      dsimp [P]
      noncomm_ring

end RoundSpin

end FieldTheory.Vacuum.Geometry
end

section
/-! The normalization and symmetry of the actual round measure. -/
namespace FieldTheory.Vacuum.PolynomialSymmetry
open Set MeasureTheory Metric
open scoped Pointwise

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev Sphere (E : Type*) [MetricSpace E] [Zero E] := sphere (0 : E) 1

/-- The sphere measure inherited from ambient Euclidean volume by sectors. -/
def roundMeasure : Measure (Sphere E) := (volume : Measure E).toSphere

instance roundMeasure_finite : IsFiniteMeasure (roundMeasure (E := E)) :=
  inferInstanceAs (IsFiniteMeasure ((volume : Measure E).toSphere))
instance roundMeasure_fullSupport : (roundMeasure (E := E)).IsOpenPosMeasure :=
  inferInstanceAs (((volume : Measure E).toSphere).IsOpenPosMeasure)

/-- Orthogonal ambient maps carry the sphere into itself. -/
def sphereAction (L : E ≃ₗᵢ[ℝ] E) (x : Sphere E) : Sphere E :=
  ⟨L x.val, mem_sphere_zero_iff_norm.mpr (by
    rw [L.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.property)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sphereAction_continuous (L : E ≃ₗᵢ[ℝ] E) : Continuous (sphereAction L) :=
  (L.continuous.comp continuous_subtype_val).subtype_mk _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Preimages commute with the positive radial sector construction. -/
theorem sector_preimage (L : E ≃ₗᵢ[ℝ] E) (S : Set (Sphere E)) :
    L ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' S)) =
      Ioo (0:ℝ) 1 • (Subtype.val '' (sphereAction L ⁻¹' S)) := by
  ext x
  constructor
  · rintro ⟨r,hr, _, ⟨y,hy,rfl⟩, h⟩
    let z : Sphere E := sphereAction L.symm y
    have hz : sphereAction L z = y := Subtype.ext (L.apply_symm_apply y.val)
    refine ⟨r,hr,z.val,⟨z, (show sphereAction L z ∈ S by rwa [hz]), rfl⟩, ?_⟩
    apply L.injective
    simpa [z, sphereAction] using h
  · rintro ⟨r,hr, _, ⟨y,hy,rfl⟩, rfl⟩
    exact ⟨r,hr,L y.val,⟨sphereAction L y,hy,rfl⟩,(L.map_smul r y.val).symm⟩

/-- The sector definition transfers the actual Euclidean volume invariance
to the actual round measure, including reflections. -/
theorem sphereAction_measurePreserving (L : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereAction L) roundMeasure roundMeasure := by
  refine ⟨(sphereAction_continuous L).measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply (sphereAction_continuous L).measurable hS]
  unfold roundMeasure
  rw [Measure.toSphere_apply' _ ((sphereAction_continuous L).measurable hS),
    Measure.toSphere_apply' _ hS, ← sector_preimage]
  rw [L.measurePreserving.measure_preimage_emb L.toHomeomorph.toMeasurableEquiv.measurableEmbedding]

/-- Integral as a bounded linear operator on the sup-norm function space.
The factorization through L¹ avoids pointwise dominated differentiation. -/
def surfaceIntegral : C(Sphere E, ℂ) →L[ℝ] ℂ :=
  L1.integralCLM.comp (ContinuousMap.toLp 1 roundMeasure ℝ)

theorem surfaceIntegral_apply (f : C(Sphere E, ℂ)) :
    surfaceIntegral f = ∫ x, f x ∂roundMeasure := by
  let z := (ContinuousMap.toLp 1 roundMeasure ℝ f : Lp ℂ 1 roundMeasure)
  change L1.integralCLM z = _
  rw [← L1.integral_eq]
  have h := L1.integrable_coeFn z
  rw [← Lp.toLp_coeFn z (Lp.memLp z)]
  change L1.integral (h.toL1 (fun x => z x)) = _
  rw [← integral_eq (fun x => z x) h]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (μ := roundMeasure) (𝕜 := ℝ) f)

def sphereEquiv (L : E ≃ₗᵢ[ℝ] E) : Sphere E ≃ₜ Sphere E where
  toFun := sphereAction L
  invFun := sphereAction L.symm
  left_inv x := Subtype.ext (L.symm_apply_apply x.val)
  right_inv x := Subtype.ext (L.apply_symm_apply x.val)
  continuous_toFun := sphereAction_continuous L
  continuous_invFun := sphereAction_continuous L.symm

/-- Integration is constant along an orthogonal pullback. -/
theorem surfaceIntegral_comp (L : E ≃ₗᵢ[ℝ] E) (f : C(Sphere E, ℂ)) :
    surfaceIntegral (f.comp (sphereEquiv L : C(Sphere E, Sphere E))) = surfaceIntegral f := by
  rw [surfaceIntegral_apply, surfaceIntegral_apply]
  exact (sphereAction_measurePreserving L).integral_comp
    ((sphereEquiv L).toMeasurableEquiv.measurableEmbedding) f

/-- A derivative in the sup norm can be integrated without a separate
pointwise bound or dominated-convergence hypothesis. -/
theorem integrated_flow_derivative_zero (L : ℝ → E ≃ₗᵢ[ℝ] E)
    (p p' : C(Sphere E, ℂ))
    (deriv : HasDerivAt (fun t => p.comp (sphereEquiv (L t) : C(Sphere E, Sphere E))) p' 0) :
    surfaceIntegral p' = 0 := by
  have h := surfaceIntegral.hasFDerivAt.comp_hasDerivAt 0 deriv
  have hfun : (fun t => surfaceIntegral (p.comp (sphereEquiv (L t) : C(Sphere E, Sphere E)))) =
      fun _ : ℝ => surfaceIntegral p := funext fun t => surfaceIntegral_comp (L t) p
  change HasDerivAt (fun t => surfaceIntegral (p.comp (sphereEquiv (L t) : C(Sphere E, Sphere E))))
    (surfaceIntegral p') 0 at h
  rw [hfun] at h
  exact h.unique (hasDerivAt_const 0 (surfaceIntegral p))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pullback of a coordinate polynomial differentiates in the sup norm.
There is no need to formalize a universal theorem about elliptic operators. -/
theorem hasDerivAt_polynomial_of_coords {d : ℕ}
    (p : MvPolynomial (Fin d) ℂ)
    {a : ℝ → Fin d → C(Sphere E, ℂ)} {v : Fin d → C(Sphere E, ℂ)}
    (ha : ∀ i, HasDerivAt (fun t => a t i) (v i) 0) :
    HasDerivAt (fun t => MvPolynomial.aeval (a t) p)
      (∑ i, v i * MvPolynomial.aeval (a 0) (MvPolynomial.pderiv i p)) 0 := by
  have H := PolynomialDensity.hasDerivAt_eval_curve
    (MvPolynomial.map (algebraMap ℂ C(Sphere E, ℂ)) p) ha
  simp_rw [MvPolynomial.pderiv_map, ← MvPolynomial.eval₂_eq_eval_map,
    ← MvPolynomial.aeval_def] at H
  exact H

/-- The infinitesimal product identity for actual orthogonal pullbacks. -/
theorem bilinear_skew_from_flow (L : ℝ → E ≃ₗᵢ[ℝ] E)
    (id0 : ∀ x : Sphere E, sphereAction (L 0) x = x)
    (p q p' q' : C(Sphere E, ℂ))
    (hp : HasDerivAt (fun t => p.comp (sphereEquiv (L t) : C(Sphere E, Sphere E))) p' 0)
    (hq : HasDerivAt (fun t => q.comp (sphereEquiv (L t) : C(Sphere E, Sphere E))) q' 0) :
    surfaceIntegral (p' * q + p * q') = 0 := by
  apply integrated_flow_derivative_zero L (p*q)
  have h0 (f : C(Sphere E, ℂ)) :
      f.comp (sphereEquiv (L 0) : C(Sphere E, Sphere E)) = f := by
    ext x
    exact congrArg f (id0 x)
  have h := HasDerivAt.mul hp hq
  rw [h0, h0] at h
  change HasDerivAt (fun t => (p * q).comp (sphereEquiv (L t) : C(Sphere E, Sphere E))) _ 0 at h
  exact h

/-- Flow generated by a round quaternion axis: cos(t) I + sin(t) J.
Only the three elementary checked identities of the axis enter the proof. -/
def quaternionRotation (J : E →ₗ[ℝ] E) (sq : ∀ x, J (J x) = -x)
    (norm : ∀ x, ‖J x‖ = ‖x‖) (orth : ∀ x, inner ℝ x (J x) = 0)
    (t : ℝ) : E ≃ₗᵢ[ℝ] E where
  toFun x := Real.cos t • x + Real.sin t • J x
  invFun x := Real.cos t • x - Real.sin t • J x
  left_inv x := by
    simp only [map_add, map_smul, sq]
    match_scalars <;> ring_nf
    all_goals nlinarith [Real.sin_sq_add_cos_sq t]
  right_inv x := by
    simp only [map_sub, map_smul, sq]
    match_scalars <;> ring_nf
    all_goals nlinarith [Real.sin_sq_add_cos_sq t]
  map_add' x y := by
    simp only [map_add,smul_add]
    abel
  map_smul' c x := by
    simp only [map_smul,RingHom.id_apply,smul_add]
    module
  norm_map' x := by
    have h0 : inner ℝ (Real.cos t • x) (Real.sin t • J x) = 0 := by
      simp [real_inner_smul_left,real_inner_smul_right,orth]
    have h1 : ‖Real.cos t • x + Real.sin t • J x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_add_sq_real,h0]
      simp only [norm_smul,Real.norm_eq_abs,norm,mul_pow,sq_abs,mul_zero,add_zero]
      rw [← add_mul, add_comm (Real.cos t ^ 2), Real.sin_sq_add_cos_sq, one_mul]
    have h := (sq_eq_sq_iff_abs_eq_abs _ _).mp h1
    simpa using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem quaternionRotation_zero (J : E →ₗ[ℝ] E) (sq : ∀ x, J (J x) = -x)
    (norm : ∀ x, ‖J x‖ = ‖x‖) (orth : ∀ x, inner ℝ x (J x) = 0)
    (x : Sphere E) : sphereAction (quaternionRotation J sq norm orth 0) x = x := by
  apply Subtype.ext
  change Real.cos 0 • x.val + Real.sin 0 • J x.val = x.val
  simp

section QuaternionCoordinates
open PolynomialDensity

variable {d : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "S" => Round d 1

/-- Coordinate of the round tangent field, as a continuous function. -/
def axisCoord (J : A →ₗ[ℝ] A) (i : Fin d) : C(S, ℂ) :=
  ⟨fun x => (EuclideanSpace.equiv (Fin d) ℝ (J x.val) i : ℂ),
   Complex.continuous_ofReal.comp ((continuous_apply i).comp
     ((EuclideanSpace.equiv (Fin d) ℝ).continuous.comp
       (J.continuous_of_finiteDimensional.comp continuous_subtype_val)))⟩

def coordOrbit (J : A →ₗ[ℝ] A) (sq : ∀ x, J (J x) = -x)
    (norm : ∀ x, ‖J x‖ = ‖x‖) (orth : ∀ x, inner ℝ x (J x) = 0)
    (t : ℝ) (i : Fin d) : C(S, ℂ) :=
  (roundCoord ℂ d 1 i).comp
    (sphereEquiv (quaternionRotation J sq norm orth t) : C(S,S))

theorem coordOrbit_derivative (J : A →ₗ[ℝ] A) (sq : ∀ x, J (J x) = -x)
    (norm : ∀ x, ‖J x‖ = ‖x‖) (orth : ∀ x, inner ℝ x (J x) = 0) (i : Fin d) :
    HasDerivAt (fun t => coordOrbit J sq norm orth t i) (axisCoord J i) 0 := by
  have hc (t : ℝ) : coordOrbit J sq norm orth t i =
       Real.cos t • roundCoord ℂ d 1 i + Real.sin t • axisCoord J i := by
    ext x
    change ((EuclideanSpace.equiv (Fin d) ℝ
      (Real.cos t • x.val + Real.sin t • J x.val) i : ℝ) : ℂ) = _
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_mul]
    rfl
  simp_rw [hc]
  have h := HasDerivAt.add ((Real.hasDerivAt_cos 0).smul_const (roundCoord ℂ d 1 i))
    ((Real.hasDerivAt_sin 0).smul_const (axisCoord J i))
  convert h using 1
  simp

/-- Weyl polynomial differentiation as a derivative in C(S³), not a
pointwise derivative asserted to commute with integration. -/
theorem quaternionPolynomial_orbit (J : A →ₗ[ℝ] A) (sq : ∀ x, J (J x) = -x)
    (norm : ∀ x, ‖J x‖ = ‖x‖) (orth : ∀ x, inner ℝ x (J x) = 0)
    (p : Pol ℂ d) :
    HasDerivAt (fun t => (eval (roundCoord ℂ d 1) p).comp
      (sphereEquiv (quaternionRotation J sq norm orth t) : C(S,S)))
      (eval (roundCoord ℂ d 1) (linearField (ambientCoeffs J) p)) 0 := by
  have H := hasDerivAt_polynomial_of_coords p (coordOrbit_derivative J sq norm orth)
  have orbit (t : ℝ) : MvPolynomial.aeval (coordOrbit J sq norm orth t) p =
      (eval (roundCoord ℂ d 1) p).comp
        (sphereEquiv (quaternionRotation J sq norm orth t) : C(S,S)) := by
    ext x
    change eval _ _ _ = _
    rw [eval_apply, ContinuousMap.comp_apply, eval_apply]
    rfl
  simp_rw [orbit] at H
  convert H using 1
  ext x
  simp only [eval_apply,linearField_eval,ContinuousMap.sum_apply,ContinuousMap.mul_apply]
  change (∑ i, (∑ j, ambientCoeffs J i j * (EuclideanSpace.equiv (Fin d) ℝ x.val j : ℂ)) *
    MvPolynomial.eval _ (MvPolynomial.pderiv i p)) = _
  simp only [ambientCoeffs_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change MvPolynomial.eval _ _ = eval (coordOrbit J sq norm orth 0) _ x
  rw [eval_apply]
  congr 1
  apply congrArg (fun a : Fin d → ℂ => MvPolynomial.eval a)
  funext j
  change _ = roundCoord ℂ d 1 j (sphereAction (quaternionRotation J sq norm orth 0) x)
  rw [quaternionRotation_zero]

/-- Pointwise complex conjugation is a bounded real-linear operator. -/
def conjOnSphere : C(S, ℂ) →L[ℝ] C(S, ℂ) :=
  Complex.conjCLE.toContinuousLinearMap.compLeftContinuous ℝ S

/-- Integration by parts for the actual sphere L² generator. No PDE
regularity or spectral theorem enters this identity. -/
theorem quaternion_roundGenerator_skew (J : A →ₗ[ℝ] A) (sq : ∀ x, J (J x) = -x)
    (norm : ∀ x, ‖J x‖ = ‖x‖) (orth : ∀ x, inner ℝ x (J x) = 0)
    (f g : roundCore (roundMeasure (E := A))) :
    let D := roundGenerator roundMeasure J (fun x _ => orth x)
    inner ℂ (D f) g = -inner ℂ f (D g) := by
  let ν : Measure S := roundMeasure
  let R := evalL2 ν (roundCoord ℂ d 1)
  obtain ⟨p,hp⟩ := f.property
  obtain ⟨q,hq⟩ := g.property
  have fp : f = R.rangeRestrict p := Subtype.ext hp.symm
  have gq : g = R.rangeRestrict q := Subtype.ext hq.symm
  dsimp only
  rw [fp,gq]
  change inner ℂ (roundGenerator ν J _ ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict p))
      ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict q) =
    -inner ℂ ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict p)
      (roundGenerator ν J _ ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict q))
  rw [roundGenerator_eval,roundGenerator_eval]
  let p₀ := eval (roundCoord ℂ d 1) p
  let q₀ := eval (roundCoord ℂ d 1) q
  let p₁ := eval (roundCoord ℂ d 1) (linearField (ambientCoeffs J) p)
  let q₁ := eval (roundCoord ℂ d 1) (linearField (ambientCoeffs J) q)
  let L := quaternionRotation J sq norm orth
  have hp' := quaternionPolynomial_orbit J sq norm orth p
  have hq' := quaternionPolynomial_orbit J sq norm orth q
  have hconj := conjOnSphere.hasFDerivAt.comp_hasDerivAt 0 hp'
  have hc : HasDerivAt (fun t => (conjOnSphere p₀).comp (sphereEquiv (L t) : C(S,S)))
      (conjOnSphere p₁) 0 := hconj
  have H := bilinear_skew_from_flow L (quaternionRotation_zero J sq norm orth)
     (conjOnSphere p₀) q₀ (conjOnSphere p₁) q₁ hc hq'
  rw [map_add, mul_comm (conjOnSphere p₁), mul_comm (conjOnSphere p₀)] at H
  change inner ℂ (ContinuousMap.toLp 2 ν ℂ p₁) (ContinuousMap.toLp 2 ν ℂ q₀) =
    -inner ℂ (ContinuousMap.toLp 2 ν ℂ p₀) (ContinuousMap.toLp 2 ν ℂ q₁)
  rw [ContinuousMap.inner_toLp,ContinuousMap.inner_toLp]
  rw [surfaceIntegral_apply,surfaceIntegral_apply] at H
  apply eq_neg_of_add_eq_zero_left
  exact H

end QuaternionCoordinates

section ConcreteFrame
local notation "A₄" => EuclideanSpace ℝ (Fin 4)
local notation "V₄" => (Fin 4 → ℝ)
open Geometry

/-- These are exactly the three coordinate frame fields used in the spin
square, not a second choice of orthogonal action. -/
def axisTable (k : Fin 3) : V₄ → V₄ := ![roundX,roundY,roundZ] k

def axisLinear (k : Fin 3) : V₄ →ₗ[ℝ] V₄ where
  toFun := axisTable k
  map_add' x y := by
    ext i
    fin_cases k <;> fin_cases i <;> simp [axisTable,roundX,roundY,roundZ,add_comm]
  map_smul' c x := by
    ext i
    fin_cases k <;> fin_cases i <;> simp [axisTable,roundX,roundY,roundZ]

def axis (k : Fin 3) : A₄ →ₗ[ℝ] A₄ :=
  let e := EuclideanSpace.equiv (Fin 4) ℝ
  e.symm.toLinearEquiv.toLinearMap.comp ((axisLinear k).comp e.toLinearEquiv.toLinearMap)

theorem axis_apply (k : Fin 3) (x : A₄) (i : Fin 4) :
    (axis k x) i = axisTable k (fun j => x j) i := rfl

theorem axis_sq (k : Fin 3) (x : A₄) : axis k (axis k x) = -x := by
  ext i
  rw [axis_apply]
  simp_rw [axis_apply]
  fin_cases k <;> fin_cases i <;> rfl

theorem axis_norm (k : Fin 3) (x : A₄) : ‖axis k x‖ = ‖x‖ := by
  have h : ‖axis k x‖^2 = ‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp only [axis_apply]
    fin_cases k <;> simp [axisTable,roundX,roundY,roundZ,Fin.sum_univ_succ] <;> ring
  simpa using (sq_eq_sq_iff_abs_eq_abs _ _).mp h

theorem axis_orth (k : Fin 3) (x : A₄) : inner ℝ x (axis k x) = 0 := by
  let f : A₄ →ₗᵢ[ℝ] A₄ := ⟨axis k,axis_norm k⟩
  have h := f.inner_map_map x (axis k x)
  change inner ℝ (axis k x) (axis k (axis k x)) = inner ℝ x (axis k x) at h
  rw [axis_sq,inner_neg_right,real_inner_comm] at h
  linarith

/-- The genuine S³ quaternion generator is skew on the common dense core,
for all three frame axes and the actual measure induced by Euclidean volume. -/
theorem concrete_round_axis_skew (k : Fin 3)
    (f g : PolynomialDensity.roundCore (roundMeasure (E := A₄))) :
    let D := PolynomialDensity.roundGenerator roundMeasure (axis k) (fun x _ => axis_orth k x)
    inner ℂ (D f) g = -inner ℂ f (D g) :=
  quaternion_roundGenerator_skew _ (axis_sq k) (axis_norm k) (axis_orth k) f g

end ConcreteFrame

end
end FieldTheory.Vacuum.PolynomialSymmetry
end
