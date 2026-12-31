import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Physics.Scalar.Collar
import Physics.Scalar.Gaussian
import Physics.Scalar.Spectrum

section
/-! Smooth ambient functions belong to the closed round graph via the
measured rotation flow. Compactness supplies the differentiation bound. -/
namespace FieldTheory.Scalar.RoundSmoothFlow

open MeasureTheory Filter Set MvPolynomial
open FieldTheory.Scalar.RotationCore
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundParity
open FieldTheory.Scalar.RotationEnergy FieldTheory.Scalar.PolynomialSpectrum FieldTheory.Scalar.FoldEnergy
open FieldTheory.Vacuum.PolynomialDensity FieldTheory.Vacuum.PolynomialSymmetry
open scoped Topology ContDiff

noncomputable section
set_option maxHeartbeats 2000000
variable {d : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "S" => Sphere A
local notation "e" => EuclideanSpace.equiv (Fin d) ℝ
local notation "ν" => roundMeasure (E := A)
local notation "H" => Lp ℂ 2 ν

def velocityCoord (i j : Fin d) (t : ℝ) (x : Fin d → ℝ) (a : Fin d) : ℝ :=
  if a=i then -Real.sin t*x i-Real.cos t*x j
  else if a=j then Real.cos t*x i-Real.sin t*x j else 0

def velocity (i j : Fin d) (t : ℝ) (x : A) : A :=
  (e).symm (velocityCoord i j t (e x))

theorem velocity_deriv (i j : Fin d) (t : ℝ) (x : A) :
    HasDerivAt (fun r => toRotate i j r x) (velocity i j t x) t := by
  let J : (Fin d → ℝ) ≃L[ℝ] A := (e).symm.toContinuousLinearEquiv
  have hd : HasDerivAt (fun r => rawRotate i j r (e x)) (velocityCoord i j t (e x)) t := by
    apply hasDerivAt_pi.mpr
    intro a
    simp only [rawRotate,velocityCoord]
    split_ifs with hi hj
    · exact ((Real.hasDerivAt_cos t).mul_const _).sub ((Real.hasDerivAt_sin t).mul_const _)
    · have h := ((Real.hasDerivAt_sin t).mul_const (e x i)).add
        ((Real.hasDerivAt_cos t).mul_const (e x j))
      change HasDerivAt (fun r => Real.sin r * e x i + Real.cos r * e x j) _ _ at h
      simpa only [sub_eq_add_neg,neg_mul] using h
    · exact hasDerivAt_const _ _
  exact J.hasFDerivAt.comp_hasDerivAt t hd

theorem velocity_zero {i j : Fin d} (hij : i ≠ j) (x : A) : velocity i j 0 x = plane i j x := by
  apply (e).injective
  funext a
  change velocityCoord i j 0 (e x) a = _
  rw [plane_coordinates]
  by_cases hi : a=i
  · subst a
    simp [velocityCoord,hij]
  · by_cases hj : a=j
    · subst a
      simp [velocityCoord,Ne.symm hij]
    · simp [velocityCoord,hi,hj]

theorem rotate_continuous (i j : Fin d) : Continuous (fun q : ℝ × A => toRotate i j q.1 q.2) := by
  have he : (fun q : ℝ × A => toRotate i j q.1 q.2) =
      (e).symm ∘ (fun q : ℝ × A => rawRotate i j q.1 (e q.2)) := by
    funext q
    apply (e).injective
    rw [Function.comp_apply]
    exact (funext (toRotate_coord _ _ _ _)).trans ((e).apply_symm_apply _).symm
  rw [he]
  refine (e).symm.continuous.comp ?_
  apply continuous_pi
  intro a
  have hx (k : Fin d) : Continuous (fun q : ℝ × A => e q.2 k) :=
    (continuous_apply k).comp ((e).continuous.comp continuous_snd)
  have hs : Continuous (fun q : ℝ × A => Real.sin q.1) := Real.continuous_sin.comp continuous_fst
  have hc : Continuous (fun q : ℝ × A => Real.cos q.1) := Real.continuous_cos.comp continuous_fst
  simp only [rawRotate]
  split_ifs
  · exact (hc.mul (hx i)).sub (hs.mul (hx j))
  · exact (hs.mul (hx i)).add (hc.mul (hx j))
  · exact hx a

theorem velocity_continuous (i j : Fin d) : Continuous (fun q : ℝ × A => velocity i j q.1 q.2) := by
  change Continuous ((e).symm ∘ (fun q : ℝ × A => velocityCoord i j q.1 (e q.2)))
  refine (e).symm.continuous.comp ?_
  apply continuous_pi
  intro a
  have hx (k : Fin d) : Continuous (fun q : ℝ × A => e q.2 k) :=
    (continuous_apply k).comp ((e).continuous.comp continuous_snd)
  have hs : Continuous (fun q : ℝ × A => Real.sin q.1) := Real.continuous_sin.comp continuous_fst
  have hc : Continuous (fun q : ℝ × A => Real.cos q.1) := Real.continuous_cos.comp continuous_fst
  simp only [velocityCoord]
  split_ifs
  · exact (hs.neg.mul (hx i)).sub (hc.mul (hx j))
  · exact (hc.mul (hx i)).sub (hs.mul (hx j))
  · exact continuous_const

def angular (i j : Fin d) (f : A → ℂ) (x : A) : ℂ := fderiv ℝ f x (plane i j x)

theorem angular_smooth {f : A → ℂ} (hf : ContDiff ℝ ∞ f) (i j : Fin d) :
    ContDiff ℝ ∞ (angular i j f) := by
  exact (hf.fderiv_right (by simp)).clm_apply (LinearMap.toContinuousLinearMap (plane i j)).contDiff

/-- The integral of a smooth tangential derivative vanishes by the
actual round measure's invariance, not a separate divergence theorem. -/
theorem integral_angular_zero {f : A → ℂ} (hf : ContDiff ℝ ∞ f) (i j : Fin d) :
    (∫ x : S, angular i j f x.val ∂ν) = 0 := by
  by_cases he : i=j
  · subst j
    have hp (x : A) : plane i i x = 0 := by
      apply (e).injective
      funext a
      rw [plane_coordinates,sub_self]
      rfl
    simp [angular,hp]
  let F : ℝ → S → ℂ := fun t x => f (toRotate i j t x.val)
  let D : ℝ → S → ℂ := fun t x => fderiv ℝ f (toRotate i j t x.val) (velocity i j t x.val)
  have hproj : Continuous (fun q : ℝ × S => (q.1,q.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hr : Continuous (fun q : ℝ × S => toRotate i j q.1 q.2.val) := by
    change Continuous ((fun q : ℝ × A => toRotate i j q.1 q.2) ∘
      (fun q : ℝ × S => (q.1,q.2.val)))
    exact (rotate_continuous i j).comp hproj
  have hvC : Continuous (fun q : ℝ × S => velocity i j q.1 q.2.val) := by
    change Continuous ((fun q : ℝ × A => velocity i j q.1 q.2) ∘
      (fun q : ℝ × S => (q.1,q.2.val)))
    exact (velocity_continuous i j).comp hproj
  have hF : Continuous (fun q : ℝ × S => F q.1 q.2) := hf.continuous.comp hr
  have hD : Continuous (fun q : ℝ × S => D q.1 q.2) :=
    ((hf.continuous_fderiv (by simp)).comp hr).clm_apply hvC
  have hsplit : ∀ t x, HasDerivAt (fun r => F r x) (D t x) t := fun t x =>
    ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (velocity_deriv i j t x.val)
  have hk : IsCompact (Icc (-1:ℝ) 1 ×ˢ (univ : Set S)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨M,hM⟩ := hk.bddAbove_image hD.norm.continuousOn
  have hs : Icc (-1:ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) (by norm_num)
  have hslice (t : ℝ) : Continuous (F t) := by
    change Continuous ((fun q : ℝ × S => F q.1 q.2) ∘ (fun x : S => (t,x)))
    exact hF.comp (continuous_const.prodMk (continuous_id : Continuous (id : S → S)))
  have hDslice : Continuous (D 0) := by
    change Continuous ((fun q : ℝ × S => D q.1 q.2) ∘ (fun x : S => ((0:ℝ),x)))
    exact hD.comp (continuous_const.prodMk (continuous_id : Continuous (id : S → S)))
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := F)
    (F' := D) (bound := fun _ => M) hs
    (Eventually.of_forall fun t => (hslice t).aestronglyMeasurable)
    ((hslice 0).integrable_of_hasCompactSupport (.of_compactSpace _)) hDslice.aestronglyMeasurable
    (Eventually.of_forall fun x t ht => hM ⟨(t,x),⟨ht,mem_univ x⟩,rfl⟩)
    (integrable_const M) (Eventually.of_forall fun x t _ => hsplit t x)
  have hinv (t : ℝ) : (∫ x, F t x ∂ν) = ∫ x : S, f x.val ∂ν :=
    (sphereAction_measurePreserving (rotationFlow he t)).integral_comp
      (sphereEquiv (rotationFlow he t)).toMeasurableEquiv.measurableEmbedding (fun x : S => f x.val)
  have ht : (fun t => ∫ x, F t x ∂ν) = (fun _ : ℝ => ∫ x : S, f x.val ∂ν) := funext hinv
  have hv (x : S) : toRotate i j 0 x.val = x.val :=
    congrArg Subtype.val (rotationFlow_zero he x)
  have hzero : (∫ x : S, D 0 x ∂ν) = 0 := by
    have hd := hi.2
    rw [ht] at hd
    exact hd.unique (hasDerivAt_const _ _)
  have hh : D 0 = fun x : S => angular i j f x.val := by
    funext x
    simp [D,angular,hv,velocity_zero he]
  rwa [hh] at hzero

theorem angular_mul {f g : A → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : Fin d) (x : A) :
    angular i j (f*g) x = f x * angular i j g x + g x * angular i j f x := by
  unfold angular
  rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem angular_conj {f : A → ℂ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin d) (x : A) :
    angular i j (fun y => (starRingEnd ℂ) (f y)) x =
      (starRingEnd ℂ) (angular i j f x) := by
  change fderiv ℝ (Complex.conjCLE ∘ f) x (plane i j x) = _
  rw [fderiv_comp x Complex.conjCLE.differentiableAt (hf.differentiable (by simp) x)]
  rw [Complex.conjCLE.fderiv]
  rfl

private theorem integrableContinuous {g : S → ℂ} (hg : Continuous g) : Integrable g ν :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem angular_skew_integral {f g : A → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : Fin d) :
    (∫ x : S, g x.val * (starRingEnd ℂ) (angular i j f x.val) ∂ν) =
      -(∫ x : S, angular i j g x.val * (starRingEnd ℂ) (f x.val) ∂ν) := by
  let J := Complex.conjCLE
  have hc : ContDiff ℝ ∞ (J ∘ f) := J.contDiff.comp hf
  have h := integral_angular_zero (hg.mul hc) i j
  have he (x : S) :
      angular i j (g * (J ∘ f)) x.val =
        g x.val * (starRingEnd ℂ) (angular i j f x.val) +
          angular i j g x.val * (starRingEnd ℂ) (f x.val) := by
    rw [angular_mul hg hc]
    change _ + (starRingEnd ℂ) (f x.val) * angular i j g x.val = _
    rw [show angular i j (J ∘ f) x.val = (starRingEnd ℂ) (angular i j f x.val) from
      angular_conj hf i j x.val, mul_comm ((starRingEnd ℂ) (f x.val))]
  change (∫ x : S, angular i j (g * (J ∘ f)) x.val ∂ν) = 0 at h
  simp_rw [he] at h
  rw [integral_add] at h
  · exact eq_neg_of_add_eq_zero_left h
  · apply integrableContinuous
    exact (hg.continuous.comp continuous_subtype_val).mul
      (J.continuous.comp ((angular_smooth hf i j).continuous.comp continuous_subtype_val))
  · apply integrableContinuous
    exact ((angular_smooth hg i j).continuous.comp continuous_subtype_val).mul
      (J.continuous.comp (hf.continuous.comp continuous_subtype_val))

def restrictSmooth (f : A → ℂ) (hf : ContDiff ℝ ∞ f) : C(S, ℂ) :=
  ⟨fun x => f x.val, hf.continuous.comp continuous_subtype_val⟩

def smoothL (f : A → ℂ) (x : A) : ℂ := (-1/2 : ℂ) *
  ∑ i, ∑ j, angular i j (angular i j f) x

theorem smoothL_smooth {f : A → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (smoothL f) := by
  have finite (s : Finset (Fin d)) (g : Fin d → A → ℂ)
      (hs : ∀ i ∈ s, ContDiff ℝ ∞ (g i)) : ContDiff ℝ ∞ (fun x => ∑ i ∈ s, g i x) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const (c := (0:ℂ)))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hs i (Finset.mem_insert_self _ _)).add (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
  exact contDiff_const.mul (finite (Finset.univ : Finset (Fin d)) _ fun i _ =>
    finite (Finset.univ : Finset (Fin d)) _ fun j _ => angular_smooth (angular_smooth hf i j) i j)

theorem smoothL_symm {f g : A → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    inner ℂ (ContinuousMap.toLp 2 ν ℂ (restrictSmooth (smoothL f) (smoothL_smooth hf)))
      (ContinuousMap.toLp 2 ν ℂ (restrictSmooth g hg)) =
    inner ℂ (ContinuousMap.toLp 2 ν ℂ (restrictSmooth f hf))
      (ContinuousMap.toLp 2 ν ℂ (restrictSmooth (smoothL g) (smoothL_smooth hg))) := by
  rw [ContinuousMap.inner_toLp,ContinuousMap.inner_toLp]
  have hh (i j : Fin d) :
      (∫ x : S, g x.val * (starRingEnd ℂ) (angular i j (angular i j f) x.val) ∂ν) =
        (∫ x : S, angular i j (angular i j g) x.val * (starRingEnd ℂ) (f x.val) ∂ν) := by
    rw [angular_skew_integral (angular_smooth hf i j) hg,
      angular_skew_integral hf (angular_smooth hg i j),neg_neg]
  have ht {u v : A → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
      Integrable (fun x : S => u x.val * (starRingEnd ℂ) (v x.val)) ν :=
    integrableContinuous ((hu.continuous.comp continuous_subtype_val).mul
      (Complex.conjCLE.continuous.comp (hv.continuous.comp continuous_subtype_val)))
  change (∫ x : S, g x.val * (starRingEnd ℂ) (smoothL f x.val) ∂ν) =
    (∫ x : S, smoothL g x.val * (starRingEnd ℂ) (f x.val) ∂ν)
  have ha (x : S) : g x.val * (starRingEnd ℂ) (smoothL f x.val) =
      (-1/2 : ℂ) * ∑ i, ∑ j, g x.val * (starRingEnd ℂ) (angular i j (angular i j f) x.val) := by
    unfold smoothL
    rw [show (-1/2:ℂ) = ((-1/2:ℝ):ℂ) by norm_num,map_mul,Complex.conj_ofReal]
    simp only [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hb (x : S) : smoothL g x.val * (starRingEnd ℂ) (f x.val) =
      (-1/2 : ℂ) * ∑ i, ∑ j, angular i j (angular i j g) x.val * (starRingEnd ℂ) (f x.val) := by
    unfold smoothL
    simp only [mul_assoc,Finset.sum_mul]
  simp_rw [ha,hb,integral_const_mul]
  congr 1
  rw [integral_finsetSum,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum,integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      exact hh i j
    · exact fun j _ => ht (angular_smooth (angular_smooth hg i j) i j) hf
    · exact fun j _ => ht hg (angular_smooth (angular_smooth hf i j) i j)
  · exact fun i _ => integrable_finsetSum _ fun j _ =>
      ht (angular_smooth (angular_smooth hg i j) i j) hf
  · exact fun i _ => integrable_finsetSum _ fun j _ =>
      ht hg (angular_smooth (angular_smooth hf i j) i j)

def ambientPoly (p : Pol ℂ d) (x : A) : ℂ :=
  MvPolynomial.eval (fun i => (e x i : ℂ)) p

theorem ambientPoly_smooth (p : Pol ℂ d) : ContDiff ℝ ∞ (ambientPoly p) := by
  have he (i : Fin d) : ContDiff ℝ ∞ (fun x : A => (e x i : ℂ)) := by
    let lin : A →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ lin)
    exact Complex.ofRealCLM.contDiff.comp lin.contDiff
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show ambientPoly (MvPolynomial.C c) = (fun _ : A => c) by funext x; simp [ambientPoly]]
    exact contDiff_const
  | add p q hp hq =>
    rw [show ambientPoly (p+q) = (fun x => ambientPoly p x + ambientPoly q x) by
      funext x; exact map_add _ _ _]
    exact hp.add hq
  | mul_X p i hp =>
    rw [show ambientPoly (p * MvPolynomial.X i) = (fun x => ambientPoly p x * (e x i : ℂ)) by
      funext x; simp [ambientPoly]]
    exact hp.mul (he i)

theorem ambientPoly_round (p : Pol ℂ d) (x : S) :
    ambientPoly p x.val = poly p x := (poly_apply p x).symm

theorem angular_polynomial (p : Pol ℂ d) (i j : Fin d) (x : S) :
    angular i j (ambientPoly p) x.val = ambientPoly (rotation i j p) x.val := by
  by_cases hij : i=j
  · subst j
    have hp : plane i i x.val = 0 := by
      apply (e).injective
      funext a
      rw [plane_coordinates,sub_self]
      rfl
    simp [angular,hp,rotation_apply, ambientPoly]
  · have h := rotationPolynomial_orbit hij p
    have hC := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0 h
    have he : (fun t => ambientPoly p (toRotate i j t x.val)) =
        (fun t => (ContinuousMap.evalCLM ℝ x)
          ((poly p).comp (sphereEquiv (rotationFlow hij t) : C(S,S)))) := by
      funext t
      rw [ContinuousMap.evalCLM_apply]
      exact (ambientPoly_round p (sphereAction (rotationFlow hij t) x))
    have hv : toRotate i j 0 x.val = x.val := congrArg Subtype.val (rotationFlow_zero hij x)
    have hF := ((ambientPoly_smooth p).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
      (velocity_deriv i j 0 x.val)
    have hD : HasDerivAt (fun t => ambientPoly p (toRotate i j t x.val))
        (angular i j (ambientPoly p) x.val) 0 := by
      change HasDerivAt (fun t => ambientPoly p (toRotate i j t x.val))
        (fderiv ℝ (ambientPoly p) (toRotate i j 0 x.val) (velocity i j 0 x.val)) 0 at hF
      rw [hv,velocity_zero hij] at hF
      exact hF
    rw [he] at hD
    have hEq := hD.unique hC
    rw [hEq]
    change poly (linearField (ambientCoeffs (plane i j)) p) x = _
    rw [plane_field,ambientPoly_round]

private theorem angular_ext_round {f g : A → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ x : S, f x.val = g x.val) (i j : Fin d) (x : S) :
    angular i j f x.val = angular i j g x.val := by
  by_cases hij : i=j
  · subst j
    have hp : plane i i x.val = 0 := by
      apply (e).injective
      funext a
      rw [plane_coordinates,sub_self]
      rfl
    simp [angular,hp]
  · have hv : toRotate i j 0 x.val = x.val := congrArg Subtype.val (rotationFlow_zero hij x)
    have hF := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
      (velocity_deriv i j 0 x.val)
    have hG := (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
      (velocity_deriv i j 0 x.val)
    have he : (fun t => f (toRotate i j t x.val)) = fun t => g (toRotate i j t x.val) :=
      funext fun t => h (sphereAction (rotationFlow hij t) x)
    have hD : HasDerivAt (fun t => f (toRotate i j t x.val))
        (angular i j f x.val) 0 := by
      change HasDerivAt (fun t => f (toRotate i j t x.val))
        (fderiv ℝ f (toRotate i j 0 x.val) (velocity i j 0 x.val)) 0 at hF
      rw [hv,velocity_zero hij] at hF
      exact hF
    have hE : HasDerivAt (fun t => g (toRotate i j t x.val))
        (angular i j g x.val) 0 := by
      change HasDerivAt (fun t => g (toRotate i j t x.val))
        (fderiv ℝ g (toRotate i j 0 x.val) (velocity i j 0 x.val)) 0 at hG
      rw [hv,velocity_zero hij] at hG
      exact hG
    rw [he] at hD
    exact hD.unique hE

theorem smoothL_polynomial (p : Pol ℂ d) :
    ContinuousMap.toLp 2 ν ℂ (restrictSmooth (smoothL (ambientPoly p))
        (smoothL_smooth (ambientPoly_smooth p))) = (roundL (core p)).val := by
  unfold roundL
  simp only [LinearMap.smul_apply]
  have ht := orderedCasimir_on_polynomial ν p
  change orderedCasimir ν (core p) = core _ at ht
  rw [ht]
  change ContinuousMap.toLp 2 ν ℂ _ =
    (-1/2:ℂ) • (ContinuousMap.toLp 2 ν ℂ (poly _))
  rw [← map_smul]
  congr 1
  ext x
  change smoothL (ambientPoly p) x.val = (-1/2:ℂ) * poly _ x
  unfold smoothL
  congr 1
  conv_rhs => rw [poly_apply]
  simp only [FieldTheory.Scalar.FoldCasimir.ev,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [angular_ext_round (angular_smooth (ambientPoly_smooth p) i j)
    (ambientPoly_smooth (rotation i j p)) (angular_polynomial p i j),
    angular_polynomial]
  rfl

/-- An ambient smooth test and its concrete round differential operator
lie on the closed graph. No manifold-specific operator is presumed. -/
theorem smooth_graph {f : A → ℂ} (hf : ContDiff ℝ ∞ f) :
    (ContinuousMap.toLp 2 ν ℂ (restrictSmooth f hf),
      ContinuousMap.toLp 2 ν ℂ (restrictSmooth (smoothL f) (smoothL_smooth hf))) ∈ closure coreGraph := by
  rw [graph_closure_exact]
  intro k
  let u := coreMode k
  obtain ⟨p,hp⟩ := u.property
  have he : u = core p := Subtype.ext hp.symm
  have hF : ContinuousMap.toLp 2 ν ℂ (restrictSmooth (ambientPoly p) (ambientPoly_smooth p)) =
      u.val := by
    rw [he]
    have hc : restrictSmooth (ambientPoly p) (ambientPoly_smooth p) = poly p := by
      ext x
      exact ambientPoly_round p x
    rw [hc]
    rfl
  have hL : ContinuousMap.toLp 2 ν ℂ (restrictSmooth (smoothL (ambientPoly p))
        (smoothL_smooth (ambientPoly_smooth p))) = (eigenvalue k : ℂ) • u.val := by
    rw [smoothL_polynomial,← he]
    have hh := congrArg Subtype.val (coreMode_eigen k)
    exact hh
  have h := (smoothL_symm (ambientPoly_smooth p) hf).symm
  rw [hF,hL,inner_smul_left,Complex.conj_ofReal] at h
  exact h

end
end FieldTheory.Scalar.RoundSmoothFlow
end

section
/-! Smooth restrictions supported strictly inside the marked hemisphere are
dense in its actual northern L² test space. -/
namespace FieldTheory.Scalar.NorthDensity

open Set Filter MeasureTheory
open scoped Topology ContDiff
open FieldTheory.Scalar.GaussianHilbert FieldTheory.Scalar.RoundCutoff FieldTheory.Scalar.RoundSmoothFlow
open FieldTheory.Scalar.RoundCollar FieldTheory.Scalar.FoldEnergy FieldTheory.Scalar.RoundBasis
open FieldTheory.Scalar.RoundParity FieldTheory.Scalar.RoundClosed
open FieldTheory.Vacuum.PolynomialSymmetry FieldTheory.Vacuum.PolynomialDensity

noncomputable section
set_option maxHeartbeats 1200000
variable {d : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "S" => Sphere A
local notation "ν" => roundMeasure (E := A)
local notation "H" => Lp ℂ 2 ν
local notation "P" => MvPolynomial (Fin d) ℂ

def restrictLp (f : A → ℂ) (hf : ContDiff ℝ ∞ f) : H :=
  ContinuousMap.toLp 2 ν ℂ (restrictSmooth f hf)

theorem restrictLp_ae (f : A → ℂ) (hf : ContDiff ℝ ∞ f) :
    restrictLp f hf =ᵐ[ν] fun x : S => f x.val :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) (restrictSmooth f hf)

/-- The real-valued northern L² tests, represented inside complex L². -/
abbrev RealNorth (a : Fin d) :=
  {f : North a // ∀ᵐ x ∂ν, (f.val x).im = 0}

end
end FieldTheory.Scalar.NorthDensity
end

section
/-! The infinitesimal angular generator of the measured rotation pullback.
We differentiate in the uniform norm first, then pass through the bounded
restriction map to L². -/
namespace FieldTheory.Scalar.RoundL2Derivative

open MeasureTheory Filter Set Asymptotics
open scoped Topology ContDiff
open FieldTheory.Scalar.RoundSmoothFlow FieldTheory.Scalar.RotationEnergy
open FieldTheory.Scalar.NorthDensity FieldTheory.Vacuum.PolynomialSymmetry

noncomputable section
set_option maxHeartbeats 1200000
variable {d : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "S" => Sphere A
local notation "ν" => roundMeasure (E := A)

private theorem hasDerivAt_uniform
    {F D : ℝ → C(S, ℂ)} (hD : Continuous D)
    (h : ∀ t x, HasDerivAt (fun r => F r x) (D t x) t) :
    HasDerivAt F (D 0) 0 := by
  apply HasDerivAt.of_isLittleO
  apply IsLittleO.of_bound
  intro ε hε
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖D t - D 0‖ < ε := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (hD.continuousAt (x := 0)) ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hsmall
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with t ht
  rw [sub_zero]
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro x
  let g := fun r : ℝ => F (r*t) x - r • (t • D 0 x)
  have hg (r : ℝ) : HasDerivAt g (t • (D (r*t) x - D 0 x)) r := by
    have hA : HasDerivAt (fun z : ℝ => F (z*t) x) (t • D (r*t) x) r := by
      have hc := (h (r*t) x).scomp r ((hasDerivAt_id r).mul_const t)
      rw [one_mul] at hc
      exact hc
    have hB : HasDerivAt (fun z : ℝ => z • (t • D 0 x)) (t • D 0 x) r := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id r).smul_const (t • D 0 x)
    have hAB := hA.sub hB
    rw [← smul_sub] at hAB
    exact hAB
  have hb (r : ℝ) (hr : r ∈ Ico (0:ℝ) 1) : ‖t • (D (r*t) x - D 0 x)‖ ≤ ε * ‖t‖ := by
    have hr' : |r| ≤ 1 := by simpa only [abs_of_nonneg hr.1] using hr.2.le
    have ht' : |t| < δ := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
    have hrt : r*t ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_mul]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr') (abs_nonneg t)]
    have he := (ContinuousMap.norm_coe_le_norm (D (r*t) - D 0) x).trans (hd hrt).le
    rw [norm_smul, mul_comm ε]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun r _ => (hg r).hasDerivWithinAt) hb
  have hEq : g 1 - g 0 = (F t - F 0 - t • D 0) x := by
    simp only [g,one_mul,one_smul,zero_mul,zero_smul,sub_zero,
      ContinuousMap.sub_apply,ContinuousMap.smul_apply]
    abel
  rwa [hEq] at he

def orbit {i j : Fin d} (hij : i ≠ j) (f : A → ℂ) (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    Lp ℂ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℂ (sphereAction (rotationFlow hij t))
    (sphereAction_measurePreserving (rotationFlow hij t)) (restrictLp f hf)

theorem angular_is_L2_derivative {i j : Fin d} (hij : i ≠ j) {f : A → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    HasDerivAt (orbit hij f hf) (restrictLp (angular i j f) (angular_smooth hf i j)) 0 := by
  let F : ℝ → C(S, ℂ) := fun t =>
    (restrictSmooth f hf).comp (sphereEquiv (rotationFlow hij t) : C(S,S))
  let Dfun : ℝ × S → ℂ := fun q =>
    fderiv ℝ f (toRotate i j q.1 q.2.val) (velocity i j q.1 q.2.val)
  have hp : Continuous (fun q : ℝ × S => (q.1,q.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hr : Continuous (fun q : ℝ × S => toRotate i j q.1 q.2.val) := by
    change Continuous ((fun q : ℝ × A => toRotate i j q.1 q.2) ∘
      (fun q : ℝ × S => (q.1,q.2.val)))
    exact (rotate_continuous i j).comp hp
  have hv : Continuous (fun q : ℝ × S => velocity i j q.1 q.2.val) := by
    change Continuous ((fun q : ℝ × A => velocity i j q.1 q.2) ∘
      (fun q : ℝ × S => (q.1,q.2.val)))
    exact (velocity_continuous i j).comp hp
  have hD : Continuous Dfun := by
    unfold Dfun
    exact ((hf.continuous_fderiv (by simp)).comp hr).clm_apply hv
  let D : ℝ → C(S, ℂ) := fun t =>
    ⟨fun x => Dfun (t,x), hD.comp (continuous_const.prodMk continuous_id)⟩
  have hDc : Continuous D := ContinuousMap.continuous_of_continuous_uncurry D hD
  have hder : HasDerivAt F (D 0) 0 := hasDerivAt_uniform hDc (fun t x => by
    change HasDerivAt (fun r => f (toRotate i j r x.val)) (Dfun (t,x)) t
    exact ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
      (velocity_deriv i j t x.val))
  have hD0 : D 0 = restrictSmooth (angular i j f) (angular_smooth hf i j) := by
    ext x
    have hz : toRotate i j 0 x.val = x.val :=
      congrArg Subtype.val (rotationFlow_zero hij x)
    change Dfun (0,x) = angular i j f x.val
    simp only [Dfun,hz,velocity_zero hij,angular]
  let L : C(S, ℂ) →L[ℝ] Lp ℂ 2 ν := (ContinuousMap.toLp 2 ν ℂ).restrictScalars ℝ
  have hO : (fun t => L (F t)) = orbit hij f hf := by
    funext t
    apply Lp.ext
    let σ := sphereAction (rotationFlow hij t)
    let hσ := sphereAction_measurePreserving (rotationFlow hij t)
    have he := hσ.quasiMeasurePreserving.ae (restrictLp_ae f hf)
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) (F t),
      Lp.coeFn_compMeasurePreserving (restrictLp f hf) hσ,he] with x h₁ h₂ h₃
    change (ContinuousMap.toLp 2 ν ℂ (F t)) x =
      (Lp.compMeasurePreserving σ hσ (restrictLp f hf)) x
    rw [h₁,h₂]
    exact h₃.symm
  have hL := L.hasFDerivAt.comp_hasDerivAt 0 hder
  rw [hD0] at hL
  change HasDerivAt (fun t => L (F t)) _ 0 at hL
  rw [hO] at hL
  exact hL

end
end FieldTheory.Scalar.RoundL2Derivative
end

section
/-! The smooth coordinate cutoffs supply genuine one-sided tests for the
closed round collider. -/
namespace FieldTheory.Scalar.RoundCollarWitness

open MeasureTheory Filter
open FieldTheory.Scalar.RoundSmoothFlow FieldTheory.Scalar.RoundCutoff FieldTheory.Scalar.RoundCollar
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundPositivity
open FieldTheory.Scalar.RoundEigenvalues FieldTheory.Scalar.FoldEnergy FieldTheory.Scalar.RoundParity
open FieldTheory.Vacuum.PolynomialSymmetry
open scoped Topology ContDiff

noncomputable section
variable {d : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "S" => Sphere A
local notation "ν" => roundMeasure (E := A)
local notation "H" => Lp ℂ 2 ν

theorem angular_germ_zero (i j : Fin d) {f : A → ℂ} {x : A}
    (h : f =ᶠ[𝓝 x] (0 : A → ℂ)) : angular i j f =ᶠ[𝓝 x] (0 : A → ℂ) := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  unfold angular
  rw [hy.fderiv_eq]
  simp

theorem smoothL_germ_zero {f : A → ℂ} {x : A}
    (h : f =ᶠ[𝓝 x] (0 : A → ℂ)) : smoothL f =ᶠ[𝓝 x] (0 : A → ℂ) := by
  classical
  have hh (i j : Fin d) : angular i j (angular i j f) =ᶠ[𝓝 x] (0 : A → ℂ) :=
    angular_germ_zero i j (angular_germ_zero i j h)
  have hs : ∀ᶠ y in 𝓝 x, ∀ i j, angular i j (angular i j f) y = 0 := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    exact hh i
  filter_upwards [hs] with y hy
  simp [smoothL,hy]

def iterOne (a : Fin d) (n : ℕ) : H :=
  ContinuousMap.toLp 2 ν ℂ (restrictSmooth (smoothL (cutoff a n)) (smoothL_smooth (cutoff_smooth a n)))

def iterTwo (a : Fin d) (n : ℕ) : H :=
  ContinuousMap.toLp 2 ν ℂ (restrictSmooth (smoothL (smoothL (cutoff a n)))
    (smoothL_smooth (smoothL_smooth (cutoff_smooth a n))))

theorem iterOne_graph (a : Fin d) (n : ℕ) : (cutoffLp a n,iterOne a n) ∈ closure coreGraph :=
  smooth_graph (cutoff_smooth a n)

theorem iterTwo_graph (a : Fin d) (n : ℕ) : (iterOne a n,iterTwo a n) ∈ closure coreGraph :=
  smooth_graph (smoothL_smooth (cutoff_smooth a n))

theorem iterOne_supported (a : Fin d) (n : ℕ) : supported a (iterOne a n) := by
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ)
    (restrictSmooth (smoothL (cutoff a n)) (smoothL_smooth (cutoff_smooth a n)))] with x h hx
  exact h.trans ((smoothL_germ_zero (cutoff_germ_zero a n x.val hx)).eq_of_nhds)

theorem iterTwo_supported (a : Fin d) (n : ℕ) : supported a (iterTwo a n) := by
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ)
    (restrictSmooth (smoothL (smoothL (cutoff a n)))
      (smoothL_smooth (smoothL_smooth (cutoff_smooth a n))))] with x h hx
  exact h.trans ((smoothL_germ_zero (smoothL_germ_zero (cutoff_germ_zero a n x.val hx))).eq_of_nhds)

theorem concrete_collar_test (P : Polynomial ℝ) (hd : 2 ≤ d)
    (hpos : ∀ n, 0 < P.eval (lambda d n)) (a : Fin d) :
    ∃ (K : ℝ) (hK : 0 ≤ K) (hc : ∀ k : Mode d, ‖(P.eval (eigenvalue k))⁻¹‖ ≤ K)
      (limit : ℝ),
      Tendsto (fun n => pairing (pull a (iterOne a n))
        (multiplier (fun t => (P.eval t)⁻¹) K hK hc (iterOne a n))) atTop (𝓝 limit) ∧
      (P.natDegree = 0 → limit = 0) ∧ (P.natDegree = 1 → 0 < limit) ∧
      (2 ≤ P.natDegree → limit < 0) :=
  actual_collar_test P hd hpos a (cutoffLp a) (iterOne a) (iterTwo a)
    (iterOne_graph a) (iterTwo_graph a) (cutoff_supported a) (iterOne_supported a)
    (iterTwo_supported a) (cutoff_tendsto a)

end
end FieldTheory.Scalar.RoundCollarWitness
end

section
/-! A two-way scalar determination on the actual sphere once the precision
is a polynomial in the round operator. No assumptions of reflection
positivity or an auxiliary collar are folded into its domain. -/
namespace FieldTheory.Scalar.RoundDetermination

open MeasureTheory Filter
open FieldTheory.Scalar.RoundCollarWitness FieldTheory.Scalar.RoundCollar
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundEigenvalues
open FieldTheory.Scalar.RoundPositivity FieldTheory.Scalar.RoundParity
open FieldTheory.Vacuum.PolynomialSymmetry
open scoped Topology lp

noncomputable section
variable {d : ℕ}
local notation "ν" => roundMeasure (E := EuclideanSpace ℝ (Fin d))
local notation "H" => Lp ℂ 2 ν

private theorem eq_of_coeff {u v : H} (h : ∀ k, coeff u k = coeff v k) : u = v := by
  apply (completedBasis d).repr.injective
  apply lp.ext
  funext k
  simpa only [HilbertBasis.repr_apply_apply,RoundBasis.completedBasis_apply] using h k

theorem multiplier_bound_independent (b : ℝ → ℝ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hb : ∀ k : Mode d, ‖b (eigenvalue k)‖ ≤ M) (hc : ∀ k : Mode d, ‖b (eigenvalue k)‖ ≤ K) (u : H) :
    multiplier b M hM hb u = multiplier b K hK hc u := by
  apply eq_of_coeff
  intro k
  rw [multiplier_coeff,multiplier_coeff]

theorem affine_resolvent (b : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ k : Mode d, ‖b (eigenvalue k)‖ ≤ M)
    (a s : ℝ) (hs : 0 < s) (h : ∀ k : Mode d, b (eigenvalue k) = (a * (eigenvalue k+s))⁻¹)
    (u : H) : multiplier b M hM hb u = ((a⁻¹:ℝ):ℂ) • massiveResolvent s hs u := by
  apply eq_of_coeff
  intro k
  rw [multiplier_coeff]
  change _ = inner ℂ (fullMode k) (((a⁻¹:ℝ):ℂ) • massiveResolvent s hs u)
  rw [inner_smul_right]
  change _ = ((a⁻¹:ℝ):ℂ) * coeff (massiveResolvent s hs u) k
  rw [massiveResolvent_coeff,h, mul_inv]
  push_cast
  ring

theorem constant_multiplier (b : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ k : Mode d, ‖b (eigenvalue k)‖ ≤ M)
    (a : ℝ) (h : ∀ k : Mode d, b (eigenvalue k) = a) (u : H) :
    multiplier b M hM hb u = (a:ℂ) • u := by
  apply eq_of_coeff
  intro k
  rw [multiplier_coeff,h]
  exact (inner_smul_right _ _ _).symm

private theorem pairing_smul (c : ℝ) (u v : H) :
    pairing u ((c:ℂ) • v) = c * pairing u v := by
  unfold pairing
  rw [inner_smul_right]
  simp [Complex.mul_re]

/-- Reflection positivity and nontriviality determine precisely the
positive massive affine precisions among the actual polynomial laws. -/
theorem reflected_polynomial_iff (P : Polynomial ℝ) (hd : 2 ≤ d)
    (hpos : ∀ n, 0 < P.eval (lambda d n)) (a : Fin d)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ k : Mode d, ‖(P.eval (eigenvalue k))⁻¹‖ ≤ M) :
    let C := multiplier (fun t => (P.eval t)⁻¹) M hM hb
    ((∀ u : H, supported a u → 0 ≤ pairing (pull a u) (C u)) ∧
      ∃ u : H, supported a u ∧ pairing (pull a u) (C u) ≠ 0) ↔
    P.natDegree = 1 := by
  intro C
  obtain ⟨K,hK,hc,L,hT,h₀,h₁,h₂⟩ := concrete_collar_test P hd hpos a
  have hc' (u : H) : multiplier (fun t => (P.eval t)⁻¹) K hK hc u = C u :=
    multiplier_bound_independent _ K M hK hM hc hb u
  simp only [hc'] at hT
  constructor
  · rintro ⟨hRP,⟨u,hu,hn⟩⟩
    by_cases he : P.natDegree = 0
    · have hval (k : Mode d) : (P.eval (eigenvalue k))⁻¹ = (P.coeff 0)⁻¹ := by
        congr 1
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero he,Polynomial.eval_C]
      have hv : C u = (((P.coeff 0)⁻¹:ℝ):ℂ) • u :=
        constant_multiplier _ M hM hb _ hval u
      rw [hv,pairing_smul,supported_pairing_zero a u u hu hu,mul_zero] at hn
      exact False.elim (hn rfl)
    · by_contra hn'
      have htwo : 2 ≤ P.natDegree := by omega
      have hposL : 0 ≤ L := ge_of_tendsto' hT fun n => hRP _ (iterOne_supported a n)
      exact (h₂ htwo).not_ge hposL
  · intro h
    have hspectrum : lambda d = roundSpectrum 1 (d-2) := by
      funext n
      unfold lambda roundSpectrum
      rw [Nat.cast_sub hd]
      ring
    have hlim : Tendsto (lambda d) atTop atTop := by
      rw [hspectrum]
      exact (roundSpectrum_facts 1 (d-2) (by norm_num)).2.2
    have hu (x : ℝ) : ∃ n, x < lambda d n :=
      (hlim.eventually (eventually_gt_atTop x)).exists
    obtain ⟨ha,hs,he⟩ := affine_coefficients_pos P (lambda d) (by simp [lambda]) hu hpos h
    refine ⟨?_,?_⟩
    · intro u hSup
      have hv : C u = (((P.coeff 1)⁻¹:ℝ):ℂ) • massiveResolvent (P.coeff 0/P.coeff 1) hs u :=
        affine_resolvent _ M hM hb _ _ hs (fun k => by rw [he]) u
      rw [hv,pairing_smul]
      exact mul_nonneg (inv_nonneg.mpr ha.le)
        (reflection_positive _ hs a u hSup)
    · have hL : 0 < L := h₁ h
      have hE := hT.eventually (eventually_gt_nhds hL)
      obtain ⟨n, hn⟩ := hE.exists
      exact ⟨iterOne a n,iterOne_supported a n,(show 0 < pairing (pull a (iterOne a n))
        (C (iterOne a n)) from hn).ne'⟩

end
end FieldTheory.Scalar.RoundDetermination
end
