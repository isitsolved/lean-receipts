import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic
import Physics.Frame.Pairing
import Physics.Scalar.Orthogonal
import Physics.Scalar.Smooth

section
/-! Reflection of the infinitesimal rotation generators. -/
namespace FieldTheory.Scalar.ReflectedAdjoint

open MeasureTheory Filter Set
open FieldTheory.Scalar.NorthDensity FieldTheory.Scalar.RoundSmoothFlow FieldTheory.Scalar.RoundOrthogonal
open FieldTheory.Scalar.RoundParity FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RotationEnergy
open FieldTheory.Scalar.ReflectedCasimir FieldTheory.Vacuum.PolynomialSymmetry
open scoped Topology ContDiff InnerProductSpace

noncomputable section
variable {d : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "ν" => roundMeasure (E := A)
local notation "H" => Lp ℂ 2 ν
local notation "e" => EuclideanSpace.equiv (Fin d) ℝ

/-- Product of the sign reversals on the two axes of the generator. -/
def eps (a i j : Fin d) : ℝ := (if i = a then -1 else 1) * (if j = a then -1 else 1)

private theorem plane_mirror (a i j : Fin d) (x : A) :
    mirrorLin a (FieldTheory.Scalar.PolynomialSpectrum.plane i j x) =
    eps a i j • FieldTheory.Scalar.PolynomialSpectrum.plane i j (mirrorLin a x) := by
  apply (e).injective
  funext r
  rw [(e).map_smul,Pi.smul_apply,mirrorLin_coord]
  simp only [rawFlip,FieldTheory.Scalar.PolynomialSpectrum.plane_coordinates,mirrorLin_coord,eps,smul_eq_mul]
  split_ifs <;> simp_all

theorem angular_mirror (a i j : Fin d) (f : A → ℂ) (hf : ContDiff ℝ ∞ f) :
    angular i j (f ∘ mirror a) = fun x => eps a i j • angular i j f (mirror a x) := by
  funext x
  unfold angular
  let M := (mirrorLin a).toContinuousLinearMap
  change (fderiv ℝ (f ∘ M) x) _ = eps a i j • (fderiv ℝ f (M x)) _
  rw [fderiv_comp x (f := M) (g := f) (hf.differentiable (by simp) (M x)) M.differentiableAt,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
  change (fderiv ℝ f (M x)) (mirrorLin a (FieldTheory.Scalar.PolynomialSpectrum.plane i j x)) = _
  rw [plane_mirror,map_smul]
  rfl

private theorem restrictLp_smul_real (r : ℝ) (f : A → ℂ) (hf : ContDiff ℝ ∞ f) :
    restrictLp (fun x => r • f x) ((contDiff_const (c := r)).smul hf) = (r:ℂ) • restrictLp f hf := by
  unfold restrictLp
  rw [← map_smul]
  rfl

/-- Exact covariance infinitesimal identity after both ambient orbit
derivatives have been constructed in the measured norm. -/
private theorem infinitesimal_covariance {i j : Fin d} (hij : i ≠ j)
    (s : ℝ) (hs : 0 < s) (f g : A → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (D : ∀ (h : A → ℂ) (hh : ContDiff ℝ ∞ h),
      HasDerivAt (fun t => unitaryPull (rotationFlow hij t) (restrictLp h hh))
        (restrictLp (angular i j h) (angular_smooth hh i j)) 0) :
    inner ℂ (restrictLp (angular i j f) (angular_smooth hf i j)) (massiveResolvent s hs (restrictLp g hg)) =
    -inner ℂ (restrictLp f hf) (massiveResolvent s hs (restrictLp (angular i j g) (angular_smooth hg i j))) := by
  let C := massiveResolvent (d := d) s hs
  let U := fun t => unitaryPull (rotationFlow hij t)
  have hcov (t : ℝ) : inner ℂ (U t (restrictLp f hf)) (C (U t (restrictLp g hg))) =
      inner ℂ (restrictLp f hf) (C (restrictLp g hg)) := by
    rw [← orthogonal_commutes_resolvent]
    exact (U t).inner_map_map _ _
  have hf' := D f hf
  have hg' := (C.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (D g hg)
  have hh := HasDerivAt.inner ℂ hf' hg'
  have hconst := funext hcov
  change HasDerivAt (fun t => inner ℂ (U t (restrictLp f hf)) (C (U t (restrictLp g hg)))) _ 0 at hh
  rw [hconst] at hh
  have hz := hh.unique (hasDerivAt_const _ _)
  have h0 (h : A → ℂ) (hs' : ContDiff ℝ ∞ h) : U 0 (restrictLp h hs') = restrictLp h hs' := by
    rw [unitaryPull_restrict]
    unfold restrictLp
    congr 1
    ext x
    exact congrArg (fun q : Sphere A => h q.val) (rotationFlow_zero hij x)
  change inner ℂ (U 0 (restrictLp f hf)) (C (restrictLp (angular i j g) (angular_smooth hg i j))) +
    inner ℂ (restrictLp (angular i j f) (angular_smooth hf i j)) (C (U 0 (restrictLp g hg))) = 0 at hz
  rw [h0,h0] at hz
  exact eq_neg_of_add_eq_zero_right hz

private theorem pull_eq_unitary (a : Fin d) (v : H) :
    pull a v = unitaryPull (mirror a) v := rfl

private theorem eps_sq (a i j : Fin d) : eps a i j * eps a i j = 1 := by
  unfold eps
  split_ifs <;> norm_num

private theorem angular_ii_zero (i : Fin d) (f : A → ℂ) :
    angular i i f = 0 := by
  funext x
  have h : FieldTheory.Scalar.PolynomialSpectrum.plane i i x = 0 := by
    apply (e).injective
    funext a
    rw [FieldTheory.Scalar.PolynomialSpectrum.plane_coordinates,sub_self,map_zero,Pi.zero_apply]
  simp [angular,h]

private theorem reflected_adjoint_from_derivative (a i j : Fin d) (s : ℝ) (hs : 0 < s)
    (f g : Test a)
    (D : ∀ (hij : i ≠ j) (h : A → ℂ) (hh : ContDiff ℝ ∞ h),
      HasDerivAt (fun t => unitaryPull (rotationFlow hij t) (restrictLp h hh))
        (restrictLp (angular i j h) (angular_smooth hh i j)) 0) :
    B s hs (angularTest i j f) g = -(eps a i j:ℂ) * B s hs f (angularTest i j g) := by
  by_cases hij : i = j
  · subst j
    have hz (h : Test a) : angularTest i i h = 0 := Subtype.ext (angular_ii_zero i h.val)
    simp only [hz]
    have h0 : embed (0 : Test a) = 0 := by
      change ContinuousMap.toLp 2 ν ℂ (0 : C(Sphere A,ℂ)) = _
      simp
    simp [B,h0]
  · let F := f.val ∘ mirror a
    have hF : ContDiff ℝ ∞ F := f.property.1.comp (mirror a).contDiff
    have hG := g.property.1
    have HH := infinitesimal_covariance hij s hs F g.val hF hG (D hij)
    have hang := angular_mirror a i j f.val f.property.1
    have heq :
        restrictLp (angular i j F) (angular_smooth hF i j) =
        (eps a i j : ℂ) • pull a (embed (angularTest i j f)) := by
      calc
        _ = restrictLp (fun x => eps a i j • (angular i j f.val ∘ mirror a) x)
            ((contDiff_const (c := eps a i j)).smul
              ((angular_smooth f.property.1 i j).comp (mirror a).contDiff)) := by
          unfold restrictLp
          congr 1
          ext x
          exact congrFun hang x.val
        _ = _ := by
          rw [restrictLp_smul_real (eps a i j) (angular i j f.val ∘ mirror a)
            ((angular_smooth f.property.1 i j).comp (mirror a).contDiff),pull_eq_unitary]
          exact congrArg ((eps a i j:ℂ) • ·)
            (unitaryPull_restrict (mirror a) (angular i j f.val) (angular_smooth f.property.1 i j)).symm
    have hleft : restrictLp F hF = pull a (embed f) := by
      rw [pull_eq_unitary]
      exact (unitaryPull_restrict (mirror a) _ _).symm
    rw [heq,hleft,inner_smul_left,Complex.conj_ofReal] at HH
    change (eps a i j : ℂ) * B s hs (angularTest i j f) g = -B s hs f (angularTest i j g) at HH
    have he : (eps a i j : ℂ) * (eps a i j : ℂ) = 1 := by exact_mod_cast eps_sq a i j
    linear_combination (eps a i j:ℂ) * HH - (B s hs (angularTest i j f) g) * he

/-- Coordinates of the complex infinitesimal field. For a skew matrix
each ordered pair occurs twice, giving the factor one half. -/
def action {a : Fin d} (Z : Matrix (Fin d) (Fin d) ℂ) (f : Test a) : Test a :=
  ∑ i, ∑ j, (Z j i / 2) • angularTest i j f

/-- The same reflection and entrywise conjugation as in the manuscript. -/
def twist (a : Fin d) (Z : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => (eps a i j:ℂ) * star (Z i j)

private def restrictLinear (a : Fin d) : Test a →ₗ[ℂ] H where
  toFun := embed
  map_add' f g := by
    unfold embed restrictLp
    rw [← map_add]
    congr 1
  map_smul' c f := by
    unfold embed restrictLp
    rw [← map_smul]
    congr 1

private theorem B_smul_right {a : Fin d} (s : ℝ) (hs : 0 < s) (c : ℂ) (f g : Test a) :
    B s hs f (c • g) = c * B s hs f g := by
  unfold B
  change inner ℂ (pull a (restrictLinear a f))
    (massiveResolvent s hs (restrictLinear a (c • g))) = _
  rw [map_smul,map_smul,inner_smul_right]
  rfl

private theorem B_sum_right {a : Fin d} {ι : Type*} (s : ℝ) (hs : 0 < s)
    (f : Test a) (u : Finset ι) (g : ι → Test a) :
    B s hs f (∑ i ∈ u, g i) = ∑ i ∈ u, B s hs f (g i) := by
  unfold B
  change inner ℂ (pull a (restrictLinear a f))
    (massiveResolvent s hs (restrictLinear a (∑ i ∈ u, g i))) = _
  rw [map_sum,map_sum,inner_sum]
  rfl

private theorem B_smul_left {a : Fin d} (s : ℝ) (hs : 0 < s) (c : ℂ) (f g : Test a) :
    B s hs (c • f) g = star c * B s hs f g := by
  rw [← B_hermitian s hs g, B_smul_right]
  change (starRingEnd ℂ) (c * B s hs g f) = _
  rw [map_mul]
  change star c * star (B s hs g f) = _
  rw [B_hermitian]

private theorem B_sum_left {a : Fin d} {ι : Type*} (s : ℝ) (hs : 0 < s)
    (g : Test a) (u : Finset ι) (f : ι → Test a) :
    B s hs (∑ i ∈ u, f i) g = ∑ i ∈ u, B s hs (f i) g := by
  rw [← B_hermitian s hs g, B_sum_right]
  change (starRingEnd ℂ) (∑ i ∈ u, B s hs g (f i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => B_hermitian s hs g (f i)

/-- The reflected adjoint of a genuine plane generator follows from
orthogonal covariance of the measured resolvent. -/
theorem reflected_adjoint (a i j : Fin d) (s : ℝ) (hs : 0 < s) (f g : Test a) :
    B s hs (angularTest i j f) g = -(eps a i j:ℂ) * B s hs f (angularTest i j g) :=
  reflected_adjoint_from_derivative a i j s hs f g
    (fun hij _h hh => RoundL2Derivative.angular_is_L2_derivative hij hh)

/-- Complex linear combinations apply the same twisted real form,
including conjugation of every generator coefficient. -/
theorem reflected_matrix_adjoint (a : Fin d) (Z : Matrix (Fin d) (Fin d) ℂ)
    (s : ℝ) (hs : 0 < s) (f g : Test a) :
    B s hs (action Z f) g = -B s hs f (action (twist a Z) g) := by
  unfold action
  simp only [B_sum_left,B_sum_right,B_smul_left,B_smul_right,reflected_adjoint]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change ((starRingEnd ℂ) (Z j i / 2)) * (-(eps a i j:ℂ) * B s hs f (angularTest i j g)) =
    -((eps a j i:ℂ) * (starRingEnd ℂ) (Z j i) / 2 * B s hs f (angularTest i j g))
  have h : eps a i j = eps a j i := by unfold eps; ring
  rw [h,map_div₀,map_ofNat]
  ring

/-- The actual reflected radical is stable on the northern infinitesimal
domain. No global orthogonal action on that domain is used. -/
theorem matrix_preserves_radical (a : Fin d) (Z : Matrix (Fin d) (Fin d) ℂ)
    (s : ℝ) (hs : 0 < s) {f : Test a} (hf : f ∈ radical a s hs) :
    action Z f ∈ radical a s hs := by
  intro g
  rw [← B_hermitian s hs (action Z f) g,reflected_matrix_adjoint]
  change ∀ h, B s hs h f = 0 at hf
  rw [← B_hermitian s hs (action (twist a Z) g) f,hf,star_zero,neg_zero,star_zero]

/-- Angular differentiation is complex-linear on the invariant test module. -/
def angularLinear (a i j : Fin d) : Test a →ₗ[ℂ] Test a where
  toFun := angularTest i j
  map_add' f g := by
    apply Subtype.ext
    funext x
    change angular i j (f.val + g.val) x = angular i j f.val x + angular i j g.val x
    unfold angular
    rw [fderiv_add (f.property.1.differentiable (by simp) x)
      (g.property.1.differentiable (by simp) x),add_apply]
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change angular i j (c • f.val) x = c • angular i j f.val x
    unfold angular
    rw [fderiv_const_smul (f.property.1.differentiable (by simp) x) c,smul_apply]

def actionLinear (a : Fin d) (Z : Matrix (Fin d) (Fin d) ℂ) : Test a →ₗ[ℂ] Test a :=
  ∑ i, ∑ j, (Z j i / 2) • angularLinear a i j

@[simp] theorem actionLinear_apply (a : Fin d) (Z : Matrix (Fin d) (Fin d) ℂ) (f : Test a) :
    actionLinear a Z f = action Z f := by
  simp only [actionLinear,action,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

/-- Actual descended complex-linear operator on the scalar radical quotient. -/
def quotientAction (a : Fin d) (Z : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) (hs : 0 < s) :
    (Test a ⧸ radical a s hs) →ₗ[ℂ] (Test a ⧸ radical a s hs) :=
  (radical a s hs).mapQ (radical a s hs) (actionLinear a Z)
    (fun _ hf => by
      change actionLinear a Z _ ∈ radical a s hs
      rw [actionLinear_apply]
      exact matrix_preserves_radical a Z s hs hf)

theorem quotientAction_apply (a : Fin d) (Z : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) (hs : 0 < s)
    (f : Test a) : quotientAction a Z s hs ((radical a s hs).mkQ f) =
      (radical a s hs).mkQ (action Z f) := by
  unfold quotientAction
  simp only [Submodule.mkQ_apply,Submodule.mapQ_apply,actionLinear_apply]

end
end FieldTheory.Scalar.ReflectedAdjoint
end

section
/-! The infinitesimal action is identified with the labelled matrix
bracket on actual smooth tests, then descends to the reflected quotient. -/
namespace FieldTheory.Scalar.ReflectedLieAction

open FieldTheory.Scalar.ReflectedCasimir FieldTheory.Scalar.ReflectedAdjoint
open scoped ContDiff InnerProductSpace
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing
variable {d : ℕ}
local notation "I" => Fin d
local notation "A" => EuclideanSpace ℝ I
local notation "M" => Matrix I I ℂ
local notation "e" => EuclideanSpace.equiv I ℝ

def basisDir (i : I) : A := EuclideanSpace.single i 1
def coord (i : I) : A →L[ℝ] ℝ := PiLp.proj 2 (fun _ : I => ℝ) i

private theorem basis_coord (i j : I) : coord i (basisDir j) = if i=j then 1 else 0 :=
  PiLp.single_apply 2 ℝ j 1 i

def derivCoord (i : I) (f : A → ℂ) (x : A) : ℂ := fderiv ℝ f x (basisDir i)

private theorem derivCoord_smooth (i : I) {f : A → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (derivCoord i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

def coeff (Z : M) (j : I) (x : A) : ℂ := ∑ i, Z j i * (coord i x : ℂ)

private def coeffCLM (Z : M) (j : I) : A →L[ℝ] ℂ :=
  ∑ i : I, Z j i • (Complex.ofRealCLM.comp (coord i))

private theorem coeff_eq (Z : M) (j : I) : coeff Z j = coeffCLM Z j := by
  funext x
  simp only [coeff,coeffCLM,sum_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply]

private theorem coeff_smooth (Z : M) (j : I) : ContDiff ℝ ∞ (coeff Z j) := by
  rw [coeff_eq]
  exact (coeffCLM Z j).contDiff

private theorem derivCoord_coeff (Z : M) (j k : I) (x : A) :
    derivCoord k (coeff Z j) x = Z j k := by
  unfold derivCoord
  rw [coeff_eq,ContinuousLinearMap.fderiv]
  simp only [coeffCLM,sum_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,basis_coord]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [hik]
  · simp

def differential (Z : M) (f : A → ℂ) (x : A) : ℂ := ∑ j, coeff Z j x * derivCoord j f x

private theorem derivCoord_of_mul (k : I) {f g : A → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : A) :
    derivCoord k (f*g) x = f x * derivCoord k g x + g x * derivCoord k f x := by
  unfold derivCoord
  rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem derivCoord_differential (Z : M) (k : I) (f : A → ℂ) (hf : ContDiff ℝ ∞ f) (x : A) :
    derivCoord k (differential Z f) x =
      (∑ j, Z j k * derivCoord j f x) + (∑ j, coeff Z j x * derivCoord k (derivCoord j f) x) := by
  have hsum (j : I) (_ : j ∈ (Finset.univ : Finset I)) :
      DifferentiableAt ℝ (fun y => coeff Z j y * derivCoord j f y) x :=
    ((coeff_smooth Z j).mul (derivCoord_smooth j hf)).differentiable (by simp) x
  unfold derivCoord
  rw [show differential Z f = (fun y => ∑ j, coeff Z j y * derivCoord j f y) from rfl,
    fderiv_fun_sum hsum,sum_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change derivCoord k (coeff Z j * derivCoord j f) x = Z j k * derivCoord j f x + coeff Z j x * derivCoord k (derivCoord j f) x
  rw [derivCoord_of_mul k (coeff_smooth Z j) (derivCoord_smooth j hf),derivCoord_coeff]
  ring

private theorem derivCoord_derivCoord_comm (i j : I) (f : A → ℂ) (hf : ContDiff ℝ ∞ f) (x : A) :
    derivCoord i (derivCoord j f) x = derivCoord j (derivCoord i f) x := by
  have h := (hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiable (by simp) x
  have he (a b : I) : derivCoord a (derivCoord b f) x =
      fderiv ℝ (fderiv ℝ f) x (basisDir a) (basisDir b) := by
    unfold derivCoord
    rw [fderiv_clm_apply h (differentiableAt_const (c := basisDir b)),fderiv_fun_const]
    simp
  rw [he,he]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private theorem coeff_mul (Z W : M) (j : I) (x : A) :
    coeff (Z*W) j x = ∑ k, Z j k * coeff W k x := by
  unfold coeff
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

private theorem derivative_row (Z W : M) (f : A → ℂ) (x : A) :
    (∑ k, coeff Z k x * ∑ j, W j k * derivCoord j f x) = differential (W*Z) f x := by
  simp only [differential,coeff_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem hessian_row (Z W : M) (f : A → ℂ) (hf : ContDiff ℝ ∞ f) (x : A) :
    (∑ k, coeff Z k x * ∑ j, coeff W j x * derivCoord k (derivCoord j f) x) =
    (∑ k, coeff W k x * ∑ j, coeff Z j x * derivCoord k (derivCoord j f) x) := by
  simp only [Finset.mul_sum]
  calc
    _ = (∑ j, ∑ k, coeff Z k x * (coeff W j x * derivCoord k (derivCoord j f) x)) :=
      Finset.sum_comm (f := fun k j => coeff Z k x * (coeff W j x * derivCoord k (derivCoord j f) x))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [derivCoord_derivCoord_comm j i f hf x]
      ring

/-- The Hessian terms cancel by symmetry. The order of the remaining
matrix multiplication is reversed because these operators pull back tests. -/
theorem differential_bracket (Z W : M) (f : A → ℂ) (hf : ContDiff ℝ ∞ f) :
    differential Z (differential W f) - differential W (differential Z f) =
      differential (W*Z-Z*W) f := by
  funext x
  change (∑ k, coeff Z k x * derivCoord k (differential W f) x) -
    (∑ k, coeff W k x * derivCoord k (differential Z f) x) = _
  simp_rw [derivCoord_differential _ _ _ hf, mul_add,Finset.sum_add_distrib,
    derivative_row,hessian_row Z W f hf x]
  rw [add_sub_add_right_eq_sub]
  simp only [differential,coeff,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

private theorem plane_coordinate_vector (i j : I) (x : A) :
    FieldTheory.Scalar.PolynomialSpectrum.plane i j x = coord i x • basisDir j - coord j x • basisDir i := by
  apply (e).injective
  funext k
  rw [FieldTheory.Scalar.PolynomialSpectrum.plane_coordinates,map_sub,Pi.sub_apply,
    map_smul,map_smul,Pi.smul_apply,Pi.smul_apply]
  change _ = coord i x * coord k (basisDir j) - coord j x * coord k (basisDir i)
  rw [basis_coord,basis_coord]
  change (if k=j then coord i x else 0) - (if k=i then coord j x else 0) = _
  split_ifs <;> simp

private theorem angular_in_coordinates (i j : I) (f : A → ℂ) (x : A) :
    FieldTheory.Scalar.RoundSmoothFlow.angular i j f x =
    (coord i x : ℂ) * derivCoord j f x - (coord j x : ℂ) * derivCoord i f x := by
  unfold FieldTheory.Scalar.RoundSmoothFlow.angular derivCoord
  rw [plane_coordinate_vector,map_sub,map_smul,map_smul]
  rfl

abbrev Alg (d : ℕ) := ↥(LieAlgebra.Orthogonal.so (Fin d) ℂ)

theorem action_eq_differential {a : I} (Z : Alg d) (f : Test a) :
    (action Z.val f).val = differential Z.val f.val := by
  funext x
  have hsk (i j : I) : Z.val i j = -Z.val j i :=
    congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so I ℂ Z.val).mp Z.property) j) i
  unfold action
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (∑ i, ∑ j, Z.val j i / 2 * FieldTheory.Scalar.RoundSmoothFlow.angular i j f.val x) = _
  simp only [angular_in_coordinates,mul_sub,Finset.sum_sub_distrib]
  have hfirst : (∑ i, ∑ j, Z.val j i / 2 * ((coord i x : ℂ) * derivCoord j f.val x)) =
      differential Z.val f.val x / 2 := by
    simp only [differential,coeff,Finset.sum_mul,Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hsecond : (∑ i, ∑ j, Z.val j i / 2 * ((coord j x : ℂ) * derivCoord i f.val x)) =
      -(differential Z.val f.val x / 2) := by
    rw [← hfirst,Finset.sum_comm (f := fun i j =>
      Z.val j i / 2 * ((coord j x : ℂ) * derivCoord i f.val x))]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsk i j]; ring
  rw [hfirst,hsecond]
  ring

theorem action_bracket {a : I} (Z W : Alg d) (f : Test a) :
    action Z.val (action W.val f) - action W.val (action Z.val f) =
      action (⁅W,Z⁆ : Alg d).val f := by
  apply Subtype.ext
  change (action Z.val (action W.val f)).val - (action W.val (action Z.val f)).val =
    (action (⁅W,Z⁆ : Alg d).val f).val
  simp only [action_eq_differential]
  exact differential_bracket Z.val W.val f.val f.property.1

private theorem action_add {a : I} (Z W : M) (f : Test a) :
    action (Z+W) f = action Z f + action W f := by
  unfold action
  simp only [Matrix.add_apply,add_div,add_smul,Finset.sum_add_distrib]

private theorem action_smul {a : I} (c : ℂ) (Z : M) (f : Test a) :
    action (c • Z) f = c • action Z f := by
  unfold action
  simp only [Matrix.smul_apply,smul_eq_mul,mul_div_assoc,mul_smul,Finset.smul_sum]

/-- The negative infinitesimal pullback is a Lie algebra representation
for the usual matrix bracket. -/
def representation (a : I) (s : ℝ) (hs : 0 < s) :
    Alg d →ₗ⁅ℂ⁆ Module.End ℂ (Test a ⧸ radical a s hs) where
  toFun Z := -quotientAction a Z.val s hs
  map_add' Z W := by
    apply LinearMap.ext
    intro q
    obtain ⟨f,rfl⟩ := (radical a s hs).mkQ_surjective q
    simp only [LinearMap.neg_apply,LinearMap.add_apply,quotientAction_apply]
    change -(radical a s hs).mkQ (action (Z.val+W.val) f) =
      -(radical a s hs).mkQ (action Z.val f) + -(radical a s hs).mkQ (action W.val f)
    rw [action_add,map_add,neg_add]
  map_smul' c Z := by
    apply LinearMap.ext
    intro q
    obtain ⟨f,rfl⟩ := (radical a s hs).mkQ_surjective q
    simp only [LinearMap.neg_apply,LinearMap.smul_apply,quotientAction_apply,RingHom.id_apply]
    change -(radical a s hs).mkQ (action (c • Z.val) f) = c • -(radical a s hs).mkQ (action Z.val f)
    rw [action_smul,map_smul,smul_neg]
  map_lie' := by
    intro Z W
    apply LinearMap.ext
    intro q
    obtain ⟨f,rfl⟩ := (radical a s hs).mkQ_surjective q
    change -(quotientAction a (⁅Z,W⁆ : Alg d).val s hs ((radical a s hs).mkQ f)) =
      (-quotientAction a Z.val s hs) ((-quotientAction a W.val s hs) ((radical a s hs).mkQ f)) -
      (-quotientAction a W.val s hs) ((-quotientAction a Z.val s hs) ((radical a s hs).mkQ f))
    simp only [LinearMap.neg_apply,map_neg,neg_neg,quotientAction_apply]
    rw [← map_sub,action_bracket,← map_neg]
    congr 1
    rw [← lie_skew W Z]
    change -action ((⁅Z,W⁆ : Alg d).val) f = action (-((⁅Z,W⁆ : Alg d).val)) f
    rw [← neg_one_smul ℂ ((⁅Z,W⁆ : Alg d).val),action_smul]
    exact (neg_one_smul ℂ _).symm

/-- The skew matrix in the ordered two-plane. -/
def planeAxis (i j : I) : Alg d :=
  ⟨Matrix.single j i 1 - Matrix.single i j 1,
    (LieAlgebra.Orthogonal.mem_so I ℂ _).mpr
      (by simp only [Matrix.transpose_sub,Matrix.transpose_single,neg_sub])⟩

private theorem coeff_single (i j k : I) (x : A) :
    coeff (Matrix.single i j 1 : M) k x = if k=i then (coord j x:ℂ) else 0 := by
  unfold coeff
  rw [Finset.sum_eq_single j]
  · by_cases h : k = i
    · subst k; simp
    · simp [h,Ne.symm h]
  · intro b _ h
    simp [Ne.symm h]
  · simp

theorem planeAxis_action {a : I} (i j : I) (f : Test a) :
    action (planeAxis i j).val f = angularTest i j f := by
  apply Subtype.ext
  rw [action_eq_differential]
  funext x
  change differential (Matrix.single j i 1 - Matrix.single i j 1) f.val x =
    FieldTheory.Scalar.RoundSmoothFlow.angular i j f.val x
  rw [angular_in_coordinates]
  have h (P Q : M) (k : I) : coeff (P-Q) k x = coeff P k x - coeff Q k x := by
    simp only [coeff,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
  simp only [differential,h,coeff_single,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- The nonzero measured angular generator gives a concrete witness
that the descended Lie representation is not the zero map. -/
theorem representation_nonzero (a : I) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) :
    representation a s hs ≠ 0 := by
  obtain ⟨i,j,f,hf⟩ := angular_quotient_nonzero a hd s hs
  intro he
  have hz := congrArg (fun T => T (planeAxis i j) ((radical a s hs).mkQ f)) he
  change -(quotientAction a (planeAxis i j).val s hs ((radical a s hs).mkQ f)) = 0 at hz
  rw [quotientAction_apply,planeAxis_action,neg_eq_zero] at hz
  exact hf hz

end
end FieldTheory.Scalar.ReflectedLieAction
end

section
/-! Simplicity of the labelled five-dimensional rotation algebra can be
checked on coordinate two-planes. Squared adjoints give the coordinate
projections, so no classification of simple Lie algebras is needed. -/
namespace FieldTheory.Scalar.RotationSimple

open Matrix LieAlgebra
noncomputable section
abbrev I := Fin 5
abbrev Alg := ↥(LieAlgebra.Orthogonal.so I ℂ)
abbrev Mat := Matrix I I ℂ

def unit (a b : I) : Mat := Matrix.single a b 1
def J (a b : I) : Mat := unit a b - unit b a

def axis (a b : I) : Alg := ⟨J a b, (Orthogonal.mem_so I ℂ _).mpr (by
  simp only [J,unit,Matrix.transpose_sub,Matrix.transpose_single,neg_sub])⟩

theorem axis_flip (a b : I) : axis b a = -axis a b := by
  apply Subtype.ext
  change J b a = -J a b
  simp only [J, neg_sub]

@[simp] theorem axis_same (a : I) : axis a a = 0 := by
  apply Subtype.ext
  change J a a = 0
  simp [J]

private theorem unit_mul (a b c d : I) : unit a b * unit c d =
    if b = c then unit a d else 0 := by
  by_cases h : b = c
  · subst c
    simp [unit, Matrix.single_mul_single_same]
  · simp [unit, h]

private theorem axes_bracket (a b c d : I) :
    ⁅axis a b,axis c d⁆ =
      (if b = c then axis a d else 0) -
      (if b = d then axis a c else 0) -
      (if a = c then axis b d else 0) +
      (if a = d then axis b c else 0) := by
  apply Subtype.ext
  change J a b * J c d - J c d * J a b =
    (((if b = c then axis a d else 0) -
      (if b = d then axis a c else 0) -
      (if a = c then axis b d else 0) +
      (if a = d then axis b c else 0) : Alg):Mat)
  have hc (P : Prop) [Decidable P] (i j : I) :
      (((if P then axis i j else 0) : Alg) : Mat) = if P then J i j else 0 := by
    split <;> rfl
  push_cast
  simp only [hc,J,sub_mul,mul_sub,unit_mul, show c=b ↔ b=c from eq_comm,
    show c=a ↔ a=c from eq_comm, show d=b ↔ b=d from eq_comm,
    show d=a ↔ a=d from eq_comm]
  split_ifs <;> abel

def cuts (p q : I × I) : Bool :=
  ((q.1 == p.1) || (q.1 == p.2)) != ((q.2 == p.1) || (q.2 == p.2))

def keep (p : I × I) : Module.End ℂ Alg :=
  1 + (LieAlgebra.ad ℂ Alg (axis p.1 p.2))^2

theorem keep_value (p : I × I) (x : Alg) :
    keep p x = x + ⁅axis p.1 p.2,⁅axis p.1 p.2,x⁆⁆ := by
  simp [keep,pow_two, LieAlgebra.ad_apply, Module.End.mul_apply]

set_option maxHeartbeats 4000000 in
theorem keep_axis (a b c d : I) (hab : a < b) (hcd : c < d) :
    keep (a,b) (axis c d) = if cuts (a,b) (c,d) then 0 else axis c d := by
  simp only [keep_value]
  rw [axes_bracket]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [cuts, axes_bracket, Fin.lt_def] at * <;>
    (rw [add_eq_zero_iff_eq_neg]; exact axis_flip _ _)

def disjointPairs (a b : I) : List (I × I) :=
  ((List.finRange 5).flatMap fun c => (List.finRange 5).map fun d => (c,d)).filter
    (fun p => decide (p.1 < p.2 ∧ p.1 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ a ∧ p.2 ≠ b))

private theorem disjointPairs_sorted (a b : I) (p : I × I) (hp : p ∈ disjointPairs a b) :
    p.1 < p.2 := by
  have h := (List.mem_filter.mp hp).2
  exact (of_decide_eq_true h).1

private theorem isolate_axis (a b c d : I) (hab : a < b) (hcd : c < d) :
    (disjointPairs a b).any (fun p => cuts p (c,d)) = !(decide (a = c ∧ b = d)) := by
  revert a b c d
  decide

def applyKeeps (P : List (I × I)) (x : Alg) : Alg :=
  P.foldr (fun p y => keep p y) x

theorem keep_mem (N : LieIdeal ℂ Alg) (p : I × I) (x : Alg) (hx : x ∈ N) :
    keep p x ∈ N := by
  rw [keep_value]
  exact N.add_mem hx (N.lie_mem (N.lie_mem hx))

theorem applyKeeps_mem (N : LieIdeal ℂ Alg) (P : List (I × I)) (x : Alg) (hx : x ∈ N) :
    applyKeeps P x ∈ N := by
  induction P with
  | nil => exact hx
  | cons p P ih =>
    change keep p (applyKeeps P x) ∈ N
    exact keep_mem N p _ ih

private theorem applyKeeps_axis (P : List (I × I))
    (hs : ∀ p ∈ P, p.1 < p.2) (c d : I) (hcd : c < d) :
    applyKeeps P (axis c d) = if P.any (fun p => cuts p (c,d)) then 0 else axis c d := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    change keep p (applyKeeps P (axis c d)) = _
    have h₀ := hs p (List.mem_cons_self ..)
    rw [ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))]
    rcases hp : cuts p (c,d) <;> rcases hP : P.any (fun p => cuts p (c,d)) <;>
      simp [hp,hP,keep_axis p.1 p.2 c d h₀ hcd]

def projector (P : List (I × I)) : Module.End ℂ Alg :=
  P.foldr (fun p f => (keep p).comp f) LinearMap.id

theorem projector_apply (P : List (I × I)) (x : Alg) :
    projector P x = applyKeeps P x := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    change keep p (projector P x) = keep p (applyKeeps P x)
    rw [ih]

private theorem skew_entry (X : Alg) (i j : I) : X.val j i = -X.val i j :=
  congrFun (congrFun ((Orthogonal.mem_so I ℂ X.val).mp X.property) i) j

private theorem diag_zero (X : Alg) (i : I) : X.val i i = 0 :=
  (add_self_eq_zero.mp (by linear_combination skew_entry X i i))

private def coefficient (X : Alg) (a b : I) : ℂ :=
  if a < b then X.val a b else 0

set_option backward.isDefEq.respectTransparency false in
private theorem expand (X : Alg) : ∑ a, ∑ b, coefficient X a b • axis a b = X := by
  apply Subtype.ext
  ext i j
  change (∑ a, ∑ b, coefficient X a b * (unit a b i j - unit b a i j)) = X.val i j
  simp only [mul_sub, Finset.sum_sub_distrib, unit, Matrix.single_apply, mul_ite, mul_one, mul_zero]
  have h₁ (a : I) : (∑ b, if a = i ∧ b = j then coefficient X a b else 0) =
      if a = i then coefficient X a j else 0 := by
    by_cases h : a = i <;> simp [h]
  have h₂ (a : I) : (∑ b, if b = i ∧ a = j then coefficient X a b else 0) =
      if a = j then coefficient X a i else 0 := by
    by_cases h : a = j <;> simp [h]
  change (∑ a : I, ∑ b : I, if a = i ∧ b = j then coefficient X a b else 0) -
    (∑ a : I, ∑ b : I, if b = i ∧ a = j then coefficient X a b else 0) = X.val i j
  simp_rw [h₁,h₂]
  rw [Finset.sum_ite_eq',Finset.sum_ite_eq']
  simp only [Finset.mem_univ,ite_true,coefficient]
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,not_lt_of_ge h.le]
  · simp [diag_zero]
  · simp [h,not_lt_of_ge h.le,skew_entry X i j]

private theorem project_plane (X : Alg) (a b : I) (hab : a < b) :
    projector (disjointPairs a b) X = X.val a b • axis a b := by
  let P := projector (disjointPairs a b)
  change P X = _
  conv_lhs => rw [← expand X]
  simp only [map_sum,map_smul]
  have ht (c d : I) :
      coefficient X c d • P (axis c d) =
        if a = c ∧ b = d then X.val a b • axis a b else 0 := by
    by_cases hcd : c < d
    · change coefficient X c d • projector (disjointPairs a b) (axis c d) = _
      rw [projector_apply,applyKeeps_axis _ (disjointPairs_sorted a b) c d hcd,
        isolate_axis a b c d hab hcd]
      by_cases h : a = c ∧ b = d
      · obtain ⟨rfl,rfl⟩ := h
        simp [coefficient,hab]
      · simp [h]
    · have h : ¬(a = c ∧ b = d) := by rintro ⟨rfl,rfl⟩; contradiction
      simp [coefficient,hcd,h]
  simp only [ht]
  have he (c : I) : (∑ d, if a = c ∧ b = d then X.val a b • axis a b else 0) =
      if a = c then X.val a b • axis a b else 0 := by
    by_cases h : a = c <;> simp [h]
  simp only [he,Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem nonzero_coordinate (X : Alg) (hX : X ≠ 0) :
    ∃ a b : I, a < b ∧ X.val a b ≠ 0 := by
  by_contra! h
  have hz (a b : I) : coefficient X a b = 0 := by
    by_cases hh : a < b
    · simp [coefficient,hh,h a b hh]
    · simp [coefficient,hh]
  exact hX (by simpa [hz] using (expand X).symm)

private theorem one_plane_spans_ideal (N : LieIdeal ℂ Alg)
    (a b : I) (hab : a ≠ b) (h : axis a b ∈ N) : N = ⊤ := by
  have all (i : I) : axis a i ∈ N := by
    by_cases hia : i = a
    · subst i; simpa only [axis_same] using N.zero_mem
    by_cases hib : i = b
    · rwa [hib]
    have hv : ⁅axis b i,axis a b⁆ ∈ N := N.lie_mem h
    have hb : ⁅axis b i,axis a b⁆ = -axis a i := by
      rw [axes_bracket]
      simp only [hia, hib, hab.symm, ite_false, ite_true, sub_zero]
      rw [axis_flip, zero_add]
    rw [hb] at hv
    exact neg_mem_iff.mp hv
  have hall (i j : I) : axis i j ∈ N := by
    by_cases hi : i = a
    · subst i; exact all j
    by_cases hj : j = a
    · subst j; rw [axis_flip]; exact N.neg_mem (all i)
    have hbr : ⁅axis i a,axis a j⁆ = axis i j := by
      rw [axes_bracket]
      by_cases hij : i = j <;> simp [hi,hj,Ne.symm hj,hij]
    rw [← hbr]
    exact N.lie_mem (all j)
  apply top_unique
  intro X _
  rw [← expand X]
  exact N.sum_mem (fun i _ => N.sum_mem (fun j _ => N.smul_mem _ (hall i j)))

theorem ideals_are_trivial (N : LieIdeal ℂ Alg) : N = ⊥ ∨ N = ⊤ := by
  by_cases h : N = ⊥
  · exact Or.inl h
  · right
    let _ : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot (N := N)).2 h
    obtain ⟨X,hX⟩ := exists_ne (0 : N)
    have hn : (X : Alg) ≠ 0 := fun e => hX (Subtype.ext e)
    obtain ⟨a,b,hab,hc⟩ := nonzero_coordinate X hn
    have hp : projector (disjointPairs a b) X ∈ N := by
      rw [projector_apply]
      exact applyKeeps_mem N _ _ X.property
    rw [project_plane X a b hab] at hp
    have hJ := N.smul_mem ((X : Alg).val a b)⁻¹ hp
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hJ
    exact one_plane_spans_ideal N a b hab.ne hJ

theorem rotation_simple : LieAlgebra.IsSimple ℂ Alg := by
  refine ⟨ideals_are_trivial, ?_⟩
  intro h
  have hzero := trivial_lie_zero Alg Alg (axis 0 1) (axis 1 2)
  have hbr : ⁅axis 0 1,axis 1 2⁆ = axis 0 2 := by
    rw [axes_bracket]
    norm_num
  rw [hbr] at hzero
  have hh := congrArg (fun X : Alg => X.val 0 2) hzero
  norm_num [axis, J, unit, Matrix.single_apply] at hh

end
end FieldTheory.Scalar.RotationSimple
end

section
/-! Faithfulness and the exact fixed-point real form of the reflected
scalar rotation representation. -/
namespace FieldTheory.Scalar.ReflectedFixedPoints

open FieldTheory.Scalar.ReflectedCasimir FieldTheory.Scalar.ReflectedAdjoint FieldTheory.Scalar.ReflectedLieAction
open FieldTheory.Scalar.NorthDensity FieldTheory.Scalar.RoundParity FieldTheory.Scalar.RoundClosed
open MeasureTheory FieldTheory.Vacuum.PolynomialSymmetry
open scoped InnerProductSpace
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing
variable {d : ℕ}
local notation "I" => Fin d

/-- The actual labelled representation is faithful: its Lie kernel is
not the whole algebra, and the five-axis simplicity proof excludes any
other nonzero Lie ideal. -/
theorem faithful (a : Fin 5) (s : ℝ) (hs : 0 < s) :
    Function.Injective (representation a s hs) := by
  let D := representation a s hs
  apply (LieHom.ker_eq_bot (f := D)).1
  rcases RotationSimple.rotation_simple.1 D.ker with hb | ht
  · exact hb
  · exfalso
    apply representation_nonzero a (by decide) s hs
    apply LieHom.ext
    intro z
    exact (LieHom.mem_ker (f := D)).1 (by rw [ht]; simp)

def twistAlg (a : I) (Z : Alg d) : Alg d :=
  ⟨twist a Z.val, (LieAlgebra.Orthogonal.mem_so I ℂ _).mpr (by
    ext i j
    have h := congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so I ℂ Z.val).mp Z.property) i) j
    change Z.val j i = -Z.val i j at h
    have he : eps a i j = eps a j i := by unfold eps; ring
    change (eps a j i : ℂ) * star (Z.val j i) = -((eps a i j : ℂ) * star (Z.val i j))
    rw [h,he,star_neg,mul_neg])⟩

private theorem B_sub_right {a : I} (s : ℝ) (hs : 0 < s) (f g h : Test a) :
    B s hs f (g-h) = B s hs f g - B s hs f h := by
  have embed_sub : embed (g - h) = embed g - embed h := by
    unfold embed restrictLp
    rw [← map_sub]
    congr 1
  unfold B
  rw [embed_sub,map_sub,inner_sub_right]

/-- At five axes, the skew operators are precisely the fixed matrices,
on the same positive-collar test domain as the reflected scalar law. -/
theorem skew_iff_fixed (a : Fin 5) (s : ℝ) (hs : 0 < s) (Z : Alg 5) :
    (∀ f g : Test a, B s hs (action Z.val f) g = -B s hs f (action Z.val g)) ↔ twistAlg a Z = Z := by
  constructor
  · intro h
    apply faithful a s hs
    apply LinearMap.ext
    intro q
    obtain ⟨g,rfl⟩ := (radical a s hs).mkQ_surjective q
    change -(quotientAction a (twistAlg a Z).val s hs ((radical a s hs).mkQ g)) =
      -(quotientAction a Z.val s hs ((radical a s hs).mkQ g))
    rw [quotientAction_apply,quotientAction_apply]
    apply congrArg Neg.neg
    rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    intro f
    rw [B_sub_right]
    apply sub_eq_zero.mpr
    change B s hs f (action (twist a Z.val) g) = B s hs f (action Z.val g)
    exact neg_injective ((reflected_matrix_adjoint a Z.val s hs f g).symm.trans (h f g))
  · intro hz f g
    have he : twist a Z.val = Z.val := congrArg Subtype.val hz
    simpa only [he] using reflected_matrix_adjoint a Z.val s hs f g

/-- The concrete signed matrix chart is the one with a single negative
axis, not merely an abstract isomorphic real Lie algebra. -/
theorem skew_iff_signed (a : Fin 5) (s : ℝ) (hs : 0 < s) (Z : Alg 5) :
    (∀ f g : Test a, B s hs (action Z.val f) g = -B s hs f (action Z.val g)) ↔
    ∃! A : Fin 5 → Fin 5 → ℝ,
      (∀ i j, Z.val i j = FieldTheory.RealForm.wickEntry (decide (i=a)) (decide (j=a)) (A i j)) ∧
      ∀ i j, FieldTheory.RealForm.sign (decide (i=a)) * A i j + FieldTheory.RealForm.sign (decide (j=a)) * A j i = 0 := by
  rw [skew_iff_fixed,← FieldTheory.RealForm.fixed_skew_iff_signed (fun i : Fin 5 => decide (i=a)) Z.val]
  have hs (i j : Fin 5) : Z.val i j + Z.val j i = 0 := by
    have h := congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so (Fin 5) ℂ Z.val).mp Z.property) i) j
    change Z.val j i = -Z.val i j at h
    rw [h,add_neg_cancel]
  have ht (i j : Fin 5) : twist a Z.val i j =
      if decide (i=a) = decide (j=a) then star (Z.val i j) else -star (Z.val i j) := by
    by_cases hi : i=a <;> by_cases hj : j=a <;> simp [twist,eps,hi,hj]
  constructor
  · intro h i j
    refine ⟨hs i j,?_⟩
    rw [← ht]
    exact congrArg (fun W : Alg 5 => W.val i j) h
  · intro h
    apply Subtype.ext
    ext i j
    change twist a Z.val i j = Z.val i j
    rw [ht]
    exact (h i j).2

end
end FieldTheory.Scalar.ReflectedFixedPoints
end
