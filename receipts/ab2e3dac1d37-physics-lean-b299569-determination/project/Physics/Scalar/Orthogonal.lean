import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic
import Physics.Scalar.Smooth

section
/-! Measured scalar form on smooth northern tests. Infinitesimal rotations
preserve support; their Casimir is detected by the reflected form. -/
namespace FieldTheory.Scalar.ReflectedCasimir

open MeasureTheory Filter Set
open FieldTheory.Scalar.FoldEnergy FieldTheory.Scalar.RotationEnergy
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundParity FieldTheory.Scalar.RoundCollar
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundSmoothFlow FieldTheory.Scalar.RoundCollarWitness
open FieldTheory.Scalar.RoundCutoff FieldTheory.Scalar.RoundPositivity
open FieldTheory.Scalar.NorthDensity FieldTheory.Vacuum.PolynomialSymmetry
open scoped Topology ContDiff InnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "S" => Sphere A
local notation "ν" => roundMeasure (E := A)
local notation "H" => Lp ℂ 2 ν

/-- The test vanishes on an ambient open collar of the equator and on the south. -/
def Test (a : Fin d) : Submodule ℂ (A → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x, mark a x < ε → f x = 0}
  zero_mem' := ⟨contDiff_const,1,zero_lt_one,fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,ε,hε,hf'⟩ ⟨hg,δ,hδ,hg'⟩
    refine ⟨hf.add hg,min ε δ,lt_min hε hδ,fun x hx => ?_⟩
    change f x + g x = 0
    rw [hf' x (hx.trans_le (min_le_left _ _)),hg' x (hx.trans_le (min_le_right _ _)),add_zero]
  smul_mem' := by
    rintro t f ⟨hf,ε,hε,hf'⟩
    refine ⟨contDiff_const.mul hf,ε,hε,fun x hx => ?_⟩
    change t * f x = 0
    rw [hf' x hx,mul_zero]

private theorem test_germ_zero {a : Fin d} (f : Test a) {ε : ℝ}
    (h : ∀ x : A, mark a x < ε → f.val x = 0) {x : A} (hx : mark a x < ε) :
    f.val =ᶠ[𝓝 x] (0 : A → ℂ) := by
  have ho : IsOpen {y : A | mark a y < ε} := isOpen_lt (mark a).continuous continuous_const
  filter_upwards [ho.mem_nhds hx] with y hy
  exact h y hy

def angularTest {a : Fin d} (i j : Fin d) (f : Test a) : Test a := by
  refine ⟨angular i j f.val,angular_smooth f.property.1 i j,?_⟩
  obtain ⟨ε,hε,hf⟩ := f.property.2
  exact ⟨ε,hε,fun x hx => (angular_germ_zero i j (test_germ_zero f hf hx)).eq_of_nhds⟩

def casimir {a : Fin d} (f : Test a) : Test a := by
  refine ⟨smoothL f.val,smoothL_smooth f.property.1,?_⟩
  obtain ⟨ε,hε,hf⟩ := f.property.2
  exact ⟨ε,hε,fun x hx => (smoothL_germ_zero (test_germ_zero f hf hx)).eq_of_nhds⟩

def embed {a : Fin d} (f : Test a) : H := restrictLp f.val f.property.1

theorem embed_supported {a : Fin d} (f : Test a) : supported a (embed f) := by
  obtain ⟨ε,hε,hf⟩ := f.property.2
  filter_upwards [restrictLp_ae f.val f.property.1] with x hx hx'
  exact hx.trans (hf x.val (hx'.trans_lt hε))

theorem casimir_graph {a : Fin d} (f : Test a) :
    (embed f, embed (casimir f)) ∈ closure coreGraph :=
  smooth_graph f.property.1

def cutoffTest (a : Fin d) (k : ℕ) : Test a :=
  ⟨cutoff a k,cutoff_smooth a k,1/((k:ℝ)+1),by positivity,fun x hx =>
    cutoff_zero_on_guard a k (by
      simpa only [mul_comm] using (lt_div_iff₀ (show (0:ℝ)<(k:ℝ)+1 by positivity)).mp hx)⟩

/-- Actual complex reflected pairing, at unit amplitude. -/
def B {a : Fin d} (s : ℝ) (hs : 0 < s) (f g : Test a) : ℂ :=
  inner ℂ (pull a (embed f)) (massiveResolvent s hs (embed g))

private theorem opposite_pair_complex (a : Fin d) (f g : H)
    (hf : supported a f) (hg : supported a g) :
    inner ℂ (pull a f) g = 0 := by
  rw [L2.inner_def]
  have mp := (sphereAction_measurePreserving (mirror a)).quasiMeasurePreserving
  have h : (fun x : S => inner ℂ (pull a f x) (g x)) =ᵐ[ν] (fun _ : S => 0) := by
    filter_upwards [pull_ae a f,mp.ae hf,hg] with x hx ht hy
    by_cases hm : mark a x.val ≤ 0
    · simp [hy hm]
    · rw [hx,Function.comp_apply,ht (by rw [coord_mirror]; linarith)]
      simp
  rw [integral_congr_ae h,integral_zero]

private theorem graph_complex_symm {u v w z : H}
    (h₁ : (u,v) ∈ closure coreGraph) (h₂ : (w,z) ∈ closure coreGraph) :
    inner ℂ u z = inner ℂ v w := by
  have hc : IsClosed {p : (H × H) × (H × H) |
      inner ℂ p.1.1 p.2.2 = inner ℂ p.1.2 p.2.1} :=
    isClosed_eq (continuous_fst.fst.inner continuous_snd.snd)
      (continuous_fst.snd.inner continuous_snd.fst)
  have hh : ((u,v),(w,z)) ∈ closure (coreGraph (d := d) ×ˢ coreGraph) := by
    rw [closure_prod_eq]
    exact ⟨h₁,h₂⟩
  apply closure_minimal ?_ hc hh
  rintro ⟨_,_⟩ ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
  exact (roundL_symmetric x y).symm

/-- Every complex reflected northern test pairing sees the Casimir as minus mass squared. -/
theorem casimir_left_pair {a : Fin d} (s : ℝ) (hs : 0 < s) (f g : Test a) :
    B s hs (casimir f) g = -(s:ℂ) * B s hs f g := by
  have hp := pull_preserves_graph a (casimir_graph f)
  have hr := (massiveResolvent_iff s hs (embed g) (massiveResolvent s hs (embed g))).2 rfl
  have h := graph_complex_symm hp hr
  have hz := opposite_pair_complex a (embed f) (embed g) (embed_supported f) (embed_supported g)
  simpa only [B,inner_sub_right,inner_smul_right,hz,zero_sub,neg_mul] using h.symm

/-- A genuine smooth positive-north probe detects the Casimir. -/
theorem casimir_detected (a : Fin d) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) :
    ∃ f : Test a, B s hs (casimir f) f ≠ 0 := by
  let P : Polynomial ℝ := Polynomial.X + Polynomial.C s
  have hP (n : ℕ) : 0 < P.eval (FieldTheory.Scalar.RoundEigenvalues.lambda d n) := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hn : 0 ≤ FieldTheory.Scalar.RoundEigenvalues.lambda d n := by
      unfold FieldTheory.Scalar.RoundEigenvalues.lambda
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  obtain ⟨K,hK,hb,l,hT,_,hl,_⟩ := concrete_collar_test P hd hP a
  obtain ⟨n, hn⟩ := (hT.eventually (eventually_gt_nhds (hl (by simp [P])))).exists
  have hm : multiplier (fun t => (P.eval t)⁻¹) K hK hb (iterOne a n) =
      massiveResolvent s hs (iterOne a n) := by
    rw [FieldTheory.Scalar.RoundDetermination.affine_resolvent _ K hK hb 1 s hs (fun k => by simp [P])]
    simp
  change 0 < pairing (pull a (iterOne a n))
    (multiplier (fun t => (P.eval t)⁻¹) K hK hb (iterOne a n)) at hn
  rw [hm] at hn
  let f := casimir (cutoffTest a n)
  refine ⟨f,?_⟩
  change 0 < (B s hs f f).re at hn
  rw [casimir_left_pair]
  exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hs.ne')) fun h => by simp [h] at hn

private theorem resolvent_symm (s : ℝ) (hs : 0 < s) (f g : H) :
    inner ℂ (massiveResolvent s hs f) g = inner ℂ f (massiveResolvent s hs g) := by
  have hf := (massiveResolvent_iff s hs f (massiveResolvent s hs f)).2 rfl
  have hg := (massiveResolvent_iff s hs g (massiveResolvent s hs g)).2 rfl
  have h := graph_complex_symm hf hg
  simp only [inner_sub_right,inner_sub_left,inner_smul_right,inner_smul_left,Complex.conj_ofReal] at h
  linear_combination h

private theorem pull_inner (a : Fin d) (f g : H) :
    inner ℂ (pull a f) g = inner ℂ f (pull a g) := by
  let T : H →ₗᵢ[ℂ] H := { (pull a).toLinearMap with
    norm_map' := fun u => Lp.norm_compMeasurePreserving u
      (sphereAction_measurePreserving (mirror a)) }
  have h := T.inner_map_map f (pull a g)
  change inner ℂ (pull a f) (pull a (pull a g)) = _ at h
  rwa [pull_twice] at h

theorem B_hermitian {a : Fin d} (s : ℝ) (hs : 0 < s) (f g : Test a) :
    star (B s hs f g) = B s hs g f := by
  unfold B
  change (starRingEnd ℂ) (inner ℂ _ _) = _
  rw [inner_conj_symm,resolvent_symm, ← pull_commutes_resolvent,← pull_inner]

theorem casimir_right_pair {a : Fin d} (s : ℝ) (hs : 0 < s) (f g : Test a) :
    B s hs f (casimir g) = -(s:ℂ) * B s hs f g := by
  rw [← B_hermitian s hs (casimir g) f, casimir_left_pair]
  change (starRingEnd ℂ) (-(s:ℂ) * B s hs g f) = _
  rw [map_mul,map_neg,Complex.conj_ofReal]
  change -(s:ℂ) * star (B s hs g f) = _
  rw [B_hermitian]

private theorem restrict_add {a : Fin d} (f g : Test a) : embed (f+g) = embed f + embed g := by
  change ContinuousMap.toLp 2 ν ℂ (restrictSmooth _ _) =
    ContinuousMap.toLp 2 ν ℂ (restrictSmooth _ _) + ContinuousMap.toLp 2 ν ℂ (restrictSmooth _ _)
  rw [← map_add]
  congr 1

private theorem restrict_smul {a : Fin d} (c : ℂ) (f : Test a) : embed (c•f) = c • embed f := by
  change ContinuousMap.toLp 2 ν ℂ (restrictSmooth _ _) =
    c • ContinuousMap.toLp 2 ν ℂ (restrictSmooth _ _)
  rw [← map_smul]
  congr 1

private theorem restrict_zero {a : Fin d} : embed (0 : Test a) = 0 := by
  change ContinuousMap.toLp 2 ν ℂ (restrictSmooth _ _) = _
  rw [← map_zero (ContinuousMap.toLp 2 ν ℂ)]
  congr 1

/-- The actual radical is the intersection of all right pairing kernels. -/
def radical (a : Fin d) (s : ℝ) (hs : 0 < s) : Submodule ℂ (Test a) where
  carrier := {f | ∀ g : Test a, B s hs g f = 0}
  zero_mem' g := by simp [B,restrict_zero]
  add_mem' := by
    intro f g hf hg q
    change B s hs q (f+g) = 0
    unfold B
    rw [restrict_add,map_add,inner_add_right,← B,← B,hf q,hg q,add_zero]
  smul_mem' := by
    intro c f hf q
    change B s hs q (c•f) = 0
    unfold B
    rw [restrict_smul,map_smul,inner_smul_right,← B,hf q,mul_zero]

theorem casimir_quotient_nonzero (a : Fin d) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) :
    ∃ f : Test a, (radical a s hs).mkQ (casimir f) ≠ 0 := by
  obtain ⟨f,hf⟩ := casimir_detected a hd s hs
  refine ⟨f,?_⟩
  intro hzero
  have hz := (Submodule.Quotient.mk_eq_zero (p := radical a s hs)).mp hzero
  have h : B s hs f (casimir f) = 0 := hz f
  apply hf
  rw [← B_hermitian s hs f (casimir f), h, star_zero]

theorem casimir_sum {a : Fin d} (f : Test a) :
    casimir f = (-1/2 : ℂ) • ∑ i, ∑ j, angularTest i j (angularTest i j f) := by
  apply Subtype.ext
  funext x
  change smoothL f.val x = _
  simp only [smoothL,Submodule.coe_smul_of_tower,Submodule.coe_sum,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  rfl

/-- At least one actual plane generator has nonzero image in the reflected
quotient. This is the precise nontriviality input for a simplicity proof. -/
theorem angular_quotient_nonzero (a : Fin d) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) :
    ∃ (i j : Fin d) (f : Test a), (radical a s hs).mkQ (angularTest i j f) ≠ 0 := by
  by_contra! h
  obtain ⟨f,hf⟩ := casimir_quotient_nonzero a hd s hs
  apply hf
  simp only [casimir_sum,map_smul,map_sum,h,Finset.sum_const_zero,smul_zero]

end
end FieldTheory.Scalar.ReflectedCasimir
end

section
/-! Transport from one actual pole to the whole smooth round sphere.
Orientation-preserving transitivity is proved with two reflections. -/

namespace FieldTheory.Scalar.SmoothTransport

open scoped Manifold ContDiff InnerProductSpace
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℕ} [Fact (Module.finrank ℝ E = d+1)]

local notation "Sphere" => Metric.sphere (0:E) 1
local notation "ED" => EuclideanSpace ℝ (Fin d)
local notation "Smooth" => C^∞⟮𝓘(ℝ, ED), Sphere; ℝ⟯

section AmbientRound
variable [Nontrivial E]

private noncomputable def hess (f : E → ℝ) (x u v : E) : ℝ :=
  iteratedFDeriv ℝ 2 f x ![u,v]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem hess_curry (f : E → ℝ) (x u v : E) :
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (1+1) => E) ℝ
      (iteratedFDeriv ℝ 2 f x) u) (fun _ => v) = hess f x u v := by
  rw [continuousMultilinearCurryLeftEquiv_apply]
  unfold hess
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The sum of the diagonal Hessian entries in any orthonormal basis. -/
noncomputable def hessTrace {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, hess f x (b i) (b i)

private noncomputable def hessOperator (f : E → ℝ) (x : E) : E →ₗ[ℝ] E :=
  let toSingle : (E [×1]→L[ℝ] ℝ) ≃ₗᵢ[ℝ] (E →L[ℝ] ℝ) := continuousMultilinearCurryFin1 ℝ E ℝ
  let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (1+1) => E) ℝ (iteratedFDeriv ℝ 2 f x)
  (InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toLinearMap.comp
    (toSingle.toLinearEquiv.toLinearMap.comp C.toLinearMap)

omit [Nontrivial E] in
private theorem trace_hessOperator {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (f : E → ℝ) (x : E) :
    LinearMap.trace ℝ E (hessOperator f x) = hessTrace b f x := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  unfold hessTrace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]
  change (InnerProductSpace.toDual ℝ E (hessOperator f x (b i))) (b i) = _
  unfold hessOperator
  change (InnerProductSpace.toDual ℝ E ((InnerProductSpace.toDual ℝ E).symm _)) (b i) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hess_curry f x (b i) (b i)

omit [Nontrivial E] in
private theorem hessTrace_basis {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E) (f : E → ℝ) (x : E) :
    hessTrace b f x = hessTrace c f x := by rw [← trace_hessOperator b,← trace_hessOperator c]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem hess_rotate (g : E ≃ₗᵢ[ℝ] E) (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (x u v : E) : hess (f ∘ g) x u v = hess f (g x) (g u) (g v) := by
  unfold hess
  change iteratedFDeriv ℝ 2 (f ∘ g.toContinuousLinearEquiv.toContinuousLinearMap) x ![u,v] = _
  rw [g.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right hf x (by simp)]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply congrArg (iteratedFDeriv ℝ 2 f (g x))
  funext z
  fin_cases z <;> rfl

/-- The nonnegative round differential formula in ambient coordinates:
negative horizontal Hessian trace plus the first-order mean-curvature
correction. Off the unit sphere we use the homogeneous factor ‖x‖². -/
noncomputable def roundAmbient {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f : E → ℝ) (x : E) : ℝ :=
  -‖x‖^2 * hessTrace b f x + hess f x x x +
    ((Fintype.card ι : ℝ)-1) * fderiv ℝ f x x

omit [Nontrivial E] in
theorem roundAmbient_rotate {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (g : E ≃ₗᵢ[ℝ] E) (f : E → ℝ) (hf : ContDiff ℝ ∞ f) :
    roundAmbient b (f ∘ g) = roundAmbient b f ∘ g := by
  funext x
  have traceEq : hessTrace b (f ∘ g) x = hessTrace b f (g x) := by
    calc
      _ = hessTrace (b.map g) f (g x) := by
        unfold hessTrace
        simp only [hess_rotate g f hf,OrthonormalBasis.map_apply]
      _ = _ := hessTrace_basis _ _ _ _
  have df : fderiv ℝ (f ∘ g) x x = fderiv ℝ f (g x) (g x) := by
    let L := g.toContinuousLinearEquiv.toContinuousLinearMap
    change fderiv ℝ (f ∘ L) x x = _
    rw [fderiv_comp x (f := L) (g := f) (hf.differentiable (by simp) (L x)) L.differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  simp only [roundAmbient,Function.comp_apply,df,traceEq,hess_rotate g f hf,g.norm_map]

end AmbientRound

end FieldTheory.Scalar.SmoothTransport
end

section
/-! The same round operator, written as the ordered sum of squares of
infinitesimal rotations. The equality is a pointwise differential identity. -/
namespace FieldTheory.Scalar.SmoothCasimir

open scoped ContDiff RealInnerProductSpace

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The infinitesimal rotation in the ordered basis plane `(i,j)`. -/
def plane (b : OrthonormalBasis ι ℝ E) (i j : ι) : E →L[ℝ] E :=
  ((innerSL ℝ (b i)).smulRight (b j)) - ((innerSL ℝ (b j)).smulRight (b i))

omit [DecidableEq ι] in
@[simp] theorem plane_apply (b : OrthonormalBasis ι ℝ E) (i j : ι) (x : E) :
    plane b i j x = ⟪b i,x⟫ • b j - ⟪b j,x⟫ • b i := rfl

private theorem plane_second (b : OrthonormalBasis ι ℝ E) (i j : ι) (x : E) :
    plane b i j (plane b i j x) =
    (if i = j then (2 * ⟪b i,x⟫) • b i else 0) -
    ⟪b i,x⟫ • b i - ⟪b j,x⟫ • b j := by
  have hb := orthonormal_iff_ite.mp b.orthonormal
  by_cases h : i = j
  · subst j
    simp [plane_apply,two_mul,add_smul]
  · simp [plane_apply,inner_sub_right,real_inner_smul_right,hb,h,Ne.symm h]
    abel

private theorem sum_plane_second (b : OrthonormalBasis ι ℝ E) (x : E) :
    (∑ i, ∑ j, plane b i j (plane b i j x)) =
      (-(2 * ((Fintype.card ι : ℝ)-1))) • x := by
  simp_rw [plane_second,Finset.sum_sub_distrib,
    show (∀ i, (∑ j : ι, if i = j then (2 * ⟪b i,x⟫) • b i else 0) =
      (2 * ⟪b i,x⟫) • b i) by
        intro i
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · simp,
    Finset.sum_const,Finset.card_univ,b.sum_repr']
  simp_rw [mul_smul,← Nat.cast_smul_eq_nsmul ℝ,← Finset.smul_sum,b.sum_repr']
  rw [← sub_smul,← sub_smul]
  congr 1
  ring

omit [DecidableEq ι] in
private theorem sum_plane_hessian (b : OrthonormalBasis ι ℝ E)
    (C : E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    (∑ i, ∑ j, C (plane b i j x) (plane b i j x)) =
     2 * (‖x‖^2 * (∑ i, C (b i) (b i)) - C x x) := by
  let c (i : ι) := ⟪b i,x⟫
  have hrepr : ∑ i, c i • b i = x := b.sum_repr' x
  have hnorm : ∑ i, (c i)^2 = ‖x‖^2 := OrthonormalBasis.sum_sq_inner_right b x
  have hcross' :
      (∑ i, ∑ j, c i * c j * C (b i) (b j)) = C x x := by
    calc
      _ = ∑ i, C (c i • b i) (∑ j, c j • b j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => by simp [map_smul,smul_apply]; ring
      _ = C (∑ i, c i • b i) (∑ j, c j • b j) := by
        rw [map_sum C,sum_apply]
      _ = _ := by rw [hrepr]
  have hcross :
      (∑ i, ∑ j, c i * c j * C (b j) (b i)) = C x x := by
    calc
      _ = (∑ i, ∑ j, c j * c i * C (b i) (b j)) :=
        Finset.sum_comm (f := fun i j => c i * c j * C (b j) (b i))
      _ = (∑ i, ∑ j, c i * c j * C (b i) (b j)) := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := hcross'
  have hdiag :
      (∑ i, ∑ j, (c i)^2 * C (b j) (b j)) = ‖x‖^2 * (∑ j, C (b j) (b j)) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hnorm]
  have hdiag' :
      (∑ i, ∑ j, (c j)^2 * C (b i) (b i)) = ‖x‖^2 * (∑ j, C (b j) (b j)) := by
    rw [Finset.sum_comm,hdiag]
  calc
    _ = ∑ i, ∑ j, ((c i)^2 * C (b j) (b j) - c i*c j*C (b j) (b i)
                    - c i*c j*C (b i) (b j) + (c j)^2*C (b i) (b i)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [plane_apply,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
      dsimp [c]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,hcross,hcross',hdiag,hdiag']
      ring

/-- Pure infinitesimal rotation acting on a real ambient function. -/
def angular (b : OrthonormalBasis ι ℝ E) (i j : ι) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (plane b i j x)

omit [DecidableEq ι] in
theorem angular_square (b : OrthonormalBasis ι ℝ E) (i j : ι) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : E) :
    angular b i j (angular b i j f) x =
    (fderiv ℝ (fderiv ℝ f) x) (plane b i j x) (plane b i j x) +
    fderiv ℝ f x (plane b i j (plane b i j x)) := by
  have h := hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)
  rw [angular]
  rw [show angular b i j f = fun y => (fderiv ℝ f y) (plane b i j y) from rfl]
  rw [((h.differentiable (by simp) x).hasFDerivAt.clm_apply (plane b i j).hasFDerivAt).fderiv]
  exact add_comm _ _

theorem roundAmbient_eq_casimir (b : OrthonormalBasis ι ℝ E) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : E) :
    SmoothTransport.roundAmbient b f x =
      (-1/2 : ℝ) * ∑ i, ∑ j, angular b i j (angular b i j f) x := by
  simp only [angular_square b _ _ _ hf,Finset.sum_add_distrib]
  have hsum :
      (∑ i, ∑ j, fderiv ℝ f x (plane b i j (plane b i j x))) =
      (-(2 * ((Fintype.card ι : ℝ)-1))) * fderiv ℝ f x x := by
    rw [← show fderiv ℝ f x (∑ i, ∑ j, plane b i j (plane b i j x)) =
      (∑ i, ∑ j, fderiv ℝ f x (plane b i j (plane b i j x))) by simp_rw [map_sum],
      sum_plane_second,map_smul,smul_eq_mul]
  rw [sum_plane_hessian,hsum]
  unfold SmoothTransport.roundAmbient SmoothTransport.hessTrace
  change -‖x‖^2 * (∑ i, iteratedFDeriv ℝ 2 f x ![b i,b i]) + iteratedFDeriv ℝ 2 f x ![x,x] +
    ((Fintype.card ι : ℝ)-1)*fderiv ℝ f x x = _
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

section Coordinates
variable {n : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin n)
local notation "B" => (EuclideanSpace.basisFun (Fin n) ℝ)

theorem plane_coordinates (i j : Fin n) (x : A) :
    plane B i j x = PolynomialSpectrum.plane i j x := by
  apply (EuclideanSpace.equiv (Fin n) ℝ).injective
  funext a
  rw [PolynomialSpectrum.plane_coordinates,plane_apply,EuclideanSpace.basisFun_inner,
    EuclideanSpace.basisFun_inner]
  simp [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]

private theorem angular_real_smooth {f : A → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin n) :
    ContDiff ℝ ∞ (angular B i j f) :=
  (hf.fderiv_right (by simp)).clm_apply (plane B i j).contDiff

theorem angular_ofReal (i j : Fin n) (f : A → ℝ) (hf : ContDiff ℝ ∞ f) :
    RoundSmoothFlow.angular i j (fun x => (f x : ℂ)) =
      fun x => (angular B i j f x : ℂ) := by
  funext x
  unfold RoundSmoothFlow.angular angular
  rw [plane_coordinates]
  change (fderiv ℝ (Complex.ofRealCLM ∘ f) x) _ = _
  rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (hf.differentiable (by simp) x),
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply]

/-- Exactly the measured coordinate Casimir, restricted to real functions:
the pure differential formula itself does not introduce another operator. -/
theorem roundAmbient_eq_smoothL (f : A → ℝ) (hf : ContDiff ℝ ∞ f) (x : A) :
    (SmoothTransport.roundAmbient B f x : ℂ) =
      RoundSmoothFlow.smoothL (fun z => (f z : ℂ)) x := by
  unfold RoundSmoothFlow.smoothL
  rw [roundAmbient_eq_casimir B f hf]
  simp_rw [angular_ofReal _ _ _ hf,angular_ofReal _ _ _ (angular_real_smooth hf _ _)]
  norm_cast

end Coordinates

end
end FieldTheory.Scalar.SmoothCasimir
end

section
/-! Orthogonal pullbacks of the actual closed round graph and massive
inverse, derived from the exact smooth Casimir. -/
namespace FieldTheory.Scalar.RoundOrthogonal

open MeasureTheory Filter Set
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundParity FieldTheory.Scalar.NorthDensity
open FieldTheory.Scalar.RoundSmoothFlow FieldTheory.Scalar.FoldEnergy FieldTheory.Scalar.RotationEnergy
open FieldTheory.Scalar.SmoothCasimir FieldTheory.Scalar.SmoothTransport
open FieldTheory.Vacuum.PolynomialSymmetry
open scoped Topology ContDiff InnerProductSpace

noncomputable section
variable {d : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "S" => Sphere A
local notation "ν" => roundMeasure (E := A)
local notation "H" => Lp ℂ 2 ν

/-- The finite orthogonal action on the full measured test Hilbert space.
It is not an action on the northern subspace. -/
def unitaryPull (g : A ≃ₗᵢ[ℝ] A) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (sphereAction g) (sphereAction_measurePreserving g)

theorem unitaryPull_restrict (g : A ≃ₗᵢ[ℝ] A) (f : A → ℂ) (hf : ContDiff ℝ ∞ f) :
    unitaryPull g (restrictLp f hf) = restrictLp (f ∘ g) (hf.comp g.contDiff) := by
  apply Lp.ext
  have hp := sphereAction_measurePreserving g
  have he := Lp.coeFn_compMeasurePreserving (restrictLp f hf) hp
  change (unitaryPull g (restrictLp f hf) : H) =ᵐ[ν] _ at he
  filter_upwards [he,restrictLp_ae (f ∘ g) (hf.comp g.contDiff),
    hp.quasiMeasurePreserving.ae (restrictLp_ae f hf)] with x h₁ h₂ h₃
  rw [h₁,h₂,Function.comp_apply,h₃]
  rfl

private theorem angular_comp_output (T : ℂ →L[ℝ] ℂ) (i j : Fin d)
    (f : A → ℂ) (hf : ContDiff ℝ ∞ f) :
    RoundSmoothFlow.angular i j (T ∘ f) = T ∘ RoundSmoothFlow.angular i j f := by
  funext x
  unfold RoundSmoothFlow.angular
  rw [fderiv_comp x T.differentiableAt (hf.differentiable (by simp) x),
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
  rfl

private theorem smoothL_comp_output (T : ℂ →L[ℝ] ℂ) (f : A → ℂ) (hf : ContDiff ℝ ∞ f) :
    smoothL (T ∘ f) = T ∘ smoothL f := by
  funext x
  unfold smoothL
  simp_rw [angular_comp_output T _ _ _ hf,angular_comp_output T _ _ _ (angular_smooth hf _ _)]
  simp only [Function.comp_apply]
  rw [show (-1/2:ℂ) = ((-1/2:ℝ):ℂ) by norm_num]
  change ((-1/2:ℝ) • (∑ i, ∑ j, T (RoundSmoothFlow.angular i j (RoundSmoothFlow.angular i j f) x))) =
    T ((-1/2:ℝ) • (∑ i, ∑ j, RoundSmoothFlow.angular i j (RoundSmoothFlow.angular i j f) x))
  simp only [map_smul,map_sum]

/-- Equivariance of the physical differential operator on complex
ambient tests, not only on polynomial functions. -/
theorem smoothL_orthogonal (g : A ≃ₗᵢ[ℝ] A) (f : A → ℂ) (hf : ContDiff ℝ ∞ f) :
    smoothL (f ∘ g) = smoothL f ∘ g := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hr (T : ℂ →L[ℝ] ℝ) :
      (Complex.ofRealCLM.comp T) ∘ smoothL (f ∘ g) =
      (Complex.ofRealCLM.comp T) ∘ (smoothL f ∘ g) := by
    have ht : ContDiff ℝ ∞ (T ∘ f) := T.contDiff.comp hf
    rw [← smoothL_comp_output _ _ (hf.comp g.contDiff)]
    rw [← Function.comp_assoc (Complex.ofRealCLM.comp T) (smoothL f) g,
      ← smoothL_comp_output _ _ hf]
    funext x
    change smoothL (fun z => (T (f (g z)) : ℂ)) x = smoothL (fun z => (T (f z) : ℂ)) (g x)
    calc
      _ = (roundAmbient b ((T ∘ f) ∘ g) x : ℂ) :=
        (roundAmbient_eq_smoothL ((T ∘ f) ∘ g) (ht.comp g.contDiff) x).symm
      _ = (roundAmbient b (T ∘ f) (g x) : ℂ) := by rw [roundAmbient_rotate b g _ ht]; rfl
      _ = _ := roundAmbient_eq_smoothL (T ∘ f) ht (g x)

  funext x
  apply Complex.ext
  · exact Complex.ofReal_injective (congrFun (hr Complex.reCLM) x)
  · exact Complex.ofReal_injective (congrFun (hr Complex.imCLM) x)

theorem orthogonal_preserves_graph (g : A ≃ₗᵢ[ℝ] A) {u v : H}
    (h : (u,v) ∈ closure coreGraph) :
    (unitaryPull g u,unitaryPull g v) ∈ closure coreGraph := by
  let T : H × H → H × H := fun x => (unitaryPull g x.1,unitaryPull g x.2)
  have hc : Continuous T := ((unitaryPull g).continuous.comp continuous_fst).prodMk
    ((unitaryPull g).continuous.comp continuous_snd)
  apply closure_minimal ?_ (isClosed_closure.preimage hc) h
  rintro _ ⟨x,rfl⟩
  obtain ⟨p,hp⟩ := x.property
  have he : x = core p := Subtype.ext hp.symm
  subst x
  change (unitaryPull g (core p).val,unitaryPull g (roundL (core p)).val) ∈ closure coreGraph
  have hcore : (core p).val = restrictLp (ambientPoly p) (ambientPoly_smooth p) := by
    change ContinuousMap.toLp 2 ν ℂ (poly p) = ContinuousMap.toLp 2 ν ℂ _
    congr 1
    ext y
    exact (ambientPoly_round p y).symm
  rw [hcore,← smoothL_polynomial p]
  change (unitaryPull g (restrictLp (ambientPoly p) (ambientPoly_smooth p)),
    unitaryPull g (restrictLp (smoothL (ambientPoly p)) (smoothL_smooth (ambientPoly_smooth p)))) ∈
      closure coreGraph
  rw [unitaryPull_restrict,unitaryPull_restrict]
  have heq : restrictLp (smoothL (ambientPoly p) ∘ g)
      ((smoothL_smooth (ambientPoly_smooth p)).comp g.contDiff) =
      ContinuousMap.toLp 2 ν ℂ (restrictSmooth (smoothL (ambientPoly p ∘ g))
        (smoothL_smooth ((ambientPoly_smooth p).comp g.contDiff))) := by
    unfold restrictLp
    congr 1
    ext y
    exact (congrFun (smoothL_orthogonal g _ (ambientPoly_smooth p)) y.val).symm
  rw [heq]
  exact smooth_graph ((ambientPoly_smooth p).comp g.contDiff)

/-- Finite orthogonal covariance of the actual massive Green inverse. -/
theorem orthogonal_commutes_resolvent (g : A ≃ₗᵢ[ℝ] A) (s : ℝ) (hs : 0 < s) (f : H) :
    unitaryPull g (massiveResolvent s hs f) = massiveResolvent s hs (unitaryPull g f) := by
  apply (massiveResolvent_iff s hs _ _).mp
  have hh := orthogonal_preserves_graph g ((massiveResolvent_iff s hs f _).mpr rfl)
  simpa only [map_sub,map_smul] using hh

end
end FieldTheory.Scalar.RoundOrthogonal
end
