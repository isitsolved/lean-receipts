import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Physics.Frame.Geometry
import Physics.Scalar.Smooth

section
namespace FieldTheory.Scalar.RealGaussianHilbert

open MeasureTheory ProbabilityTheory Filter
open FieldTheory.Scalar.GaussianHilbert FieldTheory.Scalar.NorthDensity
open FieldTheory.Scalar.RoundParity FieldTheory.Vacuum.PolynomialSymmetry
open scoped Topology

noncomputable section
set_option maxHeartbeats 1200000
variable {d : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "ν" => roundMeasure (E := A)

/-- Real fields embedded isometrically in the complex spectral model. -/
def RealTests (n : ℕ) : Submodule ℝ (Lp ℂ 2 (roundMeasure (E := EuclideanSpace ℝ (Fin n)))) where
  carrier := {f | ∀ᵐ x ∂(roundMeasure (E := EuclideanSpace ℝ (Fin n))), (f x).im = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (roundMeasure (E := EuclideanSpace ℝ (Fin n)))] with x hx
    rw [hx,Pi.zero_apply,Complex.zero_im]
  add_mem' := by
    intro f g hf hg
    change ∀ᵐ x ∂_, (f x).im = 0 at hf
    change ∀ᵐ x ∂_, (g x).im = 0 at hg
    change ∀ᵐ x ∂_, ((f+g) x).im = 0
    filter_upwards [Lp.coeFn_add f g,hf,hg] with x hx hfx hgx
    rw [hx,Pi.add_apply,Complex.add_im,hfx,hgx,add_zero]
  smul_mem' := by
    intro r f hf
    change ∀ᵐ x ∂_, (f x).im = 0 at hf
    change ∀ᵐ x ∂_, ((r • f) x).im = 0
    filter_upwards [Lp.coeFn_smul r f,hf] with x hx hfx
    rw [hx,Pi.smul_apply]
    change RCLike.im (r • f x) = 0
    rw [RCLike.smul_im]
    change r * (f x).im = 0
    rw [hfx,mul_zero]

private theorem pull_real (a : Fin d) (f : RealTests d) :
    pull a f.val ∈ RealTests d := by
  have hreal : ∀ᵐ x ∂ν, (f.val x).im = 0 := f.property
  have h := (sphereAction_measurePreserving (mirror a)).quasiMeasurePreserving.ae hreal
  filter_upwards [pull_ae a f.val,h] with x hx hr
  change ((pull a f.val) x).im = 0
  rw [hx]
  exact hr

def reflectReal (a : Fin d) : RealTests d →ₗ[ℝ] RealTests d :=
  (((pull a).toLinearMap.restrictScalars ℝ).comp (RealTests d).subtype).codRestrict
    (RealTests d) (pull_real a)

def realLabel (a : Fin d) (f : RealNorth a) : RealTests d :=
  ⟨f.val.val,f.property⟩

/-- Restrict both arguments of the covariance, without changing its
mass, amplitude, or reflected kernel. -/
def realCovariance (s : ℝ) (hs : 0 < s) (hbar : ℝ) :
    RealTests d →ₗ[ℝ] RealTests d →ₗ[ℝ] ℝ where
  toFun f := (roundCovariance s hs hbar f.val).comp (RealTests d).subtype
  map_add' f g := LinearMap.ext fun u => by
    change roundCovariance s hs hbar (f.val + g.val) u.val =
      roundCovariance s hs hbar f.val u.val + roundCovariance s hs hbar g.val u.val
    rw [map_add,LinearMap.add_apply]
  map_smul' r f := LinearMap.ext fun u => by
    change roundCovariance s hs hbar (r • f.val) u.val =
      r • roundCovariance s hs hbar f.val u.val
    rw [map_smul, LinearMap.smul_apply]

theorem realReflectedForm_eq (s : ℝ) (hs : 0 < s) (hbar : ℝ) (hh : 0 ≤ hbar)
    (a : Fin d) (f g : RealNorth a) :
    (roundReflectedForm s hs hbar hh a).bilin f.val g.val =
      realCovariance s hs hbar (reflectReal a (realLabel a f)) (realLabel a g) :=
  rfl

end
end FieldTheory.Scalar.RealGaussianHilbert
end

section
/-! The coherent vectors in the actual orthogonal Hilbert sum of the
homogeneous completed powers. -/
namespace FieldTheory.Scalar.FockDirectSum

open Filter
open scoped Topology ComplexOrder
open FieldTheory.Scalar.GaussianHilbert

noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (B : ReflectedForm V)

def powerKernel (n : ℕ) : Matrix V V ℂ :=
  Matrix.of fun f g => ((B.bilin f g ^ n / (n.factorial : ℝ) : ℝ) : ℂ)

instance powerKernel_fact (n : ℕ) : Fact (powerKernel B n).PosSemidef := by
  let K : Matrix V V ℝ := Matrix.of fun f g => B.bilin f g
  have hK : K.PosSemidef := bilinKernel_pos B.bilin B.symm B.pos
  let S := (1/(n.factorial : ℝ)) • entryPower K n
  have hS : S.PosSemidef := (entryPower_pos K hK n).smul (by positivity)
  have he : powerKernel B n = Matrix.of fun i j => (S i j : ℂ) := by
    ext i j
    simp [powerKernel, S, entryPower, K, div_eq_mul_inv, mul_comm]
  exact ⟨he ▸ complexify_positive S hS⟩

/-- Completed degree-n tensor sector in the diagonal-pure-power presentation.
The factorial is absorbed in the normalization of its labels. -/
abbrev Sector (n : ℕ) := Generated (powerKernel B n)

def purePower (n : ℕ) (f : V) : Sector B n := coherent (powerKernel B n) f

@[simp] theorem purePower_inner (n : ℕ) (f g : V) :
    inner ℂ (purePower B n f) (purePower B n g) =
      ((B.bilin f g ^ n / (n.factorial : ℝ) : ℝ) : ℂ) :=
  coherent_inner (powerKernel B n) f g

theorem purePower_norm_sq (n : ℕ) (f : V) :
    ‖purePower B n f‖ ^ 2 = B.bilin f f ^ n / (n.factorial : ℝ) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),purePower_inner]
  rfl

theorem purePower_dense (n : ℕ) :
    Dense (↑(Submodule.span ℂ (Set.range (purePower B n))) : Set (Sector B n)) :=
  coherent_dense (powerKernel B n)

private theorem eq_by_power_inner (n : ℕ) (u v : Sector B n)
    (h : ∀ f, inner ℂ (purePower B n f) u = inner ℂ (purePower B n f) v) : u = v := by
  apply (purePower_dense B n).eq_of_inner_right ℂ
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f,rfl⟩ := hz
    exact h f
  | zero => simp
  | add p q _ _ hp hq => simp [inner_add_left,hp,hq]
  | smul a p _ hp => simp [inner_smul_left,hp]

theorem purePower_smul (n : ℕ) (r : ℝ) (f : V) :
    purePower B n (r • f) = ((r : ℂ)^n) • purePower B n f := by
  apply eq_by_power_inner
  intro g
  rw [inner_smul_right,purePower_inner,purePower_inner,map_smul]
  simp only [smul_eq_mul,mul_pow, Complex.ofReal_div, Complex.ofReal_mul,Complex.ofReal_pow]
  ring

/-- Orthogonal Hilbert sum, with one summand per particle number. -/
abbrev Fock := lp (Sector B) 2

def exponential (f : V) : Fock B := ⟨fun n => purePower B n f, by
  apply memℓp_gen
  have h := (NormedSpace.expSeries_div_hasSum_exp (B.bilin f f)).summable
  have hreal : (2 : ENNReal).toReal = 2 := by norm_num
  rw [hreal]
  simp_rw [Real.rpow_two,purePower_norm_sq]
  exact h⟩

@[simp] theorem exponential_apply (f : V) (n : ℕ) :
    exponential B f n = purePower B n f := rfl

@[simp] theorem exponential_inner (f g : V) :
    inner ℂ (exponential B f) (exponential B g) = (Real.exp (B.bilin f g) : ℂ) := by
  apply (lp.hasSum_inner (exponential B f) (exponential B g)).unique
  have h := NormedSpace.expSeries_div_hasSum_exp (B.bilin f g)
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa only [exponential_apply,purePower_inner,Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.hasSum h

private theorem all_real_coeff_zero (c : ℕ → ℝ) (hs : Summable fun n => ‖c n‖)
    (hz : ∀ t : ℝ, HasSum (fun n => c n * t^n) 0) : c = 0 := by
  let P := FormalMultilinearSeries.ofScalars ℝ c
  have hr : (1 : ENNReal) ≤ P.radius := by
    have h : Summable (fun n => ‖P n‖ * ((1 : NNReal) : ℝ)^n) := by
      simpa [P,FormalMultilinearSeries.ofScalars,norm_smul,
        ContinuousMultilinearMap.norm_mkPiAlgebraFin] using hs
    exact_mod_cast P.le_radius_of_summable_norm h
  have hp : HasFPowerSeriesOnBall (0 : ℝ → ℝ) P 0 1 := by
    refine ⟨hr,by norm_num,?_⟩
    intro t ht
    simpa only [P, FormalMultilinearSeries.ofScalars_apply_eq, Pi.zero_apply,smul_eq_mul]
      using hz t
  have hzero := hp.hasFPowerSeriesAt.eq_zero
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero (𝕜 := ℝ) (c := c) ℝ).mp hzero

private theorem all_complex_coeff_zero (c : ℕ → ℂ) (hs : Summable c)
    (hz : ∀ t : ℝ, HasSum (fun n => c n * (t : ℂ)^n) 0) : c = 0 := by
  have hm (L : ℂ →L[ℝ] ℝ) : (fun n => L (c n)) = 0 := by
    apply all_real_coeff_zero _ (L.summable hs).norm
    intro t
    have hh := L.hasSum (hz t)
    have he (n : ℕ) : L (c n * (t : ℂ)^n) = L (c n) * t^n := by
      rw [mul_comm, ← Complex.ofReal_pow]
      change L ((t^n : ℝ) • c n) = _
      rw [map_smul, smul_eq_mul, mul_comm]
    simpa only [he,map_zero] using hh
  funext n
  apply Complex.ext
  · exact congrFun (hm Complex.reCLM) n
  · exact congrFun (hm Complex.imCLM) n

/-- Real scaling separates the homogeneous components: a vector
orthogonal to every exponential is zero in every sector. -/
theorem eq_zero_of_exponential_orthogonal (u : Fock B)
    (hu : ∀ f, inner ℂ u (exponential B f) = 0) : u = 0 := by
  have hcoeff (f : V) : (fun n => inner ℂ (u n) (purePower B n f)) = 0 := by
    apply all_complex_coeff_zero
    · exact lp.summable_inner (𝕜 := ℂ) u (exponential B f)
    · intro t
      have ht := lp.hasSum_inner (𝕜 := ℂ) u (exponential B (t • f))
      simpa only [hu, exponential_apply, purePower_smul,inner_smul_right,mul_comm] using ht
  ext n
  apply (purePower_dense B n).eq_of_inner_left ℂ
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f,rfl⟩ := hz
    simpa only [lp.coeFn_zero,Pi.zero_apply,inner_zero_left] using congrFun (hcoeff f) n
  | zero => simp
  | add p q _ _ hp hq => simp only [inner_add_right,hp,hq]
  | smul a p _ hp => simp only [inner_smul_right,hp]

/-- The coherent labels span densely in the orthogonal Hilbert sum,
not just in the Gram completion defined from the exponential kernel. -/
theorem exponential_total :
    Dense (↑(Submodule.span ℂ (Set.range (exponential B))) : Set (Fock B)) := by
  let M := Submodule.span ℂ (Set.range (exponential B))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    Submodule.orthogonal_closure]
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  apply eq_zero_of_exponential_orthogonal B u
  intro f
  exact (Submodule.mem_orthogonal' _ _).mp hu _ (Submodule.subset_span ⟨f,rfl⟩)

/-- The label-preserving unitary onto the entire graded sum. -/
theorem coherent_fock_equivalence :
    ∃! U : CoherentSpace B ≃ₗᵢ[ℂ] Fock B, ∀ f, U (expImage B f) = exponential B f :=
  exponential_realization_unique B (exponential B) (exponential_inner B) (exponential_total B)

/-- The Wick-power normalization is the n-th coefficient multiplied by n!. -/
def wickPower (n : ℕ) (f : V) : Fock B :=
  lp.single 2 n ((n.factorial : ℂ) • purePower B n f)

theorem wickPower_inner_same (n : ℕ) (f g : V) :
    inner ℂ (wickPower B n f) (wickPower B n g) =
      ((n.factorial : ℝ) * B.bilin f g ^ n : ℝ) := by
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [wickPower,wickPower,lp.inner_single_left,lp.coeFn_single,Pi.single_eq_same,
    inner_smul_left,inner_smul_right,purePower_inner]
  simp only [Complex.conj_natCast,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_natCast]
  field_simp

theorem wickPower_inner_ne {n m : ℕ} (hnm : n ≠ m) (f g : V) :
    inner ℂ (wickPower B n f) (wickPower B m g) = 0 := by
  rw [wickPower,wickPower,lp.inner_single_left,lp.coeFn_single,Pi.single_eq_of_ne hnm,inner_zero_right]

section Round

open FieldTheory.Scalar.NorthDensity FieldTheory.Scalar.RealGaussianHilbert
open FieldTheory.Scalar.FoldEnergy FieldTheory.Vacuum.PolynomialSymmetry
open MeasureTheory ProbabilityTheory

variable {d : ℕ}

/-- The real northern labels admit the actual real linear structure
inherited from the checked round test domain. -/
def RealDomain (a : Fin d) : Submodule ℝ (RealTests d) :=
  (North a).comap (RealTests d).subtype

def includeNorth (a : Fin d) : RealDomain a →ₗ[ℝ] North a :=
  ((RealTests d).subtype.comp (RealDomain a).subtype).codRestrict _ fun f => f.property

def includeReal (a : Fin d) (f : RealDomain a) : RealNorth a :=
  ⟨includeNorth a f,f.val.property⟩

set_option maxHeartbeats 1200000 in
def roundFockForm (s : ℝ) (hs : 0 < s) (hbar : ℝ) (hh : 0 ≤ hbar)
    (a : Fin d) : ReflectedForm (RealDomain a) where
  bilin :=
    { toFun := fun f => ((roundReflectedForm s hs hbar hh a).bilin (includeNorth a f)).comp
        (includeNorth a)
      map_add' f g := LinearMap.ext fun u => by
        change (roundReflectedForm s hs hbar hh a).bilin (includeNorth a (f+g)) (includeNorth a u) =
          (roundReflectedForm s hs hbar hh a).bilin (includeNorth a f) (includeNorth a u) +
          (roundReflectedForm s hs hbar hh a).bilin (includeNorth a g) (includeNorth a u)
        rw [map_add,map_add,LinearMap.add_apply]
      map_smul' r f := LinearMap.ext fun u => by
        change (roundReflectedForm s hs hbar hh a).bilin (includeNorth a (r • f)) (includeNorth a u) =
          r • (roundReflectedForm s hs hbar hh a).bilin (includeNorth a f) (includeNorth a u)
        rw [map_smul,map_smul,LinearMap.smul_apply] }
  symm f g := (roundReflectedForm s hs hbar hh a).symm _ _
  pos f := (roundReflectedForm s hs hbar hh a).pos _

theorem roundFockForm_eq (s : ℝ) (hs : 0 < s) (hbar : ℝ) (hh : 0 ≤ hbar)
    (a : Fin d) (f g : RealDomain a) :
    (roundFockForm s hs hbar hh a).bilin f g =
      realCovariance s hs hbar (reflectReal a f.val) g.val :=
  realReflectedForm_eq s hs hbar hh a (includeReal a f) (includeReal a g)

end Round

end
end FieldTheory.Scalar.FockDirectSum
end

section
namespace Single
noncomputable section
open MeasureTheory ProbabilityTheory
open FieldTheory.Scalar.GaussianHilbert FieldTheory.Scalar.RealGaussianHilbert FieldTheory.Scalar.FockDirectSum
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundPositivity

abbrev RealNorth5 := RealDomain (0 : Ix)
def covReal (C : Cov) (f g : RealTests 5) := (inner ℂ f.val (C g.val)).re

universe u

def reflected (C : Cov) (B : ReflectedForm RealNorth5) : Prop :=
  ∀ f g : RealNorth5, B.bilin f g = covReal C (reflectReal 0 f.val) g.val

theorem only_form (C : Cov) (B D : ReflectedForm RealNorth5)
    (b : reflected C B) (d : reflected C D) : B = D := by
  have e : B.bilin = D.bilin := LinearMap.ext fun f => LinearMap.ext fun g => (b f g).trans (d f g).symm
  cases B
  cases D
  cases e
  rfl

theorem link_real (C : Cov) (s : ℝ) (hs : 0 < s) (z : ℝ)
    (law : ∀ f, C f = (z : ℂ) • massiveResolvent s hs f)
    (f g : RealTests 5) : covReal C f g = realCovariance s hs z f g := by
  have e : (inner ℂ f.val (C g.val)).re = z * (inner ℂ f.val (massiveResolvent s hs g.val)).re := by
    rw [law,inner_smul_right (𝕜 := ℂ) (E := Field),Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact e

theorem link_form (C : Cov) (s : ℝ) (hs : 0 < s) (z : ℝ) (hh : 0 ≤ z)
    (link : ∀ f g : RealTests 5, covReal C f g = realCovariance s hs z f g) :
    reflected C (roundFockForm s hs z hh (0:Ix)) := by
  intro f g
  exact (roundFockForm_eq s hs z hh (0:Ix) f g).trans (link _ _).symm

def completed (B : ReflectedForm RealNorth5) : Prop :=
  ∃! U : CoherentSpace B ≃ₗᵢ[ℂ] Fock B, ∀ f, U (expImage B f) = exponential B f

theorem completed_all (B : ReflectedForm RealNorth5) : completed B := coherent_fock_equivalence B

end
end Single
end
