import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.RealVectorSpace
import Physics.Scalar.Spectrum

section
/-!
# The scalar determination: collar and two-point tests

The collar proof works for an unbounded nonnegative spectrum with a zero mode
and a nonzero odd vector. Positive weights are not assumed for every mode.

At this boundary the weights are the squared spectral coefficients of the
odd part of the indicator. Identifying the geometric collar limit with
`collarValue` requires the spherical spectral and support arguments.
The negative two-point comparison needs only strict increase of the
off-diagonal Green kernel as a function of the ambient dot product.
-/

namespace FieldTheory.Scalar

open Polynomial

/-- The degree-one row does not assume the sign of the slope. A positive
spectrum unbounded above and including zero forces both coefficients. -/
theorem affine_coefficients_pos (P : Polynomial ℝ) (spectrum : ℕ → ℝ)
    (hzero : spectrum 0 = 0) (hunbounded : ∀ b : ℝ, ∃ n, b < spectrum n)
    (hpos : ∀ n, 0 < P.eval (spectrum n)) (hdegree : P.natDegree = 1) :
    0 < P.coeff 1 ∧ 0 < P.coeff 0 / P.coeff 1 ∧
      ∀ s, P.eval s = P.coeff 1 * (s + P.coeff 0 / P.coeff 1) := by
  let a := P.coeff 1
  let b := P.coeff 0
  have hform : ∀ s : ℝ, P.eval s = a * s + b := by
    intro s
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, hdegree]
    simp [Finset.sum_range_succ, a, b, add_comm]
  have hb : 0 < b := by simpa [hzero, hform] using hpos 0
  have haN : a ≠ 0 := by
    have h := P.leadingCoeff_ne_zero.mpr (by
      intro hz
      simp [hz] at hdegree)
    simpa only [Polynomial.leadingCoeff, hdegree, a] using h
  have ha : 0 < a := by
    by_contra! h
    have hneg := lt_of_le_of_ne h haN
    obtain ⟨n, hn⟩ := hunbounded (b / (-a))
    have hn' := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hn
    have hh := hpos n
    rw [hform] at hh
    nlinarith
  refine ⟨ha, div_pos hb ha, fun s => ?_⟩
  rw [hform, mul_add, mul_div_cancel₀ _ ha.ne']

/-- The multiplier left after removing terms local across the reflection. -/
noncomputable def collarMultiplier (P : Polynomial ℝ) (s : ℝ) : ℝ :=
  if P.natDegree = 0 then 0
  else if P.natDegree = 1 then
    let a := P.coeff 1
    let μ := P.coeff 0 / a
    μ ^ 2 / (a * (s + μ))
  else s ^ 2 / P.eval s

theorem affine_remainder (a μ s : ℝ) (ha : a ≠ 0) (hs : s + μ ≠ 0) :
    s ^ 2 / (a * (s + μ)) = (s - μ) / a + μ ^ 2 / (a * (s + μ)) := by
  field_simp
  ring

open Filter Asymptotics in
/-- The polynomial quotient remaining in the degree ≥ 2 case is indeed
bounded on the discrete positive spectrum, including the finite prefix. -/
theorem higher_degree_multiplier_bounded (P : Polynomial ℝ) (spectrum : ℕ → ℝ)
    (hlim : Tendsto spectrum atTop atTop)
    (hpos : ∀ n, 0 < P.eval (spectrum n)) (hdegree : 2 ≤ P.natDegree) :
    ∃ M : ℝ, ∀ n, ‖collarMultiplier P (spectrum n)‖ ≤ M := by
  have hP : P ≠ 0 := by
    intro heq
    simp [heq] at hdegree
  have hdeg : (X ^ 2 : Polynomial ℝ).degree ≤ P.degree := by
    rw [degree_X_pow, degree_eq_natDegree hP]
    exact_mod_cast hdegree
  obtain ⟨c, hc, hbound⟩ := isBigO_iff'.mp
    ((X ^ 2 : Polynomial ℝ).isBigO_atTop_of_degree_le P hdeg)
  have hevent : ∀ᶠ n in atTop, ‖collarMultiplier P (spectrum n)‖ ≤ c := by
    filter_upwards [hlim.eventually hbound] with n hn
    have h₀ : P.natDegree ≠ 0 := by omega
    have h₁ : P.natDegree ≠ 1 := by omega
    have ht : spectrum n ^ 2 ≤ c * P.eval (spectrum n) := by
      rw [eval_pow, eval_X, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (spectrum n)),
        Real.norm_eq_abs, abs_of_pos (hpos n)] at hn
      exact hn
    simp only [collarMultiplier, h₀, h₁, ite_false]
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sq_nonneg (spectrum n)) (hpos n).le)]
    exact (div_le_iff₀ (hpos n)).mpr ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  let f := fun n => ‖collarMultiplier P (spectrum n)‖
  let K := (Finset.range (N+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ f
  refine ⟨max c K, fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_max_left _ _)
  · exact (Finset.le_sup' f (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

/-- The explicit round spectrum (with scalar dimension represented by
`d = D - 1`) supplies the zero mode, the strictly positive frequencies,
and the divergence used in the collar theorem. -/
noncomputable def roundSpectrum (H : ℝ) (d : ℕ) (n : ℕ) : ℝ :=
  H ^ 2 * (n : ℝ) * ((n : ℝ) + d)

open Filter in
theorem roundSpectrum_facts (H : ℝ) (d : ℕ) (hH : 0 < H) :
    roundSpectrum H d 0 = 0 ∧ (∀ n, 0 < roundSpectrum H d (n+1)) ∧
      Tendsto (roundSpectrum H d) atTop atTop := by
  refine ⟨by simp [roundSpectrum], ?_, ?_⟩
  · intro n
    unfold roundSpectrum
    positivity
  · apply tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge (b / H^2)
    rw [eventually_atTop]
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right N 1) hn)
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left N 1) hn)
    have hbound := (div_le_iff₀ (sq_pos_of_pos hH)).mp (hN.trans hnN)
    have hlarge : (1 : ℝ) ≤ (n : ℝ) + (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    calc
      b ≤ (n : ℝ) * H^2 := hbound
      _ = H^2 * (n : ℝ) * 1 := by ring
      _ ≤ roundSpectrum H d n := by
        exact mul_le_mul_of_nonneg_left hlarge (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

end FieldTheory.Scalar
end

section
/-! Restriction to a hemisphere, its reflected complement, and the
constant/odd decomposition on the measured round sphere. -/
namespace FieldTheory.Scalar.RoundCollar

open MeasureTheory Filter Set MvPolynomial
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundPositivity
open FieldTheory.Scalar.RoundEigenvalues FieldTheory.Scalar.RoundParity FieldTheory.Scalar.FoldEnergy
open FieldTheory.Scalar.RotationEnergy FieldTheory.Scalar.PolynomialSpectrum
open FieldTheory.Vacuum.PolynomialDensity FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Vacuum.WeylBasis
open scoped Topology lp

noncomputable section
variable {d : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "S" => Sphere A
local notation "ν" => roundMeasure (E := A)
local notation "F" => roundCore ν
local notation "H" => Lp ℂ 2 ν

def north (a : Fin d) : Set S := {x | 0 < mark a x.val}

theorem north_open (a : Fin d) : IsOpen (north a) :=
  isOpen_lt continuous_const ((mark a).continuous.comp continuous_subtype_val)

def indicator (a : Fin d) : H :=
  indicatorConstLp 2 (north_open a).measurableSet (measure_ne_top ν _) (1:ℂ)

theorem indicator_ae (a : Fin d) :
    indicator a =ᵐ[ν] (north a).indicator (fun _ : S => (1:ℂ)) :=
  indicatorConstLp_coeFn

def one : H := (core (1 : Pol ℂ d)).val

theorem one_ae : (one : H) =ᵐ[ν] fun _ : S => (1:ℂ) := by
  have h := ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) (poly (1 : Pol ℂ d))
  filter_upwards [h] with x hx
  change (one : H) x = poly (1 : Pol ℂ d) x at hx
  rw [hx,poly_apply]
  exact map_one _

theorem coord_mirror (a : Fin d) (x : S) :
    mark a (sphereAction (mirror a) x).val = -mark a x.val := by
  change (EuclideanSpace.equiv (Fin d) ℝ) (mirrorLin a x.val) a =
    -(EuclideanSpace.equiv (Fin d) ℝ) x.val a
  rw [mirrorLin_coord]
  simp [rawFlip]

theorem indicator_plus_pull (a : Fin d) : indicator a + pull a (indicator a) = one := by
  apply Lp.ext
  have mp := (sphereAction_measurePreserving (mirror a)).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_add (indicator a) (pull a (indicator a)), indicator_ae a,
    pull_ae a (indicator a), mp.ae (indicator_ae a), one_ae (d := d),
    FieldTheory.Scalar.RoundFold.ae_mark_ne_zero (mark a) (mark_ne a)] with x h₀ h₁ h₂ h₃ h₄ h₅
  rw [h₀,Pi.add_apply,h₁,h₂,Function.comp_apply,h₃,h₄]
  rcases lt_or_gt_of_ne h₅ with h | h
  · have hn : x ∉ north a := not_lt.mpr h.le
    have hs : sphereAction (mirror a) x ∈ north a := by change 0 < mark a (sphereAction (mirror a) x).val; rw [coord_mirror]; linarith
    simp [Set.indicator_of_notMem hn,Set.indicator_of_mem hs]
  · have hn : x ∈ north a := h
    have hs : sphereAction (mirror a) x ∉ north a := by change ¬ 0 < mark a (sphereAction (mirror a) x).val; rw [coord_mirror]; linarith
    simp [Set.indicator_of_mem hn,Set.indicator_of_notMem hs]

def even : H := (1/2:ℂ) • one

def odd (a : Fin d) : H := (1/2:ℂ) • (indicator a-pull a (indicator a))

theorem indicator_eq (a : Fin d) : indicator a = even + odd a := by
  have h := indicator_plus_pull a
  rw [even,odd,← h]
  module

theorem pull_indicator_eq (a : Fin d) : pull a (indicator a) = even - odd a := by
  have h := indicator_plus_pull a
  rw [even,odd,← h]
  module

theorem pull_odd (a : Fin d) : pull a (odd a) = -odd a := by
  unfold odd
  rw [map_smul,map_sub,pull_twice,← neg_sub,smul_neg]

theorem indicator_disjoint (a : Fin d) :
    inner ℂ (indicator a) (pull a (indicator a)) = 0 := by
  rw [L2.inner_def]
  have mp := (sphereAction_measurePreserving (mirror a)).quasiMeasurePreserving
  have he : (fun x : S => inner ℂ (indicator a x) (pull a (indicator a) x)) =ᵐ[ν]
      (fun _ : S => 0) := by
    filter_upwards [indicator_ae a, pull_ae a (indicator a), mp.ae (indicator_ae a)] with x h₁ h₂ h₃
    rw [h₁,h₂,Function.comp_apply,h₃]
    by_cases h : x ∈ north a
    · have h' : sphereAction (mirror a) x ∉ north a := by
        change 0 < mark a x.val at h
        change ¬ 0 < mark a (sphereAction (mirror a) x).val
        rw [coord_mirror]
        linarith
      simp [Set.indicator_of_notMem h']
    · simp [Set.indicator_of_notMem h]
  rw [integral_congr_ae he,integral_zero]

theorem even_odd_norm (a : Fin d) : ‖even (d := d)‖^2 = ‖odd a‖^2 := by
  rw [even,odd,← indicator_plus_pull a]
  simp only [norm_smul,mul_pow]
  have h := indicator_disjoint a
  rw [norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),h]
  simp

theorem odd_nonzero (a : Fin d) : odd a ≠ 0 := by
  intro h
  have h₁ := even_odd_norm a
  rw [h,norm_zero] at h₁
  have h₂ : even (d := d) = 0 := by simpa using h₁
  have h₃ : (one : H) = 0 := (smul_eq_zero.mp h₂).resolve_left (by norm_num)
  have h₄ := (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) ν)
    (show ContinuousMap.toLp 2 ν ℂ (1 : C(S,ℂ)) = ContinuousMap.toLp 2 ν ℂ 0 by
      rw [map_zero]
      have he : (one : H) = ContinuousMap.toLp 2 ν ℂ (1 : C(S,ℂ)) := by
        change ContinuousMap.toLp 2 ν ℂ (poly (1:Pol ℂ d)) = _
        rw [show poly (1:Pol ℂ d) = 1 from (FieldTheory.Vacuum.PolynomialDensity.eval
          (roundCoord ℂ d 1)).map_one]
      rwa [← he])
  let x : S := ⟨EuclideanSpace.single a (1:ℝ), by simp⟩
  exact one_ne_zero (congrArg (fun f : C(S,ℂ) => f x) h₄)

private theorem lambda_pos (hd : 2 ≤ d) (n : ℕ) : 0 < lambda d (n+1) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold lambda
  push_cast
  exact mul_pos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem layer0_constant (u : F) (hu : u ∈ layer (roundCorePiece ν) 0) :
    ∃ c : ℂ, u.val = c • (one : H) := by
  obtain ⟨p,hp,hpu⟩ := hu
  have he : u = core p := Subtype.ext hpu.symm
  subst u
  have hd : p.totalDegree = 0 := Nat.eq_zero_of_le_zero
    ((mem_restrictTotalDegree (Fin d) 0 p).mp hp)
  refine ⟨p.coeff 0,?_⟩
  conv_lhs => rw [totalDegree_eq_zero_iff_eq_C.mp hd]
  change (evalL2 ν (roundCoord ℂ d 1)) (MvPolynomial.C (p.coeff 0)) = _
  rw [show MvPolynomial.C (p.coeff 0) = (p.coeff 0) • (1:Pol ℂ d) by simp [smul_eq_C_mul],
    map_smul]
  rfl

theorem zero_mode_odd_coeff (hd : 2 ≤ d) (a : Fin d) (k : Mode d) (hk : eigenvalue k = 0) :
    coeff (odd a) k = 0 := by
  have hn : k.1 = 0 := by
    rw [eigenvalue_exact] at hk
    cases h : k.1 with
    | zero => rfl
    | succ n =>
      rw [h] at hk
      exact False.elim ((lambda_pos hd n).ne' hk)
  have hu : coreMode k ∈ layer (roundCorePiece ν) 0 := by
    exact Eq.mp (congrArg (fun n : ℕ => coreMode k ∈ layer (roundCorePiece ν) n) hn)
      (layerBasis (roundCorePiece ν) roundL roundL_symmetric roundL_preserves k.1 k.2).property
  obtain ⟨c,hc⟩ := layer0_constant (coreMode k) hu
  have he : pull a (one : H) = one := by
    have h := congrArg (pull a) (indicator_plus_pull a)
    rw [map_add,pull_twice,add_comm,indicator_plus_pull] at h
    exact h.symm
  have hU : pull a (fullMode k) = fullMode k := by
    change pull a (coreMode k).val = (coreMode k).val
    rw [hc,map_smul,he]
  let T : H →ₗᵢ[ℂ] H :=
    { (pull a).toLinearMap with
      norm_map' := fun u => Lp.norm_compMeasurePreserving u
        (sphereAction_measurePreserving (mirror a)) }
  have hI := T.inner_map_map (fullMode k) (odd a)
  change inner ℂ (pull a (fullMode k)) (pull a (odd a)) = coeff (odd a) k at hI
  rw [hU,pull_odd,inner_neg_right] at hI
  change - coeff (odd a) k = coeff (odd a) k at hI
  linear_combination -hI / 2

theorem even_graph_zero : (even (d := d),0) ∈ closure coreGraph := by
  let u : F := (1/2:ℂ) • core (1:Pol ℂ d)
  have h : roundL (core (1:Pol ℂ d)) = 0 := by
    change roundL ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict 1) = _
    rw [roundL_is_polarTrace]
    simp [RotationMetric.polarTrace,RotationMetric.radial_apply]
  apply subset_closure
  refine ⟨u,?_⟩
  have hu : roundL u = 0 := by simp [u,map_smul,h]
  change (u.val,(roundL u).val) = (even,0)
  rw [hu]
  rfl

private def diagonal {ι : Type*} (b : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ n, ‖b n‖ ≤ M) : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) := by
  let act : ℓ²(ι, ℂ) → ℓ²(ι, ℂ) := fun f =>
    ⟨fun i => (b i : ℂ)*f i, (lp.memℓp ((M:ℂ) • f)).mono' (by
      intro i
      change ‖(b i:ℂ)*f i‖ ≤ ‖(M:ℂ)*f i‖
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))⟩
  let D : ℓ²(ι,ℂ) →ₗ[ℂ] ℓ²(ι,ℂ) :=
    { toFun := act
      map_add' := fun f g => lp.ext (funext fun _ => mul_add _ _ _)
      map_smul' := fun c f => lp.ext (funext fun _ => mul_left_comm _ _ _) }
  exact D.mkContinuous M (fun f => by
    calc
      ‖D f‖ ≤ ‖(M:ℂ) • f‖ := lp.norm_mono (by norm_num) (by
        intro i
        change ‖(b i:ℂ)*f i‖ ≤ ‖(M:ℂ)*f i‖
        rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))
      _ = M*‖f‖ := by rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hM])

private theorem diagonal_apply {ι : Type*} (b : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ n, ‖b n‖ ≤ M) (f : ℓ²(ι, ℂ)) (i : ι) :
    diagonal b M hM hb f i = (b i : ℂ)*f i := rfl

/-- Bounded spectral action on the actual scalar Hilbert space. -/
def multiplier (b : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ k : Mode d, ‖b (eigenvalue k)‖ ≤ M) : H →L[ℂ] H :=
  let e := (completedBasis d).repr.toContinuousLinearEquiv
  e.symm.toContinuousLinearMap.comp ((diagonal (fun k => b (eigenvalue k)) M hM hb).comp
    e.toContinuousLinearMap)

theorem multiplier_coeff (b : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ k : Mode d, ‖b (eigenvalue k)‖ ≤ M) (f : H) (k : Mode d) :
    coeff (multiplier b M hM hb f) k = (b (eigenvalue k):ℂ) * coeff f k := by
  have hc (u : H) : coeff u k = (completedBasis d).repr u k := by
    rw [HilbertBasis.repr_apply_apply,RoundBasis.completedBasis_apply]
  rw [hc,hc]
  unfold multiplier
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  change ((completedBasis d).repr ((completedBasis d).repr.symm
    ((diagonal (fun k => b (eigenvalue k)) M hM hb) ((completedBasis d).repr f)))) k = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact diagonal_apply ..

private theorem eq_of_coeff {u v : H} (h : ∀ k, coeff u k = coeff v k) : u = v := by
  apply (completedBasis d).repr.injective
  apply lp.ext
  funext k
  simp only [HilbertBasis.repr_apply_apply,RoundBasis.completedBasis_apply]
  exact h k

theorem multiplier_even (b : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ k : Mode d, ‖b (eigenvalue k)‖ ≤ M) :
    multiplier b M hM hb even = (b 0 : ℂ) • even := by
  apply eq_of_coeff
  intro k
  rw [multiplier_coeff]
  change _ = inner ℂ (fullMode k) ((b 0 : ℂ) • even)
  rw [inner_smul_right (𝕜 := ℂ) (E := H)]
  by_cases h : eigenvalue k = 0
  · rw [h]
  · have hG := even_graph_zero (d := d)
    rw [graph_closure_exact] at hG
    have hC := hG k
    change coeff (0:H) k = _ * coeff even k at hC
    simp only [coeff,inner_zero_right] at hC
    have hn : (eigenvalue k : ℂ) ≠ 0 := by exact_mod_cast h
    have hz : coeff even k = 0 := (mul_eq_zero.mp hC.symm).resolve_left hn
    change _ * coeff even k = _ * coeff even k
    rw [hz,mul_zero,mul_zero]

theorem multiplier_symm (b : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ k : Mode d, ‖b (eigenvalue k)‖ ≤ M) (u v : H) :
    inner ℂ (multiplier b M hM hb u) v = inner ℂ u (multiplier b M hM hb v) := by
  let B := completedBasis d
  have hcoeff (x : H) (k : Mode d) : B.repr x k = coeff x k := by
    rw [HilbertBasis.repr_apply_apply,RoundBasis.completedBasis_apply]
  rw [← B.repr.inner_map_map, ← B.repr.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext k
  simp only [RCLike.inner_apply,hcoeff,multiplier_coeff,map_mul,Complex.conj_ofReal]
  ring

theorem multiplier_reading (b : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ k : Mode d, ‖b (eigenvalue k)‖ ≤ M) (u : H) :
    HasSum (fun k : Mode d => b (eigenvalue k) * ‖coeff u k‖^2)
      (pairing u (multiplier b M hM hb u)) := by
  let B := completedBasis d
  let v := multiplier b M hM hb u
  have h := lp.hasSum_inner (𝕜 := ℂ) (B.repr u) (B.repr v)
  have hcoeff (x : H) (k : Mode d) : B.repr x k = coeff x k := by
    rw [HilbertBasis.repr_apply_apply,RoundBasis.completedBasis_apply]
  have hh := Complex.reCLM.hasSum h
  rw [B.repr.inner_map_map] at hh
  convert hh using 1
  · funext k
    rw [RCLike.inner_apply,hcoeff,hcoeff]
    change _ = Complex.reCLM (coeff (multiplier b M hM hb u) k *
      (starRingEnd ℂ) (coeff u k))
    rw [multiplier_coeff,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    change _ = ((b (eigenvalue k):ℂ) * (‖coeff u k‖^2 : ℝ)).re
    rw [← Complex.ofReal_mul,Complex.ofReal_re]
  · rfl

theorem indicator_reading (b : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ k : Mode d, ‖b (eigenvalue k)‖ ≤ M) (a : Fin d) :
    pairing (pull a (indicator a)) (multiplier b M hM hb (indicator a)) =
      b 0 * ‖odd a‖^2 - pairing (odd a) (multiplier b M hM hb (odd a)) := by
  rw [pull_indicator_eq a, indicator_eq a]
  let T := multiplier b M hM hb
  have hsym : pairing (even (d := d)) (T (odd a)) = pairing (odd a) (T even) := by
    unfold pairing
    rw [← multiplier_symm b M hM hb]
    exact inner_re_symm (𝕜 := ℂ) (T even) (odd a)
  have he : pairing (even (d := d)) (T even) = b 0 * ‖even (d := d)‖^2 := by
    unfold pairing T
    rw [multiplier_even,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re, ← Complex.ofReal_pow]
  unfold pairing at hsym he ⊢
  change (inner ℂ (even-odd a) (T (even+odd a))).re =
    b 0 * ‖odd a‖^2 - (inner ℂ (odd a) (T (odd a))).re
  simp only [map_add,inner_sub_left,inner_add_right,Complex.sub_re,Complex.add_re]
  rw [← even_odd_norm a]
  linarith

theorem indicator_hasSum (b : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ k : Mode d, ‖b (eigenvalue k)‖ ≤ M) (a : Fin d) :
    HasSum (fun k : Mode d => (b 0-b (eigenvalue k)) * ‖coeff (odd a) k‖^2)
      (pairing (pull a (indicator a)) (multiplier b M hM hb (indicator a))) := by
  have h := multiplier_reading (fun _ => 1) 1 (by norm_num) (fun _ => by norm_num) (odd a)
  have he : multiplier (fun _ => 1) 1 (by norm_num) (fun _ => by norm_num) (odd a) = odd a := by
    apply eq_of_coeff
    intro k
    rw [multiplier_coeff]
    norm_num
  rw [he] at h
  simp only [one_mul] at h
  have hself : pairing (odd a) (odd a) = ‖odd a‖^2 := by
    unfold pairing
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [hself] at h
  rw [indicator_reading]
  simpa only [sub_mul] using (h.mul_left (b 0)).sub (multiplier_reading b M hM hb (odd a))

private theorem odd_has_nonzero_coeff (a : Fin d) : ∃ k : Mode d, coeff (odd a) k ≠ 0 := by
  by_contra! h
  apply odd_nonzero a
  exact eq_of_coeff (fun k => by rw [h]; simp [coeff])

private theorem lambda_eq_roundSpectrum (hd : 2 ≤ d) (n : ℕ) :
    lambda d n = roundSpectrum 1 (d-2) n := by
  unfold lambda roundSpectrum
  rw [Nat.cast_sub hd]
  ring

theorem collar_signed_remainder (P : Polynomial ℝ) (hd : 2 ≤ d)
    (hpos : ∀ n, 0 < P.eval (lambda d n))
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ k : Mode d, ‖collarMultiplier P (eigenvalue k)‖ ≤ M)
    (a : Fin d) :
    let L := pairing (pull a (indicator a)) (multiplier (collarMultiplier P) M hM hb (indicator a))
    (P.natDegree = 0 → L = 0) ∧ (P.natDegree = 1 → 0 < L) ∧ (2 ≤ P.natDegree → L < 0) := by
  intro L
  let b := collarMultiplier P
  have hS := indicator_hasSum b M hM hb a
  change HasSum _ L at hS
  obtain ⟨k,hk⟩ := odd_has_nonzero_coeff a
  have hlk : 0 < eigenvalue k := lt_of_le_of_ne (eigenvalue_nonneg k)
    (fun h => hk (zero_mode_odd_coeff hd a k h.symm))
  have hbge (m : Mode d) : 0 < P.eval (eigenvalue m) := by rw [eigenvalue_exact]; exact hpos _
  have h₁ (hp : P.natDegree = 1) : ∀ t, 0 < t → 0 < b 0-b t := by
    intro t ht
    have hlim : Tendsto (lambda d) atTop atTop := by
      rw [funext (lambda_eq_roundSpectrum hd)]
      exact (roundSpectrum_facts 1 (d-2) (by norm_num)).2.2
    have hu (c : ℝ) : ∃ n, c < lambda d n := by
      have he := hlim.eventually (eventually_gt_atTop c)
      exact he.exists
    obtain ⟨ha,hμ,_⟩ := affine_coefficients_pos P (lambda d) (by simp [lambda]) hu hpos hp
    unfold b
    simp only [collarMultiplier,hp,ite_true,zero_add]
    exact sub_pos.mpr (div_lt_div_of_pos_left (pow_pos hμ 2) (mul_pos ha hμ)
      (mul_lt_mul_of_pos_left (lt_add_of_pos_left _ ht) ha))
  have h₂ (hp : 2 ≤ P.natDegree) : ∀ t, 0 < t → 0 < P.eval t → 0 < b t-b 0 := by
    intro t ht he
    have hn : P.natDegree ≠ 0 := by omega
    have hm : P.natDegree ≠ 1 := by omega
    simpa [b,collarMultiplier,hn,hm] using (div_pos (pow_pos ht 2) he)
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [← hS.tsum_eq]
    simp [b,collarMultiplier,h]
  · intro h
    rw [← hS.tsum_eq]
    apply hS.summable.tsum_pos ?_ k
    · exact mul_pos (h₁ h _ hlk) (sq_pos_of_pos (norm_pos_iff.mpr hk))
    · intro m
      by_cases hz : eigenvalue m = 0
      · simp [hz]
      · exact mul_nonneg (h₁ h _ (lt_of_le_of_ne (eigenvalue_nonneg m) (Ne.symm hz))).le (sq_nonneg _)
  · intro h
    have T := hS.neg
    apply neg_pos.mp
    rw [← T.tsum_eq]
    apply T.summable.tsum_pos ?_ k
    · rw [← neg_mul,neg_sub]
      exact mul_pos (h₂ h _ hlk (hbge k)) (sq_pos_of_pos (norm_pos_iff.mpr hk))
    · intro m
      by_cases hz : eigenvalue m = 0
      · simp [hz]
      · rw [← neg_mul,neg_sub]
        exact mul_nonneg (h₂ h _ (lt_of_le_of_ne (eigenvalue_nonneg m) (Ne.symm hz))
          (hbge m)).le (sq_nonneg _)

/-- North support is expressed a.e. so the opposite-support argument
acts on L² classes rather than arbitrary chosen representatives. -/
def supported (a : Fin d) (f : H) : Prop :=
  ∀ᵐ x ∂ν, mark a x.val ≤ 0 → f x = 0

theorem supported_pairing_zero (a : Fin d) (f g : H)
    (hf : supported a f) (hg : supported a g) : pairing (pull a f) g = 0 := by
  unfold pairing
  rw [L2.inner_def]
  have mp := (sphereAction_measurePreserving (mirror a)).quasiMeasurePreserving
  have h : (fun x : S => inner ℂ (pull a f x) (g x)) =ᵐ[ν] (fun _ : S => 0) := by
    filter_upwards [pull_ae a f,mp.ae hf,hg] with x hx ht hy
    by_cases hm : mark a x.val ≤ 0
    · simp [hy hm]
    · rw [hx,Function.comp_apply,ht (by rw [coord_mirror]; linarith)]
      simp
  rw [integral_congr_ae h,integral_zero]
  rfl

theorem weighted_pairing_roundL (a : Fin d) (f y z : H)
    (hy : (f,y) ∈ closure coreGraph) (hz : (y,z) ∈ closure coreGraph)
    (b c : ℝ → ℝ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hb : ∀ k : Mode d, ‖b (eigenvalue k)‖ ≤ M)
    (hc : ∀ k : Mode d, ‖c (eigenvalue k)‖ ≤ K)
    (A₀ A₁ A₂ : ℝ)
    (hrel : ∀ k : Mode d, (eigenvalue k)^2*c (eigenvalue k) =
      b (eigenvalue k) + A₀ + A₁*eigenvalue k + A₂*(eigenvalue k)^2) :
    pairing (pull a y) (multiplier c K hK hc y) =
      pairing (pull a f) (multiplier b M hM hb f +
        (A₀:ℂ) • f + (A₁:ℂ) • y + (A₂:ℂ) • z) := by
  have hy' := pull_preserves_graph a hy
  rw [graph_closure_exact] at hy hy' hz
  let B := completedBasis d
  have hcoord (u : H) (k : Mode d) : B.repr u k = coeff u k := by
    rw [HilbertBasis.repr_apply_apply,RoundBasis.completedBasis_apply]
  unfold pairing
  apply congrArg Complex.re
  rw [← B.repr.inner_map_map, ← B.repr.inner_map_map,lp.inner_eq_tsum,lp.inner_eq_tsum]
  congr 1
  funext k
  simp only [RCLike.inner_apply,hcoord,multiplier_coeff]
  have hL := hy k
  have hR := hy' k
  have hZ := hz k
  change coeff y k = _ * coeff f k at hL
  change coeff (pull a y) k = _ * coeff (pull a f) k at hR
  change coeff z k = _ * coeff y k at hZ
  change _ = inner ℂ (fullMode k) (multiplier b M hM hb f +
        (A₀:ℂ) • f + (A₁:ℂ) • y + (A₂:ℂ) • z) *
      (starRingEnd ℂ) (coeff (pull a f) k)
  simp only [inner_add_right,inner_smul_right]
  change _ = (coeff (multiplier b M hM hb f) k +
    (A₀:ℂ) * coeff f k + (A₁:ℂ) * coeff y k + (A₂:ℂ) * coeff z k) *
      (starRingEnd ℂ) (coeff (pull a f) k)
  rw [multiplier_coeff,hR,hZ,hL,map_mul,Complex.conj_ofReal]
  have hh := congrArg Complex.ofReal (hrel k)
  push_cast at hh
  linear_combination (coeff f k * (starRingEnd ℂ) (coeff (pull a f) k)) * hh

theorem collar_limit_of_graph (a : Fin d) (f y z : ℕ → H)
    (hy : ∀ n, (f n,y n) ∈ closure coreGraph)
    (hz : ∀ n, (y n,z n) ∈ closure coreGraph)
    (hf : ∀ n, supported a (f n)) (hyS : ∀ n, supported a (y n))
    (hzS : ∀ n, supported a (z n)) (ht : Tendsto f atTop (𝓝 (indicator a)))
    (b c : ℝ → ℝ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hb : ∀ k : Mode d, ‖b (eigenvalue k)‖ ≤ M)
    (hc : ∀ k : Mode d, ‖c (eigenvalue k)‖ ≤ K)
    (A₀ A₁ A₂ : ℝ)
    (hrel : ∀ k : Mode d, (eigenvalue k)^2*c (eigenvalue k) =
      b (eigenvalue k) + A₀ + A₁*eigenvalue k + A₂*(eigenvalue k)^2) :
    Tendsto (fun n => pairing (pull a (y n)) (multiplier c K hK hc (y n))) atTop
      (𝓝 (pairing (pull a (indicator a)) (multiplier b M hM hb (indicator a)))) := by
  have he (n : ℕ) := weighted_pairing_roundL a (f n) (y n) (z n) (hy n) (hz n)
    b c M K hM hK hb hc A₀ A₁ A₂ hrel
  have hzero₁ := fun n => supported_pairing_zero a (f n) (f n) (hf n) (hf n)
  have hzero₂ := fun n => supported_pairing_zero a (f n) (y n) (hf n) (hyS n)
  have hzero₃ := fun n => supported_pairing_zero a (f n) (z n) (hf n) (hzS n)
  have he' (n : ℕ) : pairing (pull a (y n)) (multiplier c K hK hc (y n)) =
      pairing (pull a (f n)) (multiplier b M hM hb (f n)) := by
    unfold pairing at he hzero₁ hzero₂ hzero₃ ⊢
    specialize he n
    rw [inner_add_right,inner_add_right,inner_add_right,
      inner_smul_right,inner_smul_right,inner_smul_right] at he
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,hzero₁ n,hzero₂ n,hzero₃ n,mul_zero,add_zero] at he
    exact he
  rw [show (fun n => pairing (pull a (y n)) (multiplier c K hK hc (y n))) =
    (fun n => pairing (pull a (f n)) (multiplier b M hM hb (f n))) from funext he']
  unfold pairing
  apply Complex.continuous_re.continuousAt.tendsto.comp
  exact Filter.Tendsto.inner (𝕜 := ℂ) ((pull a).continuous.continuousAt.tendsto.comp ht)
    ((multiplier b M hM hb).continuous.continuousAt.tendsto.comp ht)

private theorem lambda_tendsto (hd : 2 ≤ d) : Tendsto (lambda d) atTop atTop := by
  rw [funext (lambda_eq_roundSpectrum hd)]
  exact (roundSpectrum_facts 1 (d-2) (by norm_num)).2.2

private theorem affine_data (P : Polynomial ℝ) (hd : 2 ≤ d)
    (hpos : ∀ n, 0 < P.eval (lambda d n)) (hdegree : P.natDegree = 1) :
    0 < P.coeff 1 ∧ 0 < P.coeff 0 / P.coeff 1 ∧
      ∀ s, P.eval s = P.coeff 1 * (s + P.coeff 0 / P.coeff 1) := by
  apply affine_coefficients_pos P (lambda d) (by simp [lambda]) (fun c => ?_) hpos hdegree
  exact ((lambda_tendsto hd).eventually (eventually_gt_atTop c)).exists

private theorem uniform_of_eventual_norm (g : ℕ → ℝ) (M : ℝ)
    (h : ∀ᶠ n in atTop, ‖g n‖ ≤ M) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ‖g n‖ ≤ K := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let G := fun n => ‖g n‖
  let K := (Finset.range (N+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ G
  have hK (n : ℕ) : ‖g n‖ ≤ max M K := by
    by_cases hn : N ≤ n
    · exact (hN n hn).trans (le_max_left _ _)
    · exact (Finset.le_sup' G (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  exact ⟨_,(norm_nonneg (g 0)).trans (hK 0),hK⟩

theorem inverse_bound (P : Polynomial ℝ) (hd : 2 ≤ d)
    (hpos : ∀ n, 0 < P.eval (lambda d n)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : Mode d, ‖(P.eval (eigenvalue k))⁻¹‖ ≤ K := by
  by_cases h0 : P.natDegree = 0
  · let q := (P.coeff 0)⁻¹
    refine ⟨‖q‖,norm_nonneg _,fun k => ?_⟩
    have h : P.eval (eigenvalue k) = P.coeff 0 := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero h0,Polynomial.eval_C]
    rw [h]
  · have hn : P ≠ 0 := fun he => h0 (by simp [he])
    have hp : 0 < P.degree := by
      rw [Polynomial.degree_eq_natDegree hn]
      exact_mod_cast (Nat.pos_of_ne_zero h0)
    have ht : Tendsto (fun x => |P.eval x|) atTop atTop :=
      (Polynomial.abs_tendsto_atTop_iff P).mpr hp
    have he : ∀ᶠ n in atTop, ‖(P.eval (lambda d n))⁻¹‖ ≤ 1 := by
      filter_upwards [(ht.comp (lambda_tendsto hd)).eventually (eventually_ge_atTop 1)] with n hy
      change 1 ≤ |P.eval (lambda d n)| at hy
      rw [abs_of_pos (hpos n)] at hy
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpos n).le)]
      exact inv_le_one_of_one_le₀ hy
    obtain ⟨K,hK,hb⟩ := uniform_of_eventual_norm (fun n => (P.eval (lambda d n))⁻¹) 1 he
    exact ⟨K,hK,fun k => by rw [eigenvalue_exact]; exact hb _⟩

theorem remainder_bound (P : Polynomial ℝ) (hd : 2 ≤ d)
    (hpos : ∀ n, 0 < P.eval (lambda d n)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : Mode d, ‖collarMultiplier P (eigenvalue k)‖ ≤ M := by
  rcases Nat.eq_zero_or_pos P.natDegree with h | h
  · refine ⟨0,le_rfl,fun k => ?_⟩
    simp [collarMultiplier,h]
  by_cases h1 : P.natDegree = 1
  · obtain ⟨ha,hμ,_⟩ := affine_data P hd hpos h1
    let a := P.coeff 1
    let μ := P.coeff 0 / P.coeff 1
    refine ⟨μ^2 / (a*μ), div_nonneg (sq_nonneg _) (mul_nonneg ha.le hμ.le), fun k => ?_⟩
    simp only [collarMultiplier,h1,ite_true]
    change ‖μ^2 / (a*(eigenvalue k+μ))‖ ≤ μ^2 / (a*μ)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg ha.le
      (add_nonneg (eigenvalue_nonneg k) hμ.le)))]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos ha hμ)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (eigenvalue_nonneg k)) ha.le)
  · obtain ⟨M,hM⟩ := higher_degree_multiplier_bounded P (lambda d) (lambda_tendsto hd) hpos (by omega)
    exact ⟨M,(norm_nonneg _).trans (hM 0),fun k => by rw [eigenvalue_exact]; apply hM⟩

theorem polynomial_remainder (P : Polynomial ℝ) (hd : 2 ≤ d)
    (hpos : ∀ n, 0 < P.eval (lambda d n)) :
    ∃ A₀ A₁ A₂ : ℝ, ∀ k : Mode d,
      (eigenvalue k)^2 * (P.eval (eigenvalue k))⁻¹ = collarMultiplier P (eigenvalue k) +
        A₀ + A₁ * eigenvalue k + A₂*(eigenvalue k)^2 := by
  by_cases h0 : P.natDegree = 0
  · refine ⟨0,0,(P.coeff 0)⁻¹,fun k => ?_⟩
    have hc : P.eval (eigenvalue k) = P.coeff 0 := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero h0,Polynomial.eval_C]
    rw [hc]
    simp [collarMultiplier,h0,mul_comm]
  by_cases h1 : P.natDegree = 1
  · obtain ⟨ha,hμ,he⟩ := affine_data P hd hpos h1
    let a := P.coeff 1
    let μ := P.coeff 0 / P.coeff 1
    refine ⟨-μ/a,a⁻¹,0,fun k => ?_⟩
    rw [he]
    simp only [collarMultiplier,h1,ite_true]
    change (eigenvalue k)^2 * (a*(eigenvalue k+μ))⁻¹ =
      μ^2/(a*(eigenvalue k+μ)) + -μ/a + a⁻¹*eigenvalue k + 0*(eigenvalue k)^2
    rw [← div_eq_mul_inv,affine_remainder a μ _ ha.ne'
      (add_pos_of_nonneg_of_pos (eigenvalue_nonneg k) hμ).ne']
    ring
  · refine ⟨0,0,0,fun k => ?_⟩
    simp [collarMultiplier,h0,h1,div_eq_mul_inv]

/-- The local polynomial disappears against opposite supports. What
remains converges to the true round indicator reading, of strict sign
only on the stated massive family. -/
theorem actual_collar_test (P : Polynomial ℝ) (hd : 2 ≤ d)
    (hpos : ∀ n, 0 < P.eval (lambda d n)) (a : Fin d) (f y z : ℕ → H)
    (hy : ∀ n, (f n,y n) ∈ closure coreGraph)
    (hz : ∀ n, (y n,z n) ∈ closure coreGraph)
    (hf : ∀ n, supported a (f n)) (hyS : ∀ n, supported a (y n))
    (hzS : ∀ n, supported a (z n)) (ht : Tendsto f atTop (𝓝 (indicator a))) :
    ∃ (K : ℝ) (hK : 0 ≤ K) (hc : ∀ k : Mode d, ‖(P.eval (eigenvalue k))⁻¹‖ ≤ K)
      (limit : ℝ),
      Tendsto (fun n => pairing (pull a (y n)) (multiplier (fun t => (P.eval t)⁻¹) K hK hc (y n)))
        atTop (𝓝 limit) ∧
      (P.natDegree = 0 → limit = 0) ∧ (P.natDegree = 1 → 0 < limit) ∧
      (2 ≤ P.natDegree → limit < 0) := by
  obtain ⟨K,hK,hc⟩ := inverse_bound P hd hpos
  obtain ⟨M,hM,hb⟩ := remainder_bound P hd hpos
  obtain ⟨A₀,A₁,A₂,hrel⟩ := polynomial_remainder P hd hpos
  exact ⟨K,hK,hc,_,collar_limit_of_graph a f y z hy hz hf hyS hzS ht _
    (fun t => (P.eval t)⁻¹) M K hM hK hb hc A₀ A₁ A₂ hrel,
    collar_signed_remainder P hd hpos M hM hb a⟩

end
end FieldTheory.Scalar.RoundCollar
end

section
/-! The actual smooth northern collar and its L² convergence. -/
namespace FieldTheory.Scalar.RoundCutoff

open Set Filter MeasureTheory
open FieldTheory.Scalar.RoundCollar FieldTheory.Scalar.FoldEnergy
open FieldTheory.Vacuum.PolynomialSymmetry
open scoped Topology ContDiff

noncomputable section
variable {d : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "S" => Sphere A
local notation "ν" => roundMeasure (E := A)
local notation "H" => Lp ℂ 2 ν

def cutoff (a : Fin d) (n : ℕ) (x : A) : ℂ :=
  Real.smoothTransition (((n:ℝ)+1)*mark a x-1)

theorem cutoff_smooth (a : Fin d) (n : ℕ) : ContDiff ℝ ∞ (cutoff a n) := by
  refine Complex.ofRealCLM.contDiff.comp ?_
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul (mark a).contDiff).sub contDiff_const)

theorem cutoff_zero_on_guard (a : Fin d) (n : ℕ) {x : A}
    (hx : ((n:ℝ)+1)*mark a x < 1) : cutoff a n x = 0 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.le),Complex.ofReal_zero]

theorem cutoff_germ_zero (a : Fin d) (n : ℕ) (x : A) (hx : mark a x ≤ 0) :
    cutoff a n =ᶠ[𝓝 x] (0 : A → ℂ) := by
  have ho : IsOpen {y : A | ((n:ℝ)+1)*mark a y < 1} :=
    isOpen_lt ((mark a).continuous.const_mul _) continuous_const
  have hm : ((n:ℝ)+1)*mark a x < 1 :=
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans_lt zero_lt_one
  filter_upwards [ho.mem_nhds hm] with y hy
  exact cutoff_zero_on_guard a n hy

def cutoffMap (a : Fin d) (n : ℕ) : C(S,ℂ) :=
  ⟨fun x => cutoff a n x.val, (cutoff_smooth a n).continuous.comp continuous_subtype_val⟩

def cutoffLp (a : Fin d) (n : ℕ) : H := ContinuousMap.toLp 2 ν ℂ (cutoffMap a n)

theorem cutoff_ae (a : Fin d) (n : ℕ) :
    cutoffLp a n =ᵐ[ν] fun x : S => cutoff a n x.val :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) (cutoffMap a n)

theorem cutoff_supported (a : Fin d) (n : ℕ) : supported a (cutoffLp a n) := by
  filter_upwards [cutoff_ae a n] with x hh hx
  rw [hh]
  exact cutoff_zero_on_guard a n
    ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans_lt zero_lt_one)

private theorem cutoff_eventual (a : Fin d) (x : S) :
    ∀ᶠ n in atTop, cutoff a n x.val = (north a).indicator (fun _ : S => (1:ℂ)) x := by
  by_cases h : x ∈ north a
  · change 0 < mark a x.val at h
    have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hnat.eventually (eventually_ge_atTop (2 / mark a x.val))] with n hn
    have hg := (div_le_iff₀ h).mp hn
    have hi : 1 ≤ ((n:ℝ)+1)*mark a x.val-1 := by nlinarith
    have hnorth : x ∈ north a := h
    rw [Set.indicator_of_mem hnorth,cutoff,Real.smoothTransition.one_of_one_le hi,Complex.ofReal_one]
  · have hle : mark a x.val ≤ 0 := not_lt.mp h
    exact Eventually.of_forall fun n => by
      rw [Set.indicator_of_notMem h]
      exact cutoff_zero_on_guard a n
        ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hle).trans_lt zero_lt_one)

private theorem sq_integral (f : H) : ‖f‖^2 = ∫ x : S, ‖f x‖^2 ∂ν := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [RCLike.inner_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  rw [integral_complex_ofReal] at h
  have hr := congrArg Complex.re h
  simpa [← Complex.ofReal_pow] using hr

theorem cutoff_tendsto (a : Fin d) :
    Tendsto (cutoffLp a) atTop (𝓝 (indicator a)) := by
  let g : ℕ → S → ℝ := fun n x => ‖cutoff a n x.val -
    (north a).indicator (fun _ : S => (1:ℂ)) x‖^2
  have me : Measurable ((north a).indicator (fun _ : S => (1:ℂ))) :=
    measurable_const.indicator (north_open a).measurableSet
  have he : Tendsto (fun n => ∫ x, g n x ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero (α := S) (G := ℝ) (μ := ν)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const 1) (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact (((cutoffMap a n).continuous.measurable.sub me).norm.pow_const 2).aestronglyMeasurable
    · unfold g
      have hlow := Real.smoothTransition.nonneg (((n:ℝ)+1)*mark a x.val-1)
      have hhigh := Real.smoothTransition.le_one (((n:ℝ)+1)*mark a x.val-1)
      by_cases hx : x ∈ north a
      · rw [Set.indicator_of_mem hx,cutoff,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
          Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,sq_abs]
        nlinarith [mul_nonneg (sub_nonneg.mpr hhigh) hlow]
      · rw [Set.indicator_of_notMem hx,sub_zero,cutoff,Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,sq_abs]
        nlinarith [mul_nonneg (sub_nonneg.mpr hhigh) hlow]
    · apply tendsto_const_nhds.congr'
      filter_upwards [cutoff_eventual a x] with n hn
      simp [g,hn]
  have hread (n : ℕ) : ‖cutoffLp a n-indicator a‖^2 = ∫ x, g n x ∂ν := by
    rw [sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (cutoffLp a n) (indicator a),cutoff_ae a n,indicator_ae a] with x h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃]
  have hlim : Tendsto (fun n => ‖cutoffLp a n-indicator a‖^2) atTop (𝓝 0) := by simpa only [hread] using he
  have hnorm : Tendsto (fun n => ‖cutoffLp a n-indicator a‖) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    change Tendsto (fun n => Real.sqrt (‖cutoffLp a n-indicator a‖^2)) atTop (𝓝 (Real.sqrt 0)) at h
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact hnorm

end
end FieldTheory.Scalar.RoundCutoff
end
