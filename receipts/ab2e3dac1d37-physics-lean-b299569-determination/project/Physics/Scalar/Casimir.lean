import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Physics.Analysis.Symmetry
import Physics.Scalar.Rotations

section
/-! Reflection positivity as comparison of two quadratic variational
problems. Folding an odd competitor to an even competitor preserves its
energy and pairs it against the even source. The comparison uses neither
a boundary flux nor the values of a Green kernel. -/

namespace FieldTheory.Scalar.ReflectionFold

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

section Cut

noncomputable def smoothSign (ε t : ℝ) : ℝ := t / Real.sqrt (t^2 + ε^2)

theorem smoothSign_zero_sq (t : ℝ) (ht : t ≠ 0) : smoothSign 0 t ^ 2 = 1 := by
  rw [smoothSign]
  simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero,
    Real.sqrt_sq_eq_abs, div_pow, sq_abs]
  exact div_self (pow_ne_zero 2 ht)

end Cut
end FieldTheory.Scalar.ReflectionFold
end

section
/-! The marked equator itself contributes no energy integral. The two
source pairings meet by support, not by a boundary-value calculation. -/

namespace FieldTheory.Scalar.RoundFold

open Set MeasureTheory
open FieldTheory.Vacuum.PolynomialSymmetry FieldTheory.Scalar.ReflectionFold
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The round measure is induced by sectors of ambient volume; a sector
over a linear equator lies in the same zero-volume hyperplane. -/
theorem equator_null (mark : E →L[ℝ] ℝ) (hne : mark ≠ 0) :
    (roundMeasure : Measure (Sphere E)) {x | mark x.val = 0} = 0 := by
  have hclosed : IsClosed ({x | mark x.val = 0} : Set (Sphere E)) :=
    isClosed_singleton.preimage (mark.continuous.comp continuous_subtype_val)
  rw [roundMeasure, Measure.toSphere_apply' _ hclosed.measurableSet]
  apply mul_eq_zero.mpr
  right
  apply measure_mono_null (t := (mark.toLinearMap.ker : Set E))
  · rintro _ ⟨r,_, y, ⟨x,hx,rfl⟩, rfl⟩
    change mark (r • x.val) = 0
    change mark x.val = 0 at hx
    rw [map_smul, hx, smul_zero]
  · apply Measure.addHaar_submodule
    intro h
    apply hne
    ext x
    exact LinearMap.mem_ker.mp (h.symm ▸ Submodule.mem_top)

theorem ae_mark_ne_zero (mark : E →L[ℝ] ℝ) (hne : mark ≠ 0) :
    ∀ᵐ x ∂(roundMeasure : Measure (Sphere E)), mark x.val ≠ 0 :=
  ae_iff.mpr (by simpa only [not_ne_iff] using equator_null mark hne)

end FieldTheory.Scalar.RoundFold
end

section
/-! The fold can be performed within the polynomial core. Iterating
`s ↦ s(3-s²)/2` avoids both a nonpolynomial square-root and an
antiderivative normalization. -/
namespace FieldTheory.Scalar.PolynomialFold
open Filter Polynomial MeasureTheory Set
open scoped Topology

noncomputable section

def squeeze (x : ℝ) : ℝ := x * (3-x^2)/2
def slope (x : ℝ) : ℝ := 3/2*(1-x^2)

def signIter : ℕ → ℝ → ℝ
  | 0 => id
  | n+1 => fun x => squeeze (signIter n x)

def foldPolynomial : ℕ → Polynomial ℝ
  | 0 => X
  | n+1 => C (1/2) * (foldPolynomial n * (C 3 - (foldPolynomial n)^2))

theorem foldPolynomial_eval (n : ℕ) (x : ℝ) :
    (foldPolynomial n).eval x = signIter n x := by
  induction n with
  | zero => simp [foldPolynomial,signIter]
  | succ n ih =>
    simp only [foldPolynomial,signIter,eval_mul,eval_C,eval_sub,eval_pow,ih,squeeze]
    ring

def weightedSlope : ℕ → ℝ → ℝ
  | 0 => id
  | n+1 => fun x => slope (signIter n x)*weightedSlope n x

theorem signIter_odd (n : ℕ) (x : ℝ) : signIter n (-x) = -signIter n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [signIter,ih,squeeze]; ring

theorem weightedSlope_odd (n : ℕ) (x : ℝ) : weightedSlope n (-x) = -weightedSlope n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [weightedSlope,signIter_odd,ih,slope]

theorem squeeze_bounds {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    x ≤ squeeze x ∧ squeeze x ≤ 1 ∧ 0 ≤ slope x := by
  have hsq : x^2 ≤ 1 := by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  have hsq' := mul_nonneg h₀ (sub_nonneg.mpr hsq)
  have h := mul_nonneg (sq_nonneg (1-x)) (show 0 ≤ x+2 by linarith)
  unfold squeeze slope
  constructor
  · linarith
  constructor <;> linarith

theorem iter_bounds {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) (n : ℕ) :
    x ≤ signIter n x ∧ signIter n x ≤ 1 ∧
      0 ≤ weightedSlope n x ∧ weightedSlope n x ≤ signIter n x := by
  induction n with
  | zero => exact ⟨le_rfl,h₁,h₀,le_rfl⟩
  | succ n ih =>
    obtain ⟨hlo,hhi,hdlo,hdhi⟩ := ih
    have ha := h₀.trans hlo
    obtain ⟨hl,hu,hd⟩ := squeeze_bounds ha hhi
    refine ⟨hlo.trans hl,hu,mul_nonneg hd hdlo,?_⟩
    change slope (signIter n x)*weightedSlope n x ≤ squeeze (signIter n x)
    apply (mul_le_mul_of_nonneg_left hdhi hd).trans
    unfold squeeze slope
    nlinarith [mul_nonneg ha (sq_nonneg (signIter n x))]

/-- On the positive half interval the cutoff converges to one. The limit
is fixed by the squeezing polynomial; the initial positive value excludes
the other admissible fixed point. -/
theorem signIter_tendsto_pos {x : ℝ} (h₀ : 0 < x) (h₁ : x ≤ 1) :
    Tendsto (fun n => signIter n x) atTop (𝓝 1) := by
  have mono : Monotone (fun n => signIter n x) := monotone_nat_of_le_succ fun n =>
    (squeeze_bounds (h₀.le.trans (iter_bounds h₀.le h₁ n).1)
      (iter_bounds h₀.le h₁ n).2.1).1
  have hb : BddAbove (range fun n => signIter n x) :=
    ⟨1, fun z ⟨n,hn⟩ => hn ▸ (iter_bounds h₀.le h₁ n).2.1⟩
  let y := ⨆ n, signIter n x
  have hy : Tendsto (fun n => signIter n x) atTop (𝓝 y) := tendsto_atTop_ciSup mono hb
  have hxy : x ≤ y := le_ciSup hb 0
  have hy1 : y ≤ 1 := ciSup_le fun n => (iter_bounds h₀.le h₁ n).2.1
  have hs : Continuous squeeze := by unfold squeeze; fun_prop
  have hm : Tendsto (fun n => signIter (n+1) x) atTop (𝓝 (squeeze y)) :=
    (hs.continuousAt.tendsto.comp hy)
  have hf : y = squeeze y := tendsto_nhds_unique (hy.comp (tendsto_add_atTop_nat 1)) hm
  have hp : y*(y^2-1) = 0 := by unfold squeeze at hf; nlinarith
  have hz := (mul_eq_zero.mp hp).resolve_left (h₀.trans_le hxy).ne'
  have hres : y = 1 := by nlinarith [mul_nonneg (h₀.trans_le hxy).le (sub_nonneg.mpr hy1)]
  simpa [hres] using hy

theorem weightedSlope_tendsto_pos {x : ℝ} (h₀ : 0 < x) (h₁ : x ≤ 1) :
    Tendsto (fun n => weightedSlope n x) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).1
  have hc : Continuous slope := by unfold slope; fun_prop
  have h := hc.continuousAt.tendsto.comp (signIter_tendsto_pos h₀ h₁)
  have h0 : slope 1 = 0 := by norm_num [slope]
  rw [h0] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : ℕ => 0) (h := fun n => slope (signIter n x)) tendsto_const_nhds h
  · intro n
    exact (iter_bounds h₀.le h₁ (n+1)).2.2.1
  · intro n
    change slope (signIter n x)*weightedSlope n x ≤ slope (signIter n x)
    have hb := iter_bounds h₀.le h₁ n
    exact mul_le_of_le_one_right (squeeze_bounds (h₀.le.trans hb.1) hb.2.1).2.2
      (hb.2.2.2.trans hb.2.1)

theorem abs_iter_bounds {x : ℝ} (h : |x| ≤ 1) (n : ℕ) :
    |signIter n x| ≤ 1 ∧ |weightedSlope n x| ≤ 1 := by
  have H := iter_bounds (abs_nonneg x) h n
  have hs : 0 ≤ signIter n |x| := (abs_nonneg x).trans H.1
  have hp : |(signIter n |x|)| ≤ 1 := by rw [abs_of_nonneg hs]; exact H.2.1
  have hq : |(weightedSlope n |x|)| ≤ 1 := by
    rw [abs_of_nonneg H.2.2.1]
    exact H.2.2.2.trans H.2.1
  rcases le_or_gt 0 x with hn | hn
  · rw [abs_of_nonneg hn] at hp hq
    exact ⟨hp,hq⟩
  · rw [abs_of_neg hn,signIter_odd,abs_neg] at hp
    rw [abs_of_neg hn,weightedSlope_odd,abs_neg] at hq
    exact ⟨hp,hq⟩

theorem signIter_tendsto {x : ℝ} (hx : x ≠ 0) (h : |x| ≤ 1) :
    Tendsto (fun n => signIter n x) atTop (𝓝 (ReflectionFold.smoothSign 0 x)) := by
  have hs : ReflectionFold.smoothSign 0 x = x / |x| := by
    simp [ReflectionFold.smoothSign,Real.sqrt_sq_eq_abs]
  rw [hs]
  rcases lt_or_gt_of_ne hx with hn | hp
  · have h0 : 0 < -x := neg_pos.mpr hn
    have h1 : -x ≤ 1 := by rwa [abs_of_neg hn] at h
    have H := (signIter_tendsto_pos h0 h1).neg
    simp only [signIter_odd, neg_neg] at H
    have hneg : x / |x| = -1 := by
      rw [abs_of_neg hn]
      field_simp
    rwa [hneg]
  · rw [abs_of_pos hp,div_self hx]
    exact signIter_tendsto_pos hp (by rwa [abs_of_pos hp] at h)

theorem weightedSlope_tendsto {x : ℝ} (hx : x ≠ 0) (h : |x| ≤ 1) :
    Tendsto (fun n => weightedSlope n x) atTop (𝓝 0) := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · have H := (weightedSlope_tendsto_pos (neg_pos.mpr hn)
      (by rwa [abs_of_neg hn] at h)).neg
    simpa only [weightedSlope_odd, neg_neg, neg_zero] using H
  · exact weightedSlope_tendsto_pos hp (by rwa [abs_of_pos hp] at h)

theorem signIter_continuous (n : ℕ) : Continuous (signIter n) := by
  have h : signIter n = (foldPolynomial n).eval := funext fun t => (foldPolynomial_eval n t).symm
  rw [h]
  exact Polynomial.continuous _

theorem weightedSlope_continuous (n : ℕ) : Continuous (weightedSlope n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    have h : Continuous slope := by unfold slope; fun_prop
    exact (h.comp (signIter_continuous n)).mul ih

open FieldTheory.Vacuum.PolynomialSymmetry
open ReflectionFold RoundFold

section PolynomialParity

variable {d : ℕ}
local notation "P" => MvPolynomial (Fin d) ℂ

/-- Flip a single marked coordinate, retaining all tangential coordinates. -/
def flip (a : Fin d) : P →ₐ[ℂ] P :=
  MvPolynomial.aeval (fun i => if i=a then -MvPolynomial.X i else MvPolynomial.X i)

private theorem dvd_difference (a : Fin d) (p : P) :
    MvPolynomial.X a ∣ p-flip a p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [flip]
  | add p q hp hq =>
    rw [map_add,show p+q-(flip a p+flip a q) = (p-flip a p)+(q-flip a q) by ring]
    exact dvd_add hp hq
  | mul_X p i hp =>
    by_cases h : i=a
    · subst i
      rw [map_mul,show flip a (MvPolynomial.X a) = -MvPolynomial.X a by simp [flip]]
      refine ⟨p+flip a p,?_⟩
      ring
    · rw [map_mul,show flip a (MvPolynomial.X i) = MvPolynomial.X i by simp [flip,h],
        ← sub_mul]
      exact dvd_mul_of_dvd_left hp _

/-- Every odd projection is divisible by the marked coordinate.
There is no smooth division across the equator to justify. -/
theorem odd_projection_factors (a : Fin d) (p : P) :
    ∃ q : P, (1/2 : ℂ) • (p-flip a p) = MvPolynomial.X a * q := by
  obtain ⟨q,hq⟩ := dvd_difference a p
  refine ⟨(1/2 : ℂ) • q,?_⟩
  rw [hq]
  exact (mul_smul_comm _ _ _).symm

end PolynomialParity

end
end FieldTheory.Scalar.PolynomialFold
end

section
/-! The exact polynomial folded-competitor rule for the actual coordinate
rotation fields. -/
namespace FieldTheory.Scalar.FoldCasimir

open MvPolynomial
open FieldTheory.Vacuum.PolynomialDensity
open FieldTheory.Scalar.PolynomialFold
open RotationCore
open scoped BigOperators

noncomputable section
variable {d : ℕ}
local notation "P" => Pol ℂ d

/-- Substitute the coordinate X_a into the cubic sign iteration directly. -/
def polySign (a : Fin d) : ℕ → P
  | 0 => X a
  | n+1 => C (1/2) * (polySign a n * (C 3 - (polySign a n)^2))

def folded (a : Fin d) (n : ℕ) (q : P) : P := polySign a n * (X a * q)

theorem polySign_eval (a : Fin d) (n : ℕ) (x : Fin d → ℝ) :
    MvPolynomial.eval (fun j => (x j : ℂ)) (polySign a n) = (signIter n (x a) : ℂ) := by
  induction n with
  | zero => simp [polySign,signIter]
  | succ n ih =>
    simp only [polySign,signIter,squeeze,map_mul,map_sub,map_pow,eval_C,ih,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow]
    push_cast
    ring

private theorem rotation_const (i j : Fin d) (c : ℂ) : rotation i j (C c : P) = 0 := by
  simp [rotation_apply]

/-- The derivative of the cubic iteration is checked inside the angular
polynomial algebra; no PDE assertion is imported into this reduction. -/
theorem polySign_rotation_succ (a i j : Fin d) (n : ℕ) :
    rotation i j (polySign a (n+1)) = (C (3/2) * (1-(polySign a n)^2)) *
      rotation i j (polySign a n) := by
  simp only [polySign, Derivation.leibniz, smul_eq_mul, rotation_const, mul_zero, add_zero,
    map_sub, pow_two]
  simp only [zero_sub]
  have he : (C (3/2) : P) = C (1/2) * C 3 := by rw [← map_mul]; congr 1; norm_num
  rw [he]
  rw [show (C (3:ℂ):P) = 3 from map_ofNat C 3]
  ring

def ev (x : Fin d → ℝ) : P →+* ℂ := MvPolynomial.eval (fun k => (x k : ℂ))

theorem polySign_weighted_rotation (a i j : Fin d) (n : ℕ) (x : Fin d → ℝ) :
    (x a : ℂ) * ev x (rotation i j (polySign a n)) =
      (weightedSlope n (x a) : ℂ) * ev x (rotation i j (X a : P)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [polySign_rotation_succ]
    unfold ev at ih ⊢
    simp only [map_mul,map_sub,map_one,map_pow,eval_C,polySign_eval,weightedSlope,
      PolynomialFold.slope,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_pow]
    push_cast
    rw [show (x a : ℂ) * ((3/2:ℂ) * (1-(signIter n (x a) : ℂ)^2) *
         MvPolynomial.eval (fun k => (x k : ℂ)) (rotation i j (polySign a n))) =
       ((3/2:ℂ) * (1-(signIter n (x a) : ℂ)^2)) *
        ((x a : ℂ) * MvPolynomial.eval (fun k => (x k : ℂ)) (rotation i j (polySign a n))) by ring,
      ih]
    ring

/-- Exact angular derivative of the even folded competitor at every
ambient point. Its only extra term is the checked vanishing weighted slope. -/
theorem folded_rotation_eval (a i j : Fin d) (n : ℕ) (q : P) (x : Fin d → ℝ) :
    ev x (rotation i j (folded a n q)) =
      (signIter n (x a) : ℂ) * ev x (rotation i j (X a * q)) +
      (weightedSlope n (x a) : ℂ) * (ev x (rotation i j (X a : P)) * ev x q) := by
  unfold ev
  rw [folded,Derivation.leibniz]
  simp only [smul_eq_mul,map_add,map_mul,polySign_eval,eval_X]
  change _ = (signIter n (x a):ℂ) * ev x (rotation i j (X a*q)) +
    (weightedSlope n (x a):ℂ) * (ev x (rotation i j (X a)) * ev x q)
  change (signIter n (x a):ℂ) * ev x (rotation i j (X a*q)) +
    ((x a : ℂ) * ev x q) * ev x (rotation i j (polySign a n)) = _
  rw [show (x a : ℂ) * ev x q * ev x (rotation i j (polySign a n)) =
    ((x a : ℂ) * ev x (rotation i j (polySign a n))) * ev x q by ring,
    polySign_weighted_rotation]
  ring

open FieldTheory.Vacuum.PolynomialSymmetry FieldTheory.Scalar.RoundFold FieldTheory.Scalar.ReflectionFold
open MeasureTheory Filter
open scoped Topology

/-- Squared magnitudes, rather than signed real squares, give the same
dominated fold limit for complex spherical polynomials. -/
theorem round_complex_component_limit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (mark : E →L[ℝ] ℝ) (hne : mark ≠ 0) (hm : ∀ x : Sphere E, |mark x.val| ≤ 1)
    (f g : C(Sphere E, ℂ)) :
    Tendsto (fun n => ∫ x, ‖(signIter n (mark x.val) : ℂ)*f x +
      (weightedSlope n (mark x.val) : ℂ)*g x‖^2 ∂roundMeasure)
      atTop (𝓝 (∫ x, ‖f x‖^2 ∂roundMeasure)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => (‖f x‖+‖g x‖)^2)
  · intro n
    have h : Continuous (fun x : Sphere E => mark x.val) :=
      mark.continuous.comp continuous_subtype_val
    have hs := Complex.continuous_ofReal.comp ((signIter_continuous n).comp h)
    have hw := Complex.continuous_ofReal.comp ((weightedSlope_continuous n).comp h)
    exact (((hs.mul f.continuous).add (hw.mul g.continuous)).norm.pow 2).aestronglyMeasurable
  · exact ((f.continuous.norm.add g.continuous.norm).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · intro n
    exact Eventually.of_forall fun x => by
      have hb := abs_iter_bounds (hm x) n
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      calc
        _ ≤ ‖(signIter n (mark x.val) : ℂ)*f x‖ +
          ‖(weightedSlope n (mark x.val) : ℂ)*g x‖ := norm_add_le ..
        _ ≤ _ := by
          simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
          exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hb.1)
            (mul_le_of_le_one_left (norm_nonneg _) hb.2)
  · filter_upwards [ae_mark_ne_zero mark hne] with x hx
    have hs := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (signIter_tendsto hx (hm x))).mul_const (f x)
    have hw := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (weightedSlope_tendsto hx (hm x))).mul_const (g x)
    have h := ((hs.add hw).norm).pow 2
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, smoothSign_zero_sq _ hx] using h

end
end FieldTheory.Scalar.FoldCasimir
end

section
/-! Folding preserves each part of the actual round massive energy in
the limit. This calculation stays on the polynomial core. -/
namespace FieldTheory.Scalar.FoldEnergy

open FieldTheory.Vacuum.PolynomialSymmetry FieldTheory.Vacuum.PolynomialDensity
open FieldTheory.Scalar.FoldCasimir FieldTheory.Scalar.PolynomialFold FieldTheory.Scalar.RotationEnergy
open FieldTheory.Scalar.PolynomialSpectrum FieldTheory.Scalar.RotationCore
open MeasureTheory Filter MvPolynomial
open scoped Topology

noncomputable section
variable {d : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "S" => Sphere A
local notation "ν" => roundMeasure (E := A)
local notation "P" => Pol ℂ d
local notation "E" => roundCore ν

def mark (a : Fin d) : A →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) a

theorem mark_ne (a : Fin d) : mark a ≠ 0 := by
  intro h
  have hh := congrFun (congrArg DFunLike.coe h) ((EuclideanSpace.equiv (Fin d) ℝ).symm (Pi.single a 1))
  change (Pi.single (M := fun _ : Fin d => ℝ) a (1:ℝ)) a = 0 at hh
  simp at hh

theorem mark_bound (a : Fin d) (x : S) : |mark a x.val| ≤ 1 := by
  have h := mem_sphere_zero_iff_norm.mp x.property
  change |(EuclideanSpace.equiv (Fin d) ℝ) x.val a| ≤ 1
  have hh : ‖x.val‖^2 = ∑ j, ((EuclideanSpace.equiv (Fin d) ℝ) x.val j)^2 :=
    EuclideanSpace.real_norm_sq_eq x.val
  have hs : ((EuclideanSpace.equiv (Fin d) ℝ) x.val a)^2 ≤
      ∑ j, ((EuclideanSpace.equiv (Fin d) ℝ) x.val j)^2 :=
    Finset.single_le_sum (f := fun j => ((EuclideanSpace.equiv (Fin d) ℝ) x.val j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ a)
  rw [← hh,h] at hs
  exact (sq_le_sq.mp hs).trans_eq (by norm_num)

def poly (p : P) : C(S, ℂ) := FieldTheory.Vacuum.PolynomialDensity.eval (roundCoord ℂ d 1) p

def core (p : P) : E := (evalL2 ν (roundCoord ℂ d 1)).rangeRestrict p

theorem poly_apply (p : P) (x : S) :
    poly p x = ev (EuclideanSpace.equiv (Fin d) ℝ x.val) p := by
  rw [poly,FieldTheory.Vacuum.PolynomialDensity.eval_apply]
  rfl

theorem norm_core_sq (p : P) : ‖core p‖^2 = ∫ x, ‖poly p x‖^2 ∂ν := by
  have hp := ContinuousMap.inner_toLp ν (poly p) (poly p)
  change inner ℂ (core p) (core p) = _ at hp
  rw [inner_self_eq_norm_sq_to_K] at hp
  simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at hp
  rw [integral_complex_ofReal] at hp
  have h := congrArg Complex.re hp
  simpa [← Complex.ofReal_pow] using h

theorem folded_norm_limit (a : Fin d) (q : P) :
    Tendsto (fun n => ‖core (folded a n q)‖^2) atTop (𝓝 (‖core (X a*q)‖^2)) := by
  have h := round_complex_component_limit (mark a) (mark_ne a) (mark_bound a)
    (poly (X a*q)) (0 : C(S,ℂ))
  simp only [norm_core_sq]
  have hf (n : ℕ) (x : S) : poly (folded a n q) x =
      (signIter n (mark a x.val) : ℂ) * poly (X a*q) x := by
    simp [poly_apply,folded,ev,polySign_eval,mark]
  simp only [hf]
  simpa using h

theorem folded_rotation_norm_limit (a i j : Fin d) (q : P) :
    Tendsto (fun n => ‖roundRotation ν i j (core (folded a n q))‖^2) atTop
      (𝓝 (‖roundRotation ν i j (core (X a*q))‖^2)) := by
  have he (p : P) : roundRotation ν i j (core p) = core (rotation i j p) :=
    roundRotation_on_polynomial ν i j p
  simp only [he,norm_core_sq]
  have hh := round_complex_component_limit (mark a) (mark_ne a) (mark_bound a)
    (poly (rotation i j (X a*q))) (poly (rotation i j (X a)) * poly q)
  have hf (n : ℕ) (x : S) : poly (rotation i j (folded a n q)) x =
      (signIter n (mark a x.val):ℂ) * poly (rotation i j (X a*q)) x +
      (weightedSlope n (mark a x.val):ℂ) * (poly (rotation i j (X a)) * poly q) x := by
    rw [poly_apply,folded_rotation_eval]
    simp [poly_apply,mark]
  simpa only [hf] using hh

/-- The fold controls the actual mass term and every rotation term, so
no general Sobolev trace assertion is needed for these competitors. -/
theorem folded_round_energy_limit (s : ℝ) (a : Fin d) (q : P) :
    Tendsto (fun n => (inner ℂ (core (folded a n q)) (roundL (core (folded a n q)))).re +
      s * ‖core (folded a n q)‖^2) atTop
      (𝓝 ((inner ℂ (core (X a*q)) (roundL (core (X a*q)))).re + s * ‖core (X a*q)‖^2)) := by
  have he (u : E) : (inner ℂ u (roundL u)).re =
      (1/2:ℝ) * ∑ i, ∑ j, ‖roundRotation ν i j u‖^2 := by
    rw [polarTrace_rotation_energy]
    simp only [inner_self_eq_norm_sq_to_K]
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num]
    simp [Complex.mul_re, ← Complex.ofReal_pow]
  simp only [he]
  have hR := tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_finsetSum Finset.univ (fun j _ => folded_rotation_norm_limit a i j q))
  exact (hR.const_mul _).add ((folded_norm_limit a q).const_mul _)

end
end FieldTheory.Scalar.FoldEnergy
end
