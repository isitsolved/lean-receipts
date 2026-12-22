import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Theorem I — Escape on a line
This module defines the lattice and continuum statements using Mathlib.
Their conjunction is the closed proposition TargetII.TheoremII.
-/
open MeasureTheory Filter Set
open scoped Topology Real ENNReal ComplexConjugate InnerProductSpace LinearPMap ContDiff
noncomputable section
namespace TargetII

abbrev Chain := lp (fun _ : ℤ => ℂ) 2
abbrev Line := Lp ℂ 2 (volume : Measure ℝ)
abbrev late : Filter ℝ := atBot ⊔ atTop

def Window (r : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ r t) ∧ Tendsto (fun t => r t / |t|) late (𝓝 0)

section Common
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A scalar measure specified by its Fourier transform, with the physical sign. -/
def Scalar (U : ℝ → E →L[ℂ] E) (z : E) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ t : ℝ, ⟪z, U t z⟫_ℂ =
    ∫ x : ℝ, Complex.exp (((-t*x : ℝ) : ℂ) * Complex.I) ∂μ

/-- Every vector has a unique finite scalar measure. Exactly the vectors
with absolutely continuous measure belong to S. -/
def Spectral (U : ℝ → E →L[ℂ] E) (S : Submodule ℂ E) : Prop :=
  ∀ z : E, ∃ μ : Measure ℝ, Scalar U z μ ∧
    (∀ ν, Scalar U z ν → ν = μ) ∧ (z ∈ S ↔ μ ≪ volume)

/-- Interior squared norm, exterior mass and extended position moment are
specified below for each space. The zero-time quotient is immaterial. -/
def Transport (U : ℝ → E →L[ℂ] E) (S : Submodule ℂ E) [CompleteSpace S]
    (inside outside : ℝ → E → ℝ) (moment : E → ℝ≥0∞) (regular : E → Prop) : Prop :=
  (∀ a ∈ S, ∀ r, Window r → Tendsto (fun t => inside (r t) (U t a)) late (𝓝 0)) ∧
  (∀ z : E, ‖z‖ = 1 →
    let α := ‖S.starProjection z‖^2
    let ratio := fun t : ℝ => moment (U t z) / ENNReal.ofReal (t^2)
    (∀ r, Window r → α ≤ liminf (fun t => outside (r t) (U t z)) late) ∧
    (0 < α →
      (∃ v : ℝ, 0 < v ∧ ∀ᶠ t in late, α/2 ≤ outside (v * |t|) (U t z)) ∧
      0 < liminf ratio late ∧
      (moment z ≠ ⊤ → regular z →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in late, ratio t ≤ ENNReal.ofReal C)))

/-- S and its completeness are outputs. There is no spectral assumption
on the potential and no user-supplied subspace. -/
def Result (U : ℝ → E →L[ℂ] E) (inside outside : ℝ → E → ℝ)
    (moment : E → ℝ≥0∞) (regular : E → Prop) : Prop :=
  ∃ S : Submodule ℂ E, ∃ _ : CompleteSpace S,
    Spectral U S ∧ Transport U S inside outside moment regular
end Common

def onChain (W : ℤ → ℝ) (A : Chain →L[ℂ] Chain) : Prop :=
  IsSelfAdjoint A ∧ ∀ z : Chain, ∀ j : ℤ,
    A z j = z (j-1) + z (j+1) + (W j : ℂ) * z j

def lattice : Prop :=
  ∀ (W : ℤ → ℝ) (M : ℝ), (∀ j, |W j| ≤ M) →
    (∃! A, onChain W A) ∧
    (∀ A, onChain W A →
      Result (fun t : ℝ => NormedSpace.exp ((-Complex.I * (t:ℂ)) • A))
        (fun r z => ∑' j : ℤ, if |(j:ℝ)| ≤ r then ‖z j‖^2 else 0)
        (fun r z => ∑' j : ℤ, if r < |(j:ℝ)| then ‖z j‖^2 else 0)
        (fun z => ∑' j : ℤ, ENNReal.ofReal ((j:ℝ)^2 * ‖z j‖^2))
        (fun _ => True))

/-- Whole-line weak derivative, testing against all compactly supported
smooth complex functions. No reference to the split at zero. -/
def WeakD (z p : Line) : Prop :=
  ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x : ℝ, p x * conj (φ x)) = -(∫ x : ℝ, z x * conj (deriv φ x))

def H1 (z : Line) : Prop := ∃ p, WeakD z p
def H2 (z : Line) : Prop := ∃ p q, WeakD z p ∧ WeakD p q

def Action (W : ℝ → ℝ) (z y : Line) : Prop :=
  ∃ p q, WeakD z p ∧ WeakD p q ∧
    ∀ᵐ x : ℝ ∂volume, y x = (W x : ℂ) * z x - q x

/-- Exact domain and action, strong continuity, unitary group law, and
the derivative at zero on the operator domain. -/
def onLine (W : ℝ → ℝ) (U : ℝ → Line →L[ℂ] Line) : Prop :=
  ∃ A : Line →ₗ.[ℂ] Line, IsSelfAdjoint A ∧
    (∀ z, z ∈ A.domain ↔ H2 z) ∧
    (∀ z y, Action W z y ↔ ∃ u : A.domain, (u : Line) = z ∧ A u = y) ∧
    (∀ z, U 0 z = z) ∧
    (∀ t s z, U (t+s) z = U t (U s z)) ∧
    (∀ t z w, ⟪U t z, U t w⟫_ℂ = ⟪z,w⟫_ℂ) ∧
    (∀ z, Continuous (fun t => U t z)) ∧
    (∀ u : A.domain, HasDerivAt (fun t => U t (u:Line)) ((-Complex.I) • A u) 0)

def continuum : Prop :=
  ∀ (W : ℝ → ℝ) (M : ℝ), Measurable W → (∀ x, |W x| ≤ M) →
    (∃! U, onLine W U) ∧
    (∀ U, onLine W U →
      Result U
        (fun r z => ∫ x in Icc (-r) r, ‖z x‖^2)
        (fun r z => ∫ x in {x | r < |x|}, ‖z x‖^2)
        (fun z => ∫⁻ x, ENNReal.ofReal (x^2 * ‖z x‖^2))
        H1)

def TheoremII : Prop := lattice ∧ continuum

end TargetII
