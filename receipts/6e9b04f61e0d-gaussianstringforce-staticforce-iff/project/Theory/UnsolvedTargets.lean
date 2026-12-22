import Mathlib

/-! Definitions used to state the results, extracted from the original problem registry. -/
open Filter Set
open scoped Topology
noncomputable section
namespace UnsolvedTargets

namespace Infrared

/-- Rectangular fundamental Wilson expectations. The four arguments
are the period, cutoff, and the two side lengths in links. -/
structure Loops where
  denominator : ℕ → ℕ
  W : ℕ → ℕ → ℕ → ℕ → ℝ

def Loops.positive (p : Loops) (R T v k : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ 1 → j ≤ 1 →
    0 < p.W v k (R*p.denominator k+i) (T*p.denominator k+j)

def Loops.force (p : Loops) (R T v k : ℕ) : ℝ :=
  let d := p.denominator k
  let w := fun i j => p.W v k (R*d+i) (T*d+j)
  (d:ℝ)^2 * Real.log ((w 1 0*w 0 1)/(w 0 0*w 1 1))

/-- Removing the cutoff, then taking infinite volume. -/
def infiniteBox (w : ℕ → ℕ → ℝ) (z : ℝ) : Prop :=
  ∃ b : ℕ → ℝ, (∀ᶠ v in atTop, Tendsto (w v) atTop (𝓝 (b v))) ∧
    Tendsto b atTop (𝓝 z)

def Loops.staticForce (p : Loops) (R : ℕ) (z : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, (∀ᶠ T in atTop,
    (∀ᶠ v in atTop, ∀ᶠ k in atTop, p.positive R T v k) ∧
    infiniteBox (p.force R T) (f T)) ∧ Tendsto f atTop (𝓝 z)

end Infrared

def confiningStringForce {M : Type*} (loops : M → Infrared.Loops) : Prop :=
  ∃ m : M, Tendsto (loops m).denominator atTop atTop ∧
    ∃ F : ℕ → ℝ, (∀ R, 0 < R → (loops m).staticForce R (F R)) ∧
    ∃ σ : ℝ, 0 < σ ∧ Tendsto F atTop (𝓝 σ) ∧
      Tendsto (fun R : ℕ => (R:ℝ)^2 * (F R-σ)) atTop (𝓝 (Real.pi/12))

end UnsolvedTargets
end
