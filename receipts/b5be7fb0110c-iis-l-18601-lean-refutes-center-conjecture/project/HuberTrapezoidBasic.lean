import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

namespace Huber

noncomputable def affineBetween (a b y₀ y₁ x : ℝ) : ℝ := ((b-x)*y₀ + (x-a)*y₁)/(b-a)

def closedTrapezoid (a b y₀ y₁ z₀ z₁ : ℝ) : Set (ℝ×ℝ) :=
  {p | p.1∈Set.Icc a b ∧ p.2∈Set.Icc (affineBetween a b y₀ y₁ p.1) (affineBetween a b z₀ z₁ p.1)}

end Huber
