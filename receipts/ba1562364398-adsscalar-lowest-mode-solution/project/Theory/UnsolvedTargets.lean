import Mathlib

/-! Definitions used to state the results, extracted from the original problem registry. -/
open Filter Set
open scoped Topology
noncomputable section
namespace UnsolvedTargets

namespace AdSDynamics

abbrev Field := ℝ × ℝ → ℝ

def radial (f : Field) (t x : ℝ) := deriv (fun y => f (t,y)) x
def temporal (f : Field) (t x : ℝ) := deriv (fun u => f (u,x)) t

/-- Smooth extensions in the compact coordinate x. The scalar equals
cos(x)^4 times ψ. Π is the rescaled scalar velocity. -/
structure Evolution where
  A : Field
  δ : Field
  ψ : Field
  velocity : Field
  -- The typed top is smooth regularity, below the analytic order.
  smooth : ∀ f ∈ [A,δ,ψ,velocity], ContDiff ℝ (⊤ : ℕ∞) f

namespace Evolution
open Real
variable (s : Evolution)

def phi : Field := fun z => cos z.2 ^ 4 * s.ψ z
def speed : Field := fun z => s.A z * Real.exp (-s.δ z)
def flux : Field := fun z => tan z.2 ^ 3 * s.speed z * radial s.phi z.1 z.2

def solves (T : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) T,
    s.δ (t,0) = 0 ∧ s.A (t,0) = 1 ∧ s.A (t,π/2) = 1 ∧
    (∀ x ∈ Icc (0:ℝ) (π/2), 0 < s.A (t,x) ∧
      ∀ f ∈ [s.A,s.δ,s.ψ,s.velocity], f (t,-x) = f (t,x)) ∧
    ∀ x ∈ Ioo (0:ℝ) (π/2),
      let e := (radial s.phi t x)^2 + (s.velocity (t,x))^2
      temporal s.phi t x = s.speed (t,x)*s.velocity (t,x) ∧
      (tan x)^3 * temporal s.velocity t x = radial s.flux t x ∧
      radial s.A t x = (2+2*sin x^2)/(sin x*cos x)*(1-s.A (t,x)) -
        sin x*cos x*s.A (t,x)*e ∧
      radial s.δ t x = -sin x*cos x*e

def small (k : ℕ) (ε : ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) (π/2), 99/100 ≤ s.A (0,x) ∧
    ∀ i ≤ k, |iteratedDeriv i (fun y => s.ψ (0,y)) x| +
      |iteratedDeriv i (fun y => s.velocity (0,y)) x| ≤ ε

end Evolution
end AdSDynamics

-- Spherical Einstein equations with a real massless scalar in five
-- spacetime dimensions. The test approaches the trapping threshold
-- within a chart that stays regular up to and including the final time.
-- U32 nonlinear-ads-concentration
def nonlinearAdSConcentration : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∃ s : AdSDynamics.Evolution,
    s.solves T ∧ s.small k ε ∧ ∃ x ∈ Ioo (0:ℝ) (Real.pi/2), s.A (T,x) < ε

end UnsolvedTargets
end
