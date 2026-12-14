import FinitenessBridge

/-! Shared numerical hypotheses for the uniform error estimate of §5. -/
noncomputable section
open Polynomial Real Trinomial.FiniteApplication Trinomial.FourierTrace Trinomial.FinalWindow
namespace Trinomial.Uniform
structure Base (p N k n : ℕ) (A : ℤ[X]) (M E L U : ℝ) : Prop where
  tuple : ∃ s : ℤ, (p,s,N,k) ∈ remaining ∧ Side p s N k A
  mass : M = log (2*(N:ℝ))
  big : 100000000 ≤ M
  nlo : 1 ≤ n
  nhi : (n:ℝ) ≤ M^2
  shape : (N:ℝ) = L*E
  elo : M^10 ≤ E
  oneL : 1 ≤ L
  oneU : 1 ≤ U
  fourth : U^4 = L
  blo : L/2 ≤ log ((p:ℝ)^k)
  bhi : log ((p:ℝ)^k) ≤ 3*L*M
  deg : (A.natDegree:ℝ) ≤ E^2*M^5
  height : |offset A| ≤ log ((p:ℝ)^k)
  short : step N n * log (2*(N+1)) ≤ 1
  integral : k*n < N
  smallstep : step N n * log ((p:ℝ)^k) ≤ 6*M^3/E
  half : step N n * log ((p:ℝ)^k) ≤ 1/2
  scaleN : scale A N ≤ M*√(N:ℝ)
  scaleE : scale A N ≤ E*M^4
structure Data (p N k n : ℕ) (A : ℤ[X]) (M E L U : ℝ) : Prop extends Base p N k n A M E L U where
  llo : M^200 ≤ L
  ulo : M^50 ≤ U
  relative : U*M^40 ≤ E
end Trinomial.Uniform
