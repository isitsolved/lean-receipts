import Mathlib

/-!
# WindowBounds

Source revision: https://github.com/kuprel/physics-lean/tree/adea852dae7b83f2e16bb6fd43adadd630dc578d/lean/math
The modules below follow dependency order, with imports collected above.
Each source block keeps its own scope. The closing checks name the results.
-/

/- math/HolographyBenchmarks.lean -/
section
/-!
# Completed mathematical benchmarks for holography and clocks

The original names are preserved for the solution and axiom checks.
These finite-model results carry no open-question IDs.
-/
open Filter Set
open scoped Topology ComplexOrder
noncomputable section
namespace UnsolvedTargets

/-! ## Finite-rank singlets and scalar return probabilities

Each question specifies a reduced model. In particular the Wick sum
below is a free-field test for a proposed extension of the two-point
dictionary. The interacting theories in U23 have additional requirements.
-/

namespace SingletProbe

/-- The first two legs belong to insertion 0 and the last two to insertion 1. -/
def slot : Fin 4 → Fin 2 := ![0,0,1,1]

abbrev Propagator := Fin 2 → Fin 2 → ℂ

/-- Every bijection of the four incoming legs with the four outgoing
legs contributes its propagators provided the colours agree. -/
def wick (D : ℕ) (G : Propagator) : ℂ :=
  (∑ σ : Equiv.Perm (Fin 4), ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
    ∏ i : Fin 4, if ![a,b] (slot i) = ![c,e] (slot (σ i))
      then G (slot i) (slot (σ i)) else 0) / (2*(D:ℂ))^2

def free (G : Propagator) := (G 0 0 * G 1 1)^2 + (G 0 1 * G 1 0)^2

def cross (G : Propagator) := G 0 0 * G 1 1 * G 0 1 * G 1 0

end SingletProbe

/-- Solved singlet-four-point. See `Theory.SingletFour.solution` in `SingletFourPoint.lean`.

What correction to a free bulk scalar is forced by the first nontrivial
four-point test? Take D = N²−1 independent free complex components with
N ≥ 2. At two incoming and two outgoing sites insert the quadratic singlet
∑ₐ φₐ²/√(2D) and its conjugate. Let Gᵢⱼ be the constituent propagator
from incoming i to outgoing j. Sum all 24 Wick bijections with matching
colours. Prove that after subtracting (G₀₀G₁₁)² + (G₀₁G₁₀)² the answer
is (4/D)G₀₀G₁₁G₀₁G₁₀. Characterize exactly when the correction vanishes. -/
def singletFourPoint : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ G : SingletProbe.Propagator,
    let D := N^2-1
    SingletProbe.wick D G - SingletProbe.free G = 4/(D:ℂ)*SingletProbe.cross G ∧
    (SingletProbe.wick D G = SingletProbe.free G ↔ SingletProbe.cross G = 0)

namespace ScalarProbe
open scoped InnerProductSpace Quaternion

/-- x is the squared sine of half the time or angular separation.
u is the squared spatial radius on the future unit hyperboloid. -/
def signal (d : ℕ) (u x : ℝ) := ((1+u*x)^(2*d))⁻¹

def fitted (d : ℕ) (B : ℝ) := (B⁻¹) ^ (1/(2*(d:ℝ))) - 1
def curve (d : ℕ) (B x : ℝ) := signal d (fitted d B) x
def separation (d : ℕ) (B x : ℝ) := curve (d+1) B x - curve d B x

/-- The reference B at x = 1 is exact. A single decoder must work for
every dimension on both sides of the cut, for every allowed error. -/
def decodes (d : ℕ) (B x ε : ℝ) : Prop :=
  ∃ cutoff : Set ℝ, ∀ j : ℕ, 2 ≤ j → ∀ u : ℝ, 0 < u → signal j u 1 = B →
    ∀ y : ℝ, |y - signal j u x| ≤ ε → (y ∈ cutoff ↔ j ≤ d)

structure Clock where
  d : ℕ
  valid : 2 ≤ d
  u : ℝ
  positive : 0 < u
  step : ℝ
  branch : step ∈ Ioo 0 Real.pi
  distinct : Real.cos (3*step) ≠ 1

def Clock.read (a : Clock) (n : ℕ) :=
  signal a.d a.u ((1-Real.cos (n*a.step))/2)

structure Shell (n : ℕ) where
  d : ℕ
  valid : 2 ≤ d
  u : ℝ
  positive : 0 < u
  axis : Fin n → ℍ
  unit : ∀ i, ‖axis i‖ = 1
  distinct : Function.Injective axis

def Shell.table {n : ℕ} (a : Shell n) (i j : Fin n) :=
  signal a.d a.u ((1-⟪a.axis i,a.axis j⟫_ℝ)/2)

def Shell.distance {n : ℕ} (a : Shell n) (i j : Fin n) :=
  Real.arcosh (1+a.u*(1-⟪a.axis i,a.axis j⟫_ℝ))

end ScalarProbe

open ScalarProbe in
/-- Solved scalar-resolution. See `Theory.ScalarSeparation.solution` in `ScalarOptimum.lean`.

For scalar packets let P(d,u,x) = (1+ux)^(−2d), where d ≥ 2 is an integer,
u > 0 is the squared spatial radius on the unit hyperboloid and x is the
squared sine of half the time or angular separation. Fix the exact
reference return B = P(d,u,1) in (0,1). Write Fⱼ(x) = P(j,B^(−1/(2j))−1,x).
For any cut d and 0 < x < 1, prove a single reading with absolute error
at most ε distinguishes all j ≤ d from all j > d exactly when
2ε < F_{d+1}(x)−F_d(x). Prove this gap has a unique maximizing separation
x in (0,1) over the full interval [0,1]. -/
def scalarResolution : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ B ∈ Ioo (0:ℝ) 1,
    (∀ x ∈ Ioo (0:ℝ) 1, 0 < separation d B x ∧
      ∀ ε : ℝ, 0 ≤ ε → (decodes d B x ε ↔ 2*ε < separation d B x)) ∧
    ∃ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, y ≠ x → separation d B y < separation d B x

/-- Solved three-return-clock. See `Theory.ThreeReturns.solution` in `ThreeReturnClock.lean`.

With P from the scalar resolution problem, sample one packet after n equal steps of unknown duration θ.
The nth return is P(d,u,(1−cos(nθ))/2). Assume 0 < θ < π and cos(3θ) ≠ 1
so that the first four phases including launch are distinct. Prove that
returns 1, 2 and 3 determine d, u and θ and hence all later returns.
Exhibit two different dimensions with the same first two readings and
different third readings. -/
def threeReturnClock : Prop :=
  (∀ a b : ScalarProbe.Clock, a.read 1 = b.read 1 → a.read 2 = b.read 2 →
    a.read 3 = b.read 3 → a.d = b.d ∧ a.u = b.u ∧ a.step = b.step ∧
      ∀ n, a.read n = b.read n) ∧
  ∃ a b : ScalarProbe.Clock, a.d ≠ b.d ∧ a.read 1 = b.read 1 ∧ a.read 2 = b.read 2 ∧
    a.read 3 ≠ b.read 3

/-- Solved six-state-geometry. See `Theory.SixStateGeometry.solution` in `SixStateGeometry.lean`.

Place six distinct directions vᵢ on the unit three-sphere in ℝ⁴. At a
common unknown u > 0 measure all P(d,u,(1−vᵢ·vⱼ)/2), with unknown integer
d ≥ 2. Prove that any two such fits have the same d and the same labelled
hyperbolic distances arcosh(1+u(1−vᵢ·vⱼ)). Give a five-point ambiguity
changing both the dimension and the distance table. No center is supplied. -/
def sixStateGeometry : Prop :=
  (∀ a b : ScalarProbe.Shell 6, a.table = b.table →
    a.d = b.d ∧ a.distance = b.distance) ∧
  ∃ a b : ScalarProbe.Shell 5, a.table = b.table ∧ a.d ≠ b.d ∧ a.distance ≠ b.distance

/-! ## Emissions in the reduced droplet model -/

namespace DropletProbe
open MeasureTheory

/-- Norm of a projected vacancy with charge k, including the vacuum k = 0. -/
def column (N k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1),
    (-1:ℝ)^j * (Nat.factorial (N-k+j):ℝ) / ((N:ℝ)^j * Nat.factorial j)

def allowed (N : ℕ) (s : Finset (ℕ × ℕ)) :=
  ∀ z ∈ s, 2 ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ N ∧ z.1-z.2 ≠ 1

def moment (μ : Measure ℝ) (i : ℕ) := ∫ x, x^i ∂μ

/-- The radial variable is |z|². A gain per order absorbs all
charge-independent normalizations of the corresponding probe. -/
def fits (N : ℕ) (s : Finset (ℕ × ℕ)) : Prop :=
  ∃ μ : Measure ℝ, ∃ g : ℕ → ℝ, (∀ᵐ x ∂μ, 0 ≤ x) ∧
    (∀ j : ℕ, Integrable (fun x => x^j) μ ∧ 0 < moment μ j) ∧ (∀ q, 0 < g q) ∧
    ∀ z ∈ s, g z.2 * (moment μ (N-z.1+z.2) / moment μ (N-z.1)) =
      column N (z.1-z.2) / column N z.1

end DropletProbe

open DropletProbe in
/-- Solved droplet-moment-threshold. See `Theory.Droplet.MomentFit.solution` in `DropletThreshold.lean`.

For 2 ≤ q ≤ k ≤ N with k−q ≠ 1, the projected vacancy power in units
depending only on q is H_{k−q}/H_k, with
H_k = ∑_{j=0}^k (−1)^j (N−k+j)!/(N^j j!). Include the vacuum endpoint.
Can one positive measure on x = |z|² ≥ 0, with finite positive moments
Mⱼ of every order, fit the selected powers as g_q M_{N−k+q}/M_{N−k}
for one positive gain per order? Prove or refute these sharp thresholds.
Every set fits at ranks 2 through 6, but at most seven readings suffice
to rule out a fit at rank 7. One reading always fits. Every pair fits
below rank 26, where the pair (6,2), (5,2) first rules out a fit. -/
def dropletMomentThreshold : Prop :=
  (∀ N : ℕ, 2 ≤ N → ∀ s, allowed N s →
    (N ≤ 6 ∨ s.card ≤ 1 ∨ (N < 26 ∧ s.card ≤ 2)) → fits N s) ∧
  (∃ s, allowed 7 s ∧ s.card ≤ 7 ∧ ¬fits 7 s) ∧
  ¬fits 26 {(6,2),(5,2)}

namespace HeightProbe

/-- A normalized radial matrix element. The window for an emission
of order q has exponent q+2. Exponent zero gives a constant factor. -/
structure Window where
  degree : ℕ
  exponent : ℕ

def Window.value (w : Window) (h : ℝ) :=
  (∫ x : ℝ in Ioi 0, x^w.degree * Real.exp (-x) *
    ((1+x/h^2)⁻¹)^w.exponent) / (Nat.factorial w.degree : ℝ)

def Window.loss (w : Window) := (w.exponent:ℝ)*(w.degree+1:ℝ)

/-- A product of a direct and a split emission contains three windows. -/
structure Term where
  coeff : ℝ
  a : Window
  b : Window
  c : Window

def Term.loss (t : Term) := t.a.loss + t.b.loss + t.c.loss

structure Product where
  terms : List Term
  balanced : (terms.map Term.coeff).sum = 1

def Product.value (p : Product) (h : ℝ) :=
  (p.terms.map (fun t => t.coeff * (t.a.value h * t.b.value h * t.c.value h))).sum

def Product.slope (p : Product) := (p.terms.map (fun t => -t.coeff*t.loss)).sum
def Product.budget (p : Product) := (p.terms.map (fun t => |t.coeff| * (1+t.loss)^2)).sum

def distinguish (P ε : ℝ) : Prop :=
  Disjoint (Icc (P-ε) (P+ε)) (Icc (1-ε) (1+ε))

end HeightProbe

open HeightProbe in
/-- Solved finite-height-resolution. See `Theory.RadialEnvelope.solution` in `RadialResolution.lean`.

In the droplet detector compare the products of one direct and one split
amplitude for the two assignments of incoming charges. Normalize each
product to one at infinite height. Model each by a finite signed sum
of terms b W₁W₂W₃ with ∑ b = 1 and
W_{m,p}(h) = ∫₀^∞ x^m exp(−x)(1+x/h²)^(−p) dx / m!, m,p ≥ 0 integers.
A probe of order q uses p = q+2. For each term set L = ∑ᵢ pᵢ(mᵢ+1).
Let c > 0 be the difference of the two slopes −∑ bL, and let M be one
plus the sum of |b|(1+L)² over both products. For h > 0 with h² ≥ 16M,
prove both products are nonzero and their squared ratio P satisfies
|P−1−2c/h²| ≤ E = 2000M²/h⁴. For absolute error ε on either hypothesis,
certify separation from the far-field value 1 if 2ε < 2c/h²−E and
indistinguishability for some allowed observation if 2ε ≥ 2c/h²+E. -/
def finiteHeightResolution : Prop :=
  ∀ X Y : HeightProbe.Product, 0 < X.slope - Y.slope →
    let c := X.slope - Y.slope
    let M := 1 + X.budget + Y.budget
    ∀ h : ℝ, 0 < h → 16*M ≤ h^2 →
      let P := (X.value h / Y.value h)^2
      let E := 2000*M^2/h^4
      X.value h ≠ 0 ∧ Y.value h ≠ 0 ∧ |P-1-2*c/h^2| ≤ E ∧
      ∀ ε : ℝ, 0 ≤ ε →
        (2*ε < 2*c/h^2-E → distinguish P ε) ∧
        (2*c/h^2+E ≤ 2*ε → ¬distinguish P ε)

/-! ## Finite precision for moving and gravitating clocks -/

namespace MovingProbe

/-- One normal Jacobi channel. A and B are the two fundamental solutions.
The launch direction and speed are fixed by the choice of channel. -/
structure Run (h : ℝ) where
  K : ℝ → ℝ
  A : ℝ → ℝ
  B : ℝ → ℝ
  v : ℝ → ℝ
  w : ℝ → ℝ
  t : ℝ
  time : t ∈ Icc h (2*h)
  start : A 0 = 1 ∧ B 0 = 0 ∧ v 0 = 0 ∧ w 0 = 1
  bounded : ∀ s ∈ Icc 0 (2*h), |K s| ≤ 1
  variation : ∀ s ∈ Icc 0 (2*h), ∀ r ∈ Icc 0 (2*h), |K s-K r| ≤ |s-r|
  motion : ∀ s ∈ Icc 0 (2*h), HasDerivAt A (v s) s ∧ HasDerivAt B (w s) s ∧
    HasDerivAt v (-(K s)*A s) s ∧ HasDerivAt w (-(K s)*B s) s

abbrev Report := ℝ × ℝ

/-- Observations are in units of −log(probability)/π. -/
def Run.reports {h : ℝ} (r : Run h) (ε : ℝ) (x : Report) : Prop :=
  let C := r.A r.t ^ 2 + r.B r.t ^ 2
  |x.1-C| ≤ ε ∧ |x.2-(C+1+2*r.B r.t)| ≤ ε

def density {h : ℝ} (rest tilted : Run h) := tilted.K 0 - 4*rest.K 0

def succeeds (h ε R : ℝ) : Prop :=
  ∃ f : Report → Report → ℝ, ∀ a b : Run h, ∀ x y, a.reports ε x → b.reports ε y →
    |f x y - density a b| ≤ R

end MovingProbe

/-- Solved moving-clock-density. See `Theory.JacobiBounds.solution` in `JacobiAmbiguity.lean`.

Two independent scalar Jacobi probes at rest and in the oblique launch
of the spherical model read the density combination K₂(0)−4K₁(0).
In each channel |K| ≤ 1 and K is 1-Lipschitz on [0,2h]. Let A,B solve
y″ = −Ky with initial data (1,0) and (0,1). At an unknown time t in [h,2h]
read A(t)²+B(t)² and A(t)²+B(t)²+1+2B(t), in units of −log(probability)/π.
For 0 < h ≤ 1/1000 and absolute error ε in [0,h²] per cost, prove the
sharp order r = h+ε/h². Construct a decoder with worst error at most
4096r and prove no decoder can guarantee error at most r/1000000. -/
def movingClockDensity : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1/1000 → ∀ ε ∈ Icc (0:ℝ) (h^2),
    let r := h + ε/h^2
    MovingProbe.succeeds h ε (4096*r) ∧ ¬MovingProbe.succeeds h ε (r/1000000)

namespace ExpandingProbe

/-- The source fractions are fixed by the two calibrated spin preparations. -/
structure Parameters where
  κ : ℝ
  Λ : ℝ
  k : ℝ
  matter : κ ∈ Icc 2 4
  vacuum : |Λ| ≤ 1/100
  curvature : |k| ≤ 1/100

def Parameters.speedSq (p : Parameters) (a : ℝ) :=
  (p.κ*(18/25*a+7/25) + p.Λ*a^4)/3 - p.k*a^2

/-- The independent variable is conformal time. No coordinate times
are supplied to the observer. -/
structure History (p : Parameters) where
  a : ℝ → ℝ
  τ : ℝ → ℝ
  start : a 0 = 1 ∧ τ 0 = 0
  evolves : ∀ x ∈ Icc (0:ℝ) (1/4), a x ∈ Icc 1 2 ∧
    HasDerivAt a (Real.sqrt (p.speedSq (a x))) x ∧ HasDerivAt τ (a x) x

def times (x : Fin 3 → ℝ) :=
  ∀ i, x i ∈ Icc ((2*(i.val:ℝ)+1)/32) ((2*(i.val:ℝ)+2)/32)

def fringe (p x : ℝ) := 1-2*p*(1-p)*(1-Real.cos x)

def close {p q : Parameters} (A : History p) (B : History q) (x y : Fin 3 → ℝ) (ε : ℝ) :=
  ∀ i, |fringe (7/25) (x i) - fringe (7/25) (y i)| ≤ ε ∧
    |fringe (24/25) (3/4*A.τ (x i)) - fringe (24/25) (3/4*B.τ (y i))| ≤ ε

end ExpandingProbe

open ExpandingProbe in
/-- Solved three-constant-recovery. See `Theory.ExpandingHistory.solution` in `ThreeConstantRecovery.lean`.

Can two gravitating clocks distinguish matter coupling κ, vacuum term Λ
and spatial curvature k with a uniform linear error bound? Take 2 ≤ κ ≤ 4,
|Λ|,|k| ≤ 1/100. In conformal time x in [0,1/4] start at a = 1, τ = 0
and solve τ′ = a, a′ = √((κ(18a/25+7/25)+Λa⁴)/3−ka²), with 1 ≤ a ≤ 2.
Prove existence for every parameter triple. Take one unknown time in
each of [1,2]/32, [3,4]/32 and [5,6]/32. At each observe the two returns
F(7/25,x), F(24/25,3τ/4), where F(p,z)=1−2p(1−p)(1−cos z).
Prove that whenever two such six-entry tables differ by at most ε
per entry, even with different event times, the sum of absolute changes
in κ, Λ and k is at most Cε for one finite C independent of both fits. -/
def threeConstantRecovery : Prop :=
  (∀ p : Parameters, Nonempty (History p)) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ p q : Parameters, ∀ A : History p, ∀ B : History q,
    ∀ x y, times x → times y → ∀ ε : ℝ, 0 ≤ ε → ExpandingProbe.close A B x y ε →
      |p.κ-q.κ| + |p.Λ-q.Λ| + |p.k-q.k| ≤ C*ε

end UnsolvedTargets
end
end

/- math/RadialEnvelope.lean -/
section
/-!
# A uniform second-order bound for radial windows

We first control a product of factors between zero and one. Integration
against the gamma density costs a factor of at most two in the quadratic
error. The same bound then holds for any product of the normalized
windows, with additive first-order loss.
-/
namespace Theory.RadialEnvelope
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real UnsolvedTargets.HeightProbe

structure Estimate (c a x : ℝ) : Prop where
  loss : 0 ≤ a
  nonneg : 0 ≤ x
  le : x ≤ 1
  lo : 1-a ≤ x
  hi : x ≤ 1-a+c*a^2

variable {a b c x y h : ℝ}

theorem Estimate.mul (u : Estimate c a x) (v : Estimate c b y) (hc : 1 ≤ c) :
    Estimate c (a+b) (x*y) := by
  refine ⟨add_nonneg u.loss v.loss,mul_nonneg u.nonneg v.nonneg,
    mul_le_one₀ u.le v.nonneg v.le,?_,?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr u.le) (sub_nonneg.mpr v.le),u.lo,v.lo]
  have p := mul_le_mul_of_nonneg_right u.hi v.nonneg
  have q := mul_le_mul_of_nonneg_left (show 1-y ≤ b by linarith [v.lo]) u.loss
  have r := mul_le_mul_of_nonneg_left v.le (mul_nonneg (zero_le_one.trans hc) (sq_nonneg a))
  have s := mul_le_mul_of_nonneg_right hc (mul_nonneg u.loss v.loss)
  linarith [v.hi,mul_nonneg u.loss v.loss]

theorem factor_bound (hx : 0 ≤ x) : Estimate 1 x (1+x)⁻¹ := by
  have h : 0 < 1+x := by positivity
  refine ⟨hx,by positivity,inv_le_one_of_one_le₀ (by linarith),?_,?_⟩
  · rw [← one_div,le_div_iff₀ h]
    nlinarith
  rw [inv_le_iff_one_le_mul₀ h]
  nlinarith [pow_nonneg hx 3]

theorem attenuation (p : ℕ) (hx : 0 ≤ x) : Estimate 1 (p*x) ((1+x)⁻¹^p) := by
  induction p with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero]
    constructor <;> norm_num
  | succ p ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul (factor_bound hx) le_rfl

def density (m : ℕ) (x : ℝ) := x^m * exp (-x)

theorem density_int (m : ℕ) : IntegrableOn (density m) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (m:ℝ)+1) (by positivity)
  unfold density
  simpa only [add_sub_cancel_right,Real.rpow_natCast,mul_comm] using h

theorem density_mass (m : ℕ) : ∫ x in Ioi 0, density m x = (m.factorial:ℝ) := by
  rw [← Gamma_nat_eq_factorial,Gamma_eq_integral (by positivity),add_sub_cancel_right]
  simp only [density,Real.rpow_natCast,mul_comm]

def window (m p : ℕ) (h x : ℝ) := density m x * ((1+x/h^2)⁻¹)^p

theorem integrable (m p : ℕ) (h : ℝ) : IntegrableOn (window m p h) (Ioi 0) := by
  refine (density_int m).mono' ?_ ?_
  · unfold window density
    exact (by fun_prop : Measurable (fun x : ℝ => x^m*exp (-x)*((1+x/h^2)⁻¹)^p)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  have d : 0 ≤ density m x := by unfold density; positivity
  have r := attenuation p (show 0 ≤ x/h^2 by positivity)
  rw [Real.norm_eq_abs,window,abs_of_nonneg (mul_nonneg d r.nonneg)]
  exact mul_le_of_le_one_right d r.le

theorem window_nonneg (m p : ℕ) (h : ℝ) :
    0 ≤ ∫ x in Ioi 0, window m p h x := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  unfold window density
  positivity

theorem window_le (m p : ℕ) (h : ℝ) :
    (∫ x in Ioi 0, window m p h x) ≤ (m.factorial:ℝ) := by
  rw [← density_mass]
  refine integral_mono_ae (integrable m p h) (density_int m) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  apply mul_le_of_le_one_right (show 0 ≤ density m x by unfold density; positivity)
  exact (attenuation p (show 0 ≤ x/h^2 by positivity)).le

theorem bounds (m p : ℕ) (h : ℝ) :
    let r := (p:ℝ)/h^2
    let I := ∫ x in Ioi 0, window m p h x
    (m.factorial:ℝ) - r*(m+1).factorial ≤ I ∧
    I ≤ (m.factorial:ℝ) - r*(m+1).factorial + r^2*(m+2).factorial := by
  intro r I
  let f := fun x => density m x - r*density (m+1) x
  let g := fun x => f x + r^2*density (m+2) x
  have hf : IntegrableOn f (Ioi 0) :=
    (density_int m).sub ((density_int (m+1)).const_mul r)
  have hg : IntegrableOn g (Ioi 0) :=
    hf.add ((density_int (m+2)).const_mul (r^2))
  have u : (∫ x in Ioi 0, f x) = (m.factorial:ℝ) - r*(m+1).factorial := by
    unfold f
    rw [integral_sub (density_int _) ((density_int _).const_mul _),
      integral_const_mul,density_mass,density_mass]
  have v : (∫ x in Ioi 0, g x) =
      (m.factorial:ℝ) - r*(m+1).factorial + r^2*(m+2).factorial := by
    unfold g
    rw [integral_add hf ((density_int _).const_mul _),integral_const_mul,u,density_mass]
  have z (x : ℝ) (hx : 0 < x) : f x ≤ window m p h x ∧ window m p h x ≤ g x := by
    have a := attenuation p (show 0 ≤ x/h^2 by positivity)
    have d : 0 ≤ density m x := by unfold density; positivity
    have k : f x = density m x * (1-p*(x/h^2)) := by
      unfold f density r
      rw [pow_succ]
      ring
    have l : g x = density m x * (1-p*(x/h^2)+1*(p*(x/h^2))^2) := by
      rw [show g x = f x + r^2*density (m+2) x from rfl,k]
      unfold density r
      rw [pow_add]
      ring
    rw [k,l]
    exact ⟨mul_le_mul_of_nonneg_left a.lo d,mul_le_mul_of_nonneg_left a.hi d⟩
  constructor
  · rw [← u]
    apply integral_mono_ae hf (integrable m p h)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact (z x hx).1
  rw [← v]
  apply integral_mono_ae (integrable m p h) hg
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  exact (z x hx).2

theorem window_estimate (w : Window) (h : ℝ) :
    Estimate 2 (w.loss/h^2) (w.value h) := by
  rcases w with ⟨m,p⟩
  let I := ∫ x in Ioi 0, window m p h x
  let r := (p:ℝ)/h^2
  have d : 0 < (m.factorial:ℝ) := by positivity
  change Estimate 2 ((p:ℝ)*(m+1:ℝ)/h^2) (I/(m.factorial:ℝ))
  have e : (p:ℝ)*(m+1:ℝ)/h^2 = r*((m:ℝ)+1) := by unfold r; ring
  rw [e]
  have k := bounds m p h
  change (m.factorial:ℝ) - r*(m+1).factorial ≤ I ∧
    I ≤ (m.factorial:ℝ) - r*(m+1).factorial + r^2*(m+2).factorial at k
  rw [Nat.factorial_succ (m+1),Nat.factorial_succ m] at k
  push_cast at k
  refine ⟨by unfold r; positivity,div_nonneg (window_nonneg m p h) d.le,
    (div_le_one d).mpr (window_le m p h),(le_div_iff₀ d).mpr ?_,(div_le_iff₀ d).mpr ?_⟩
  · linarith [k.1]
  have u : 0 ≤ r^2*(m:ℝ)*(m+1:ℝ)*m.factorial := by positivity
  linarith [k.2]

theorem term_estimate (t : Term) (h : ℝ) :
    Estimate 2 (t.loss/h^2) (t.a.value h*t.b.value h*t.c.value h) := by
  rw [Term.loss,add_div,add_div]
  exact ((window_estimate t.a h).mul (window_estimate t.b h) (by norm_num)).mul
    (window_estimate t.c h) (by norm_num)

end
end Theory.RadialEnvelope
end

/- math/RadialProducts.lean -/
section
/-!
# Signed sums of normalized products

The squared weight (1+L)² in the budget controls both the slope and
the remainder, including for signed linear combinations. The bound
L ≤ (1+L)²/4 keeps a factor of four in the first-order estimates.
-/
namespace Theory.RadialEnvelope
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.HeightProbe

/-- w is the total coefficient, x the measured value, a the first
derivative in the variable t = 1/h², and b the budget. -/
structure Budget (t w x a b : ℝ) : Prop where
  nonneg : 0 ≤ b
  slope : |a| ≤ b/4
  drift : |x-w| ≤ b/4*t
  error : |x-w-a*t| ≤ 2*b*t^2

variable {t w x a b w' x' a' b' : ℝ}

theorem Budget.add (u : Budget t w x a b) (v : Budget t w' x' a' b') :
    Budget t (w+w') (x+x') (a+a') (b+b') := by
  refine ⟨add_nonneg u.nonneg v.nonneg,?_,?_,?_⟩
  · exact (abs_add_le _ _).trans (by linarith [u.slope,v.slope])
  · rw [show x+x'-(w+w') = x-w+(x'-w') by ring]
    exact (abs_add_le _ _).trans (by linarith [u.drift,v.drift])
  rw [show x+x'-(w+w')-(a+a')*t = x-w-a*t+(x'-w'-a'*t) by ring]
  exact (abs_add_le _ _).trans (by linarith [u.error,v.error])

theorem Budget.single {L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (h : Estimate 2 (L*t) x)
    (c : ℝ) : Budget t c (c*x) (-c*L) (|c| * (1+L)^2) := by
  have s : L ≤ (1+L)^2/4 := by nlinarith [sq_nonneg (1-L)]
  have e : L^2 ≤ (1+L)^2 := by nlinarith
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [abs_mul,abs_neg,abs_of_nonneg hL]
    linarith [mul_le_mul_of_nonneg_left s (abs_nonneg c)]
  · have u : |x-1| ≤ L*t := by rw [abs_le]; constructor <;> linarith [h.lo,h.le,h.loss]
    rw [show c*x-c = c*(x-1) by ring,abs_mul]
    refine (mul_le_mul_of_nonneg_left u (abs_nonneg _)).trans ?_
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s ht) (abs_nonneg c)]
  have r : 0 ≤ x-1+L*t := by linarith [h.lo]
  rw [show c*x-c- -c*L*t = c*(x-1+L*t) by ring,abs_mul,abs_of_nonneg r]
  have u : x-1+L*t ≤ 2*(1+L)^2*t^2 := by
    linarith [h.hi,mul_le_mul_of_nonneg_right e (sq_nonneg t)]
  linarith [mul_le_mul_of_nonneg_left u (abs_nonneg c)]

theorem loss_nn (s : Term) : 0 ≤ s.loss := by
  unfold Term.loss Window.loss
  positivity

theorem list_budget (l : List Term) (h : ℝ) :
    Budget (1/h^2) (l.map Term.coeff).sum
      (l.map (fun s => s.coeff * (s.a.value h*s.b.value h*s.c.value h))).sum
      (l.map (fun s => -s.coeff*s.loss)).sum
      (l.map (fun s => |s.coeff| * (1+s.loss)^2)).sum := by
  induction l with
  | nil => constructor <;> simp
  | cons s l ih =>
    have e := term_estimate s h
    rw [div_eq_mul_one_div s.loss] at e
    exact (Budget.single (by positivity) (loss_nn s) e s.coeff).add ih

theorem product (p : Product) (h : ℝ) :
    Budget (1/h^2) 1 (p.value h) p.slope p.budget := by
  have e := list_budget p.terms h
  rw [p.balanced] at e
  exact e

end
end Theory.RadialEnvelope
end

/- math/RadialResolution.lean -/
section
/-!
# Finite-height resolution with an explicit remainder

In the stated budget convention the squared ratio has error at most
2 M²/h⁴ once h² ≥ M. The separation criterion includes equality of
the two closed error intervals at their first point of contact.
-/
namespace Theory.RadialEnvelope
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.HeightProbe Set

variable {t x y a b c d M ε : ℝ}

theorem Budget.lower (u : Budget t 1 x a b) (h : b*t ≤ 1) :
    3/4 ≤ x := by linarith [(abs_le.mp u.drift).1]

theorem ratio_aux {z r : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ M)
    (hy : 3/4 ≤ y) (dy : |y-1| ≤ M/4*t) (hz : |z| ≤ M/4*t) (hr : |r| ≤ M/4*t)
    (e : |z-r| ≤ 2*(M-1)*t^2) :
    |z/y| ≤ M*t/3 ∧ |z/y-r| ≤ 3/4*M^2*t^2 := by
  have p : 0 < y := by linarith
  constructor
  · rw [abs_div,abs_of_pos p,div_le_iff₀ p]
    linarith [mul_le_mul_of_nonneg_right hy (mul_nonneg hm ht)]
  have z' : z/y-r = ((z-r) - r*(y-1))/y := by field_simp; ring
  rw [z',abs_div,abs_of_pos p,div_le_iff₀ p]
  have er := (abs_sub _ _).trans (add_le_add e (show |r*(y-1)| ≤ (M/4*t)*(M/4*t) by
    rw [abs_mul]
    exact mul_le_mul hr dy (abs_nonneg _) (by positivity)))
  refine er.trans ?_
  have q := mul_nonneg (sq_nonneg (M-2)) (sq_nonneg t)
  have k := mul_le_mul_of_nonneg_left hy (mul_nonneg (sq_nonneg M) (sq_nonneg t))
  linarith

theorem ratio (u : Budget t 1 x a b) (v : Budget t 1 y c d)
    (ht : 0 ≤ t) (defM : M = 1+b+d) (h : M*t ≤ 1) :
    3/4 ≤ x ∧ 3/4 ≤ y ∧ |(x/y)^2-1-2*(a-c)*t| ≤ 2*M^2*t^2 := by
  have b₀ := u.nonneg
  have d₀ := v.nonneg
  have m₀ : 0 ≤ M := by linarith
  have T := mul_le_mul_of_nonneg_right (show b+d ≤ M by linarith) ht
  have D := mul_le_mul_of_nonneg_right (show d ≤ M by linarith) ht
  have l := v.lower (D.trans h)
  refine ⟨u.lower ((mul_le_mul_of_nonneg_right (by linarith : b ≤ M) ht).trans h),l,?_⟩
  have hy : 0 < y := by linarith
  have p : |x-y| ≤ M/4*t := (abs_sub_le x 1 y).trans (by
    rw [abs_sub_comm 1 y]
    linarith [u.drift,v.drift])
  have r : |(a-c)*t| ≤ M/4*t := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [u.slope,v.slope])) ht
  have w : |x-y-(a-c)*t| ≤ 2*(M-1)*t^2 := by
    rw [show x-y-(a-c)*t = x-1-a*t-(y-1-c*t) by ring,defM]
    exact (abs_sub _ _).trans (by linarith [u.error,v.error])
  obtain ⟨z,k⟩ := ratio_aux ht m₀ l (by linarith [v.drift]) p r w
  have j : (x/y)^2-1-2*(a-c)*t = ((x-y)/y)^2 + 2*((x-y)/y-(a-c)*t) := by
    field_simp
    ring
  rw [j]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have s := pow_le_pow_left₀ (abs_nonneg _) z 2
  rw [sq_abs] at s
  linarith [mul_nonneg (sq_nonneg M) (sq_nonneg t)]

theorem effective (X Y : Product) {h : ℝ} (hh : 0 < h)
    (m : M = 1 + X.budget + Y.budget) (hm : M ≤ h^2) :
    3/4 ≤ X.value h ∧ 3/4 ≤ Y.value h ∧
    |(X.value h/Y.value h)^2 - 1 - 2*(X.slope-Y.slope)/h^2| ≤ 2*M^2/h^4 := by
  have z : M*(1/h^2) ≤ 1 := by rw [← div_eq_mul_one_div]; exact (div_le_one (by positivity)).mpr hm
  have r := ratio (product X h) (product Y h) (by positivity) m z
  rw [show (1/h^2)^2 = 1/h^4 by ring, ← div_eq_mul_one_div,← div_eq_mul_one_div] at r
  exact r

theorem distinguish_iff (P ε : ℝ) : distinguish P ε ↔ 2*ε < |P-1| := by
  rw [distinguish,Set.disjoint_left]
  constructor
  · intro h
    by_contra! k
    obtain ⟨l,r⟩ := abs_le.mp k
    exact h (a := (P+1)/2) (by constructor <;> linarith) (by constructor <;> linarith)
  intro h x a b
  obtain ⟨l,r⟩ := a
  obtain ⟨u,v⟩ := b
  exact h.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem decision {P A E : ℝ} (ha : 0 ≤ A) (h : |P-1-A| ≤ E) (ε : ℝ) :
    (2*ε < A-E → distinguish P ε) ∧ (A+E ≤ 2*ε → ¬distinguish P ε) := by
  rw [distinguish_iff]
  obtain ⟨lo,hi⟩ := abs_le.mp h
  constructor
  · intro i
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  intro i j
  exact j.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem solution : UnsolvedTargets.finiteHeightResolution := by
  intro X Y p c M h hh hl P E
  have mx := (product X h).nonneg
  have my := (product Y h).nonneg
  have hm : 0 ≤ M := by unfold M; linarith
  obtain ⟨u,v,w⟩ := effective X Y hh (M := M) rfl (by linarith)
  have t : |P-1-2*c/h^2| ≤ E :=
    w.trans (div_le_div_of_nonneg_right (by linarith [sq_nonneg M]) (by positivity))
  exact ⟨(by linarith : 0 < X.value h).ne',(by linarith : 0 < Y.value h).ne',
    t,fun ε _ => decision (by unfold c; positivity) t ε⟩

end
end Theory.RadialEnvelope
end

/- Result checks -/
example : UnsolvedTargets.finiteHeightResolution := Theory.RadialEnvelope.solution

#print axioms Theory.RadialEnvelope.effective
#print axioms Theory.RadialEnvelope.distinguish_iff
#print axioms Theory.RadialEnvelope.solution
