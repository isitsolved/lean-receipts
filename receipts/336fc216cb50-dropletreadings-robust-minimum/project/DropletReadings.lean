import Mathlib

/-!
# DropletReadings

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

/- math/DropletCellSeries.lean -/
section
/-!
# Removing the independent translation oscillator

Use the generating series of squared moments with two factorials.
Adding one complex Gaussian coordinate of variance t convolves
the coefficients with exp(tX). The inverse is exp(-tX). This
identity is formal at every degree and needs no convergence input.
-/
namespace Theory.Droplet.Cell
noncomputable section
set_option autoImplicit false
open PowerSeries Finset

def series (w : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun j => w j / (j.factorial:ℝ)^2)

def shift (t : ℝ) (w : ℕ → ℝ) (q : ℕ) :=
  ∑ r ∈ range (q+1), t^r / r.factorial * (q.descFactorial r:ℝ)^2 * w (q-r)

theorem series_coeff (w : ℕ → ℝ) (j : ℕ) :
    coeff j (series w) = w j / (j.factorial:ℝ)^2 := coeff_mk _ _

theorem series_injective : Function.Injective series := by
  intro w v e
  funext j
  have d := congrArg (coeff j) e
  rw [series_coeff,series_coeff] at d
  exact (div_left_inj' (by positivity : (j.factorial:ℝ)^2 ≠ 0)).mp d

theorem series_shift (t : ℝ) (w : ℕ → ℝ) :
    series (shift t w) = rescale t (exp ℝ) * series w := by
  ext q
  rw [series_coeff,shift,sum_div,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro r hr
  rw [coeff_rescale,coeff_exp,series_coeff,map_div₀,map_one,map_natCast]
  rw [← Nat.factorial_mul_descFactorial (mem_range_succ_iff.mp hr),Nat.cast_mul]
  have c : 0 < (q.descFactorial r:ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (mem_range_succ_iff.mp hr)
  field_simp

theorem compose (t u : ℝ) (w : ℕ → ℝ) :
    shift t (shift u w) = shift (t+u) w := by
  apply series_injective
  rw [series_shift,series_shift,series_shift,← mul_assoc,exp_mul_exp_eq_exp_add]

theorem unchanged (w : ℕ → ℝ) : shift 0 w = w := by
  apply series_injective
  rw [series_shift,rescale_zero,RingHom.comp_apply,constantCoeff_exp,map_one,one_mul]

theorem inverse (t : ℝ) (w : ℕ → ℝ) : shift (-t) (shift t w) = w := by
  rw [compose,neg_add_cancel,unchanged]

theorem recover {t : ℝ} {v w : ℕ → ℝ} :
    shift t v = w ↔ v = shift (-t) w := by
  constructor
  · rintro rfl
    exact (inverse _ _).symm
  rintro rfl
  rw [compose,add_neg_cancel,unchanged]

theorem shift_choose (t : ℝ) (w : ℕ → ℝ) (q : ℕ) :
    shift t w q = ∑ r ∈ range (q+1),
      (q.choose r:ℝ)^2 * r.factorial * t^r * w (q-r) := by
  apply sum_congr rfl
  intro r _
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp

end
end Theory.Droplet.Cell
end

/- math/DropletVacancySeries.lean -/
section
/-!
# Translation on a finite ladder

Multiplication of the ordinary generating series by exp(tX)
accounts for the independent displacement oscillator. At fixed
charge this is a finite sum. The reverse map replaces t by -t.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open PowerSeries Finset

def series (u : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk u

def shift (t : ℝ) (u : ℕ → ℝ) (k : ℕ) :=
  ∑ r ∈ range (k+1), t^r / r.factorial * u (k-r)

def raw (N k : ℕ) : ℝ := if k ≤ N then ↑(N-k).factorial else 0

def weight (N : ℕ) := shift (-(N:ℝ)⁻¹) (raw N)

theorem series_shift (t : ℝ) (u : ℕ → ℝ) :
    series (shift t u) = rescale t (exp ℝ) * series u := by
  ext k
  rw [series,series,coeff_mk,shift,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro r _
  rw [coeff_rescale,coeff_exp,coeff_mk]
  simp [div_eq_mul_inv,mul_comm]

theorem compose (s t : ℝ) (u : ℕ → ℝ) : shift s (shift t u) = shift (s+t) u := by
  have d : series (shift s (shift t u)) = series (shift (s+t) u) := by
    rw [series_shift,series_shift,series_shift,← mul_assoc,exp_mul_exp_eq_exp_add]
  funext k
  simpa only [series,coeff_mk] using congrArg (coeff k) d

theorem recover {s : ℝ} {u v : ℕ → ℝ} : shift s v = u ↔ v = shift (-s) u := by
  have e (w : ℕ → ℝ) : shift 0 w = w := by
    funext k
    rw [shift,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp
    intro r _ p
    simp [zero_pow p]
  constructor
  · rintro rfl
    rw [compose,neg_add_cancel,e]
  rintro rfl
  rw [compose,add_neg_cancel,e]

theorem local_recover {s : ℝ} {u v : ℕ → ℝ} {N : ℕ} :
    (∀ k ≤ N, shift s v k = u k) ↔ ∀ k ≤ N, v k = shift (-s) u k := by
  have cong (t : ℝ) (f g : ℕ → ℝ) (e : ∀ k ≤ N, f k = g k) (k : ℕ) (h : k ≤ N) :
      shift t f k = shift t g k := by
    apply sum_congr rfl
    intro r _
    rw [e (k-r) (by omega)]
  constructor
  · intro h k d
    rw [← cong (-s) _ _ h k d,← recover.mp (rfl : shift s v = shift s v)]
  intro h k d
  rw [cong s _ _ h k d,recover.mpr (rfl : shift (-s) u = shift (-s) u)]

end
end Theory.Droplet.Vacancy
end

/- math/DropletVacancyPositive.lean -/
section
/-!
# Positivity after eliminating translation from a vacancy

The absolute values in the inverse transform decrease. Once
the charge exceeds one the first decrease is strict. The
charge-one state has zero norm and disappears from the space.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open Finset

def term (N k r : ℕ) := ((N-k+r).factorial:ℝ) / ((N:ℝ)^r * r.factorial)

theorem alternating (f : ℕ → ℝ) (n : ℕ) (p : ∀ j, 0 ≤ f j)
    (d : ∀ j < n, f (j+1) ≤ f j) :
    f 0 - f 1 ≤ ∑ j ∈ range (n+1), (-1:ℝ)^j * f j ∧
    ∑ j ∈ range (n+1), (-1:ℝ)^j * f j ≤ f 0 := by
  induction n generalizing f with
  | zero => simpa using p 1
  | succ n ih =>
    have a := ih (fun j => f (j+1)) (fun _ => p _) (fun j h => d (j+1) (by omega))
    have b : 0 ≤ ∑ j ∈ range (n+1), (-1:ℝ)^j * f (j+1) := by
      rcases n with _|n
      · simpa using p 1
      exact le_trans (sub_nonneg.mpr (d 1 (by omega))) a.1
    rw [sum_range_succ']
    simp only [pow_succ,mul_neg_one,neg_mul,sum_neg_distrib,pow_zero,one_mul]
    exact ⟨by linarith [a.2],by linarith⟩

variable {N k r : ℕ}

theorem formula (h : k ≤ N) :
    weight N k = ∑ r ∈ range (k+1), (-1:ℝ)^r * term N k r := by
  rw [weight,shift]
  apply sum_congr rfl
  intro r b
  have a := mem_range_succ_iff.mp b
  rw [raw,if_pos (by omega),show N-(k-r) = N-k+r by omega,term,neg_pow,inv_pow]
  ring

theorem decreasing (h : k ≤ N) (d : r < k) : term N k (r+1) ≤ term N k r := by
  have n : 0 < N := by omega
  have b : ((N-k+r+1:ℕ):ℝ) ≤ (N:ℝ) * ((r:ℝ)+1) := by
    exact_mod_cast (show N-k+r+1 ≤ N*(r+1) from le_trans (by omega : N-k+r+1 ≤ N)
      (Nat.le_mul_of_pos_right _ (by omega)))
  rw [term,term,← Nat.add_assoc,Nat.factorial_succ,Nat.factorial_succ r,pow_succ,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_succ r]
  field_simp
  exact b

theorem weight_zero (N : ℕ) : weight N 0 = (N.factorial:ℝ) := by
  simp [formula (Nat.zero_le N),term]

theorem weight_one (h : 0 < N) : weight N 1 = 0 := by
  rw [formula h]
  simp [sum_range_succ,term,Nat.sub_add_cancel h]
  rw [show N.factorial = N*(N-1).factorial by
    cases N with
    | zero => omega
    | succ j => simp [Nat.factorial_succ]]
  push_cast
  field_simp
  ring

theorem weight_positive (h : k ≤ N) (d : k ≠ 1) : 0 < weight N k := by
  rcases k.eq_zero_or_pos with z|v
  · rw [z,weight_zero]; positivity
  have n : 0 < N := by omega
  have b : term N k 1 < term N k 0 := by
    simp [term,Nat.factorial_succ]
    field_simp
    exact_mod_cast (show N-k+1 < N by omega)
  rw [formula h]
  exact lt_of_lt_of_le (sub_pos.mpr b)
    (alternating (term N k) k (fun _ => by unfold term; positivity) (fun _ => decreasing h)).1

theorem weight_nonneg (h : k ≤ N) : 0 ≤ weight N k := by
  by_cases d : k = 1
  · subst k; rw [weight_one h]
  exact (weight_positive h d).le

end
end Theory.Droplet.Vacancy
end

/- math/DropletMomentFit.lean -/
section
/-!
# Positive radial laws for projected vacancies

The column in the measurement problem is the translated ladder weight.
We use ordinary finite positive measures, with all moments finite and
strictly positive. Finite atomic formulas therefore give actual fits,
including when only some ratios are specified.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open MeasureTheory UnsolvedTargets.DropletProbe

variable {N k q i j : ℕ} {s : Finset (ℕ × ℕ)}

theorem column_eq (h : k ≤ N) : column N k = Vacancy.weight N k := by
  rw [Vacancy.formula h]
  simp only [column, Vacancy.term, mul_div_assoc]

theorem positive (h : k ≤ N) (n : k ≠ 1) : 0 < column N k := by
  rw [column_eq h]
  exact Vacancy.weight_positive h n

def target (N k q : ℕ) := column N (k-q) / column N k

theorem target_pos (a : 2 ≤ q) (b : q ≤ k) (c : k ≤ N) (d : k-q ≠ 1) :
    0 < target N k q := div_pos (positive (by omega) d) (positive c (by omega))

structure Law (μ : Measure ℝ) : Prop where
  support : ∀ᵐ x ∂μ, 0 ≤ x
  finite : ∀ j : ℕ, Integrable (fun x => x^j) μ
  pos : ∀ j, 0 < moment μ j

def Represents (m : ℕ → ℝ) := ∃ μ : Measure ℝ, Law μ ∧ ∀ j, moment μ j = m j

theorem atom {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Represents (fun j => a*x^j) := by
  let μ := ENNReal.ofReal a • Measure.dirac x
  have f (j : ℕ) : moment μ j = a*x^j := by
    simp [moment,μ,integral_smul_measure,ENNReal.toReal_ofReal ha.le]
  refine ⟨μ,⟨?_,?_,fun j => by rw [f]; positivity⟩,f⟩
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact hx.le
  intro j
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem Represents.add {m n : ℕ → ℝ} (a : Represents m) (b : Represents n) :
    Represents (fun j => m j + n j) := by
  obtain ⟨μ,hμ,e⟩ := a
  obtain ⟨ν,hν,f⟩ := b
  have k (j : ℕ) : moment (μ+ν) j = m j + n j := by
    rw [← e,← f,moment,moment,moment,integral_add_measure (hμ.finite j) (hν.finite j)]
  refine ⟨μ+ν,⟨ae_add_measure_iff.mpr ⟨hμ.support,hν.support⟩,
    fun j => (hμ.finite j).add_measure (hν.finite j),?_⟩,k⟩
  intro j
  rw [k,← e,← f]
  exact add_pos (hμ.pos j) (hν.pos j)

theorem unit : Represents (fun _ => 1) := by
  simpa using (atom (a := 1) (x := 1) zero_lt_one zero_lt_one)

theorem realize {m : ℕ → ℝ} (a : Represents m) {g : ℕ → ℝ} (b : ∀ q, 0 < g q)
    (e : ∀ z ∈ s, g z.2 * (m (N-z.1+z.2) / m (N-z.1)) = target N z.1 z.2) :
    fits N s := by
  obtain ⟨μ,h,k⟩ := a
  refine ⟨μ,g,h.support,fun j => ⟨h.finite j,h.pos j⟩,b,fun z hz => ?_⟩
  rw [k,k]
  exact e z hz

theorem all_readings {m : ℕ → ℝ} (a : Represents m)
    (e : ∀ k ≤ N, k ≠ 1 → m (N-k) = column N k) (h : allowed N s) : fits N s := by
  refine realize a (g := fun _ => 1) (fun _ => zero_lt_one) ?_
  rintro ⟨k,q⟩ hz
  have u := h _ hz
  dsimp at u ⊢
  rw [one_mul,show N-k+q = N-(k-q) by omega,e _ (by omega) (by omega),
    e k (by omega) (by omega),target]

theorem gain_only (h : allowed N s) (inj : Set.InjOn Prod.snd (s : Set (ℕ × ℕ))) :
    fits N s := by
  classical
  let P := fun q => ∃ z ∈ s, z.2 = q
  let g := fun q => if e : P q then target N e.choose.1 q else 1
  have f (z : ℕ × ℕ) (hz : z ∈ s) : g z.2 = target N z.1 z.2 := by
    have p : P z.2 := ⟨z,hz,rfl⟩
    have k := inj p.choose_spec.1 hz p.choose_spec.2
    simp only [g,dif_pos p,k]
  refine realize unit (g := g) ?_ (fun z hz => by simp [f z hz])
  intro q
  by_cases e : P q
  · obtain ⟨z,hz,rfl⟩ := e
    rw [f z hz]
    exact target_pos (h z hz).1 (h z hz).2.1 (h z hz).2.2.1 (h z hz).2.2.2
  simp [g,e]

theorem singleton (h : allowed N s) (l : s.card ≤ 1) : fits N s :=
  gain_only h (fun _ ha _ hb _ => Finset.card_le_one.mp l _ ha _ hb)

end
end Theory.Droplet.MomentFit
end

/- math/DropletMomentOrder.lean -/
section
/-!
# The order test for two moments of one empirical probe

For a positive radial law, the ratio of moments q steps apart increases
with the starting exponent. Conversely every ordered pair of positive
ratios can be realized after a single common calibration. A two-atom law
is enough, for any separation of the starting exponents.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open MeasureTheory UnsolvedTargets.DropletProbe Set

variable {μ : Measure ℝ} {m n q : ℕ}

theorem Law.step (h : Law μ) (m q : ℕ) :
    moment μ (m+q) / moment μ m ≤ moment μ (m+1+q) / moment μ (m+1) := by
  let a := moment μ (m+1) / moment μ m
  have ha : 0 ≤ a := (div_pos (h.pos _) (h.pos _)).le
  have k : 0 ≤ ∫ x : ℝ, (x^(m+q+1) - a*x^(m+q)) -
      a^q*(x^(m+1)-a*x^m) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [h.support] with x hx
    have w : 0 ≤ (x-a)*(x^q-a^q) := by
      rcases le_total x a with l|l
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx l _))
      exact mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (pow_le_pow_left₀ ha l _))
    have e : (x^(m+q+1)-a*x^(m+q))-a^q*(x^(m+1)-a*x^m) =
        x^m*((x-a)*(x^q-a^q)) := by rw [pow_succ,pow_succ,pow_add]; ring
    rw [e]
    exact mul_nonneg (pow_nonneg hx m) w
  have t (i : ℕ) : Integrable (fun x => x^(i+1)-a*x^i) μ := (h.finite (i+1)).sub ((h.finite i).const_mul a)
  rw [integral_sub (t _) ((t _).const_mul _),integral_const_mul,
    integral_sub (h.finite _) ((h.finite _).const_mul _),
    integral_sub (h.finite _) ((h.finite _).const_mul _),
    integral_const_mul,integral_const_mul] at k
  change 0 ≤ (moment μ (m+q+1) - a*moment μ (m+q)) -
    a^q * (moment μ (m+1) - a*moment μ m) at k
  have e : a * moment μ m = moment μ (m+1) := div_mul_cancel₀ _ (h.pos m).ne'
  rw [e,sub_self,mul_zero,sub_zero,sub_nonneg,show m+q+1 = m+1+q by omega] at k
  rw [div_le_div_iff₀ (h.pos _) (h.pos _),← e,mul_comm _ (a*_),
    mul_assoc, mul_comm (moment μ m),← mul_assoc]
  exact mul_le_mul_of_nonneg_right k (h.pos _).le

theorem Law.ordered (h : Law μ) (q : ℕ) : Monotone fun i => moment μ (i+q) / moment μ i :=
  monotone_nat_of_le_succ (fun i => h.step i q)

theorem necessary {N k l : ℕ} (h : fits N {(k,q),(l,q)}) (d : l ≤ k) :
    target N k q ≤ target N l q := by
  obtain ⟨μ,g,s,m,p,r⟩ := h
  have w : Law μ := ⟨s,fun i => (m i).1,fun i => (m i).2⟩
  have a := r (k,q) (by simp)
  have b := r (l,q) (by simp)
  unfold target
  dsimp at a b
  rw [← a,← b]
  exact mul_le_mul_of_nonneg_left (w.ordered q (Nat.sub_le_sub_left d N)) (p q).le

/-- Unnormalized moments of two atoms at 1 and t. -/
def line (m : ℕ) (t : ℝ) (j : ℕ) := t^(m+1) + t^j

variable {A B t : ℝ}

theorem line_pos (m j : ℕ) (ht : 1 ≤ t) : 0 < line m t j := by
  have : 0 < t := by linarith
  unfold line
  positivity

theorem line_real (m : ℕ) (ht : 1 ≤ t) : Represents (line m t) := by
  have p : 0 < t := by linarith
  unfold line
  simpa using
    (atom (a := t^(m+1)) (x := 1) (by positivity) zero_lt_one).add (atom zero_lt_one p)

def compare (m n q : ℕ) (A B t : ℝ) :=
  A * line m t (n+q) * line m t m - B * line m t (m+q) * line m t n

theorem line_large (hm : m < n) (hq : 0 < q) (ha : 0 < A) (hab : A ≤ B)
    (ht : 1 ≤ t) (hs : A*t = 4*B) : 0 ≤ compare m n q A B t := by
  have hb := ha.trans_le hab
  have p : 0 < t := by linarith
  have l : line m t n ≤ 2*t^n := by
    unfold line
    linarith [pow_le_pow_right₀ ht (show m+1 ≤ n from hm)]
  have r : line m t (m+q) ≤ 2*t^(m+q) := by
    unfold line
    linarith [pow_le_pow_right₀ ht (show m+1 ≤ m+q by omega)]
  rw [compare,sub_nonneg]
  have d : t^(m+1) ≤ line m t m := le_add_of_nonneg_right (by positivity)
  have e : t^(n+q) ≤ line m t (n+q) := le_add_of_nonneg_left (by positivity)
  have b := line_pos m (m+q) ht
  have c := line_pos m n ht
  have y := line_pos m (n+q) ht
  calc
    _ ≤ B*(2*t^(m+q))*(2*t^n) := by gcongr
    _ = A*t^(n+q)*t^(m+1) := by
      rw [pow_add,pow_add,pow_succ]
      linear_combination -(t^n*t^m*t^q)*hs
    _ ≤ _ := by gcongr

theorem two_ratios (hm : m < n) (hq : 0 < q) (ha : 0 < A) (hab : A ≤ B) :
    ∃ (f : ℕ → ℝ) (g : ℝ), Represents f ∧ 0 < g ∧
      g*(f (m+q)/f m) = A ∧ g*(f (n+q)/f n) = B := by
  have ht : 1 ≤ 4*B/A := (one_le_div ha).mpr (by linarith)
  have z : compare m n q A B 1 ≤ 0 := by
    simp only [compare,line,one_pow]
    linarith
  have w := line_large hm hq ha hab ht (show A*(4*B/A) = 4*B by field_simp)
  have c : Continuous (compare m n q A B) := by unfold compare line; fun_prop
  obtain ⟨t,l,e⟩ := intermediate_value_Icc ht c.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨z,w⟩)
  have f := line_pos m m l.1
  have p := line_pos m (m+q) l.1
  have r := line_pos m n l.1
  refine ⟨line m t,A*line m t m / line m t (m+q),line_real m l.1,
    by positivity,by field_simp,?_⟩
  unfold compare at e
  field_simp
  linear_combination e

theorem pair_iff {N k l : ℕ} (a : allowed N {(k,q),(l,q)}) (d : l ≤ k) :
    fits N {(k,q),(l,q)} ↔ target N k q ≤ target N l q := by
  refine ⟨fun h => necessary h d,?_⟩
  intro h
  rcases d.eq_or_lt with e|e
  · subst l
    exact singleton a (by simp)
  have u := a (k,q) (by simp)
  have v := a (l,q) (by simp)
  dsimp at u v
  obtain ⟨f,g,hf,hg,b,c⟩ := two_ratios (m := N-k) (n := N-l) (q := q)
    (by omega) (by omega) (target_pos u.1 u.2.1 u.2.2.1 u.2.2.2) h
  refine realize hf (g := fun _ => g) (fun _ => hg) ?_
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact b
  exact c

theorem no_common_order {N k l p : ℕ} (a : allowed N {(k,q),(l,p)}) (h : q ≠ p) :
    fits N {(k,q),(l,p)} := by
  apply gain_only a
  intro i hi j hj e
  simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all

theorem at_most_two {N : ℕ} {s : Finset (ℕ × ℕ)} (a : allowed N s)
    (l : s.card ≤ 2)
    (h : ∀ k i q, allowed N {(k,q),(i,q)} → i ≤ k → target N k q ≤ target N i q) :
    fits N s := by
  rcases l.eq_or_lt with e|e
  · obtain ⟨⟨k,q⟩,⟨i,p⟩,_,rfl⟩ := Finset.card_eq_two.mp e
    by_cases b : q = p
    · subst p
      rcases le_total i k with d|d
      · exact (pair_iff a d).mpr (h _ _ _ a d)
      rw [Finset.pair_comm] at a ⊢
      exact (pair_iff a d).mpr (h _ _ _ a d)
    exact no_common_order a b
  exact singleton a (by omega)

end
end Theory.Droplet.MomentFit
end

/- math/DropletThreeWeights.lean -/
section
/-!
# Two weights matching the ratio of the two successive increases

The proposed support is at z and 1 with 0 < z < 1. Write x,y for
the powers of z corresponding to the gaps between the three indices.
The weight formulas are clipped for the intermediate value argument.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


open Set Filter Topology

def firstWeight (k x y : ℝ) := max (1-y-k*y*(1-x)) 0
def lastWeight (k x y : ℝ) := max (k*(1-x)-x*(1-y)) 0

def balance (X Y x v a b : ℝ) :=
  X*(v*b+a)*(b+x*a) - Y*(v*b+x*a)*(b+a)

variable {X Y k x y v a b : ℝ}

theorem weights_pos (p : 0 < k) (u : x < 1) (w : y < 1) :
    0 < firstWeight k x y + lastWeight k x y := by
  unfold firstWeight lastWeight
  have h := mul_pos (mul_pos (sub_pos.mpr u) (sub_pos.mpr w)) (add_pos zero_lt_one p)
  linarith only [h,le_max_left (1-y-k*y*(1-x)) 0,le_max_left (k*(1-x)-x*(1-y)) 0]

theorem full_weights (p : 0 < x) (q : 0 < v) (t : X < Y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w : 0 < a+b) (e : balance X Y x v a b = 0) :
    0 < a ∧ 0 < b := by
  unfold balance at e
  constructor
  · rcases ha.eq_or_lt with rfl|l
    · rw [zero_add] at w
      linarith only [e,mul_pos (sub_pos.mpr t) (mul_pos q (sq_pos_of_pos w))]
    exact l
  rcases hb.eq_or_lt with rfl|l
  · rw [add_zero] at w
    linarith only [e,mul_pos (sub_pos.mpr t) (mul_pos p (sq_pos_of_pos w))]
  exact l

theorem balance_neg (p : 0 < X) (u : 0 < x) (pv : 0 < v) (j : v ≤ 1) (t : X < Y*v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w : 0 < a+b) : balance X Y x v a b < 0 := by
  have h : 0 < b+a := by rwa [add_comm]
  have r : 0 < b+x*a := by
    rcases ha.eq_or_lt with rfl|l
    · simpa using h
    positivity
  have ht : 0 < Y := pos_of_mul_pos_left (p.trans t) pv.le
  unfold balance
  have e := mul_nonneg (sub_nonneg.mpr j) hb
  have f := mul_nonneg (sub_nonneg.mpr j) (mul_nonneg u.le ha)
  apply sub_neg.mpr
  calc
    _ ≤ X*(b+a)*(b+x*a) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [e]) p.le) r.le
    _ < Y*v*(b+a)*(b+x*a) := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right t h) r
    _ ≤ _ := by linarith only [mul_nonneg (mul_pos ht h).le f]

end
end Theory.Droplet.MomentFit
end

/- math/DropletThreeRoot.lean -/
section
/-!
# A positive solution of the three-point interpolation equation

A continuous expression changes sign before z reaches one. A root
cannot be supported at only one endpoint.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


open Set Filter Topology
variable {X Y k : ℝ} {p r q : ℕ}

theorem two_weights (u : 0 < X) (h : X < Y) (l : 0 < k)
    (d : 0 < p) (e : 0 < r) (f : 0 < q) :
    ∃ z a b : ℝ, 0 < z ∧ z < 1 ∧ 0 < a ∧ 0 < b ∧ balance X Y (z^p) (z^q) a b = 0 ∧
      (1-z^r)*(b+z^p*a) = k*(1-z^p)*(z^r*b+a) := by
  let A (z : ℝ) := firstWeight k (z^p) (z^r)
  let B (z : ℝ) := lastWeight k (z^p) (z^r)
  let F (z : ℝ) := balance X Y (z^p) (z^q) (A z) (B z)
  have c : Continuous F := by unfold F A B balance firstWeight lastWeight; fun_prop
  have w : 0 < F 0 := by
    simp only [F,balance,A,B,firstWeight,lastWeight,zero_pow d.ne',zero_pow e.ne',
      zero_pow f.ne',sub_zero,mul_one,mul_zero,zero_mul,add_zero,zero_add,
      max_eq_left l.le,max_eq_left zero_le_one]
    positivity
  have m : Tendsto (fun z : ℝ => Y*z^q) (𝓝[<] 1) (𝓝 Y) := by
    have h₁ : Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa only [one_pow,mul_one] using (h₁.pow q).const_mul Y
  obtain ⟨t,i,j,v⟩ := ((m.eventually (Ioi_mem_nhds h)).and
    (((show Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds zero_lt_one)).and self_mem_nhdsWithin)).exists
  have endpt : F t < 0 := balance_neg u (pow_pos j _) (pow_pos j _)
    (pow_le_one₀ j.le (le_of_lt v)) i (le_max_right _ _) (le_max_right _ _)
    (weights_pos l (pow_lt_one₀ j.le v d.ne') (pow_lt_one₀ j.le v e.ne'))
  obtain ⟨z,a,b⟩ := intermediate_value_Icc' j.le c.continuousOn
    (show (0:ℝ) ∈ Icc (F t) (F 0) from ⟨endpt.le,w.le⟩)
  have y := a.2.trans_lt (show t < 1 from v)
  have x : 0 < z := a.1.lt_of_ne fun z0 => by subst z; exact w.ne b.symm
  have k' := full_weights (pow_pos x p) (pow_pos x q) h (le_max_right _ _) (le_max_right _ _)
    (weights_pos l (pow_lt_one₀ x.le y d.ne') (pow_lt_one₀ x.le y e.ne')) b
  refine ⟨z,A z,B z,x,y,k'.1,k'.2,b,?_⟩
  obtain ⟨g,g'⟩ := k'
  simp only [lt_max_iff,lt_self_iff_false,or_false] at g g'
  unfold A B firstWeight lastWeight
  rw [max_eq_left g.le,max_eq_left g'.le]
  ring

end
end Theory.Droplet.MomentFit
end

/- math/DropletThreeLevels.lean -/
section
/-!
# Interpolation of arbitrary strictly increasing triples by two atoms

The spacings need not be equal. The gain is common at all three
starting exponents and is chosen along with the positive measure.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


variable {X Y Z x y v a b g : ℝ} {p q r m : ℕ}

theorem endpoint (d : 0 < x) (e : 0 < y) (u : x < 1) (j : 0 < a) (l : 0 < b)
    (h : X < Y) (t : g*((v*b+x*a)/(b+x*a)) = X) (f : g*((v*b+a)/(b+a)) = Y)
    (k : (1-y)*(b+x*a) = ((Z-Y)/(Y-X))*(1-x)*(y*b+a)) :
    g*((v*y*b+a)/(y*b+a)) = Z := by
  have i : g*((v*y*b+a)/(y*b+a))-Y = g*(1-v)*a*b*(1-y)/((b+a)*(y*b+a)) := by
    rw [← f]
    field_simp
    ring
  have o : Y-X = g*(1-v)*a*b*(1-x)/((b+a)*(b+x*a)) := by
    rw [← t,← f]
    field_simp
    ring
  have w : (1-y)*(b+x*a)*(Y-X) = (Z-Y)*(1-x)*(y*b+a) := by
    rw [k]
    have n := sub_pos.mpr h
    field_simp
  have s : (g*((v*y*b+a)/(y*b+a))-Y)*(1-x)*(y*b+a) = (Z-Y)*(1-x)*(y*b+a) := by
    rw [← w,i,o]
    field_simp
  have n := mul_right_cancel₀ (by positivity : y*b+a ≠ 0) s
  exact sub_left_inj.mp (mul_right_cancel₀ (sub_pos.mpr u).ne' n)

theorem interpolate (u : 0 < X) (h : X < Y) (t : Y < Z)
    (d : 0 < p) (e : 0 < r) (f : 0 < q) (m : ℕ) :
    ∃ (A : ℕ → ℝ) (g : ℝ), Represents A ∧ 0 < g ∧
      g * (A (m+q) / A m) = X ∧
      g * (A (m+p+q) / A (m+p)) = Y ∧
      g * (A (m+p+r+q) / A (m+p+r)) = Z := by
  obtain ⟨z,a,b,j,k,l,w,c,o⟩ := two_weights u h (div_pos (sub_pos.mpr t) (sub_pos.mpr h)) d e f
  let g := Y*((b+a)/(z^q*b+a))
  have vg := u.trans h
  have pg : 0 < g := by unfold g; positivity
  have m₁ : g*((z^q*b+z^p*a)/(b+z^p*a)) = X := by
    unfold g
    unfold balance at c
    field_simp
    linarith only [c]
  have m₂ : g*((z^q*b+a)/(b+a)) = Y := by
    unfold g
    field_simp
  have m₃ := endpoint (pow_pos j p) (pow_pos j r) (pow_lt_one₀ j.le k d.ne') l w h m₁ m₂ o
  let A := fun n : ℕ => b*z^n + (z^(m+p)*a)*1^n
  have rep : Represents A :=
    (atom w j).add (atom (show 0 < z^(m+p)*a by positivity) one_pos)
  refine ⟨A,g,rep,pg,?_,?_,?_⟩
  · rw [← m₁]
    simp only [A,one_pow,mul_one,pow_add]
    field_simp
  · rw [← m₂]
    simp only [A,one_pow,mul_one,pow_add]
    field_simp
  rw [← m₃]
  simp only [A,one_pow,mul_one,pow_add]
  field_simp

end
end Theory.Droplet.MomentFit
end

/- math/DropletInteger.lean -/
section
/-!
# Integer certificates for the first two-reading reversal

The jth truncated sum is stored with the common denominator N^j j!.
A final rescaling gives all columns the same denominator N^N N!.
Thus a ratio comparison is checked by integer multiplication. Within
each order we only need adjacent legal charges, skipping charge q+1.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.DropletProbe

def numerator (N k : ℕ) : ℕ → ℤ
  | 0 => (N-k).factorial
  | j+1 => numerator N k j * (N:ℤ) * (j+1:ℤ) +
    (-1:ℤ)^(j+1) * (N-k+(j+1)).factorial

def scaled (N k : ℕ) : ℤ :=
  numerator N k k * (N:ℤ)^(N-k) * (k+1).ascFactorial (N-k)

variable {N k l q : ℕ}

theorem numerator_eq (hn : 0 < N) (k j : ℕ) :
    (numerator N k j:ℝ) = (N:ℝ)^j*j.factorial*
      ∑ i ∈ Finset.range (j+1),
        (-1:ℝ)^i * (Nat.factorial (N-k+i):ℝ) / ((N:ℝ)^i * Nat.factorial i) := by
  induction j with
  | zero => simp [numerator]
  | succ j ih =>
    rw [numerator,Finset.sum_range_succ]
    push_cast
    rw [ih,mul_add ((N:ℝ)^(j+1)*(j+1).factorial),
      mul_div_cancel₀ _ (show (N:ℝ)^(j+1)*(j+1).factorial ≠ 0 by positivity)]
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    ring

theorem scaled_eq (hn : 0 < N) (hk : k ≤ N) :
    (scaled N k:ℝ) = ((N:ℝ)^N*N.factorial)*column N k := by
  rw [scaled,column]
  push_cast
  rw [numerator_eq hn]
  have e : ((k.factorial:ℝ)*(k+1).ascFactorial (N-k)) = (N.factorial:ℝ) := by
    exact_mod_cast (Nat.factorial_mul_ascFactorial k (N-k)).trans
      (congrArg Nat.factorial (Nat.add_sub_of_le hk))
  have p : (N:ℝ)^k * N^(N-k) = (N:ℝ)^N := by rw [← pow_add,Nat.add_sub_of_le hk]
  rw [← e,← p]
  ring

theorem scaled_le (hn : 0 < N) (hk : k ≤ N) (hl : l ≤ N) (ka : k ≠ 1) (la : l ≠ 1) :
    scaled N (k-q)*scaled N l ≤ scaled N (l-q)*scaled N k ↔
    target N k q ≤ target N l q := by
  rw [target,target,div_le_div_iff₀ (positive hk ka) (positive hl la)]
  have h : 0 < ((N:ℝ)^N*N.factorial)^2 := by positivity
  rw [← mul_le_mul_iff_right₀ h]
  rw [← Int.cast_le (R := ℝ),Int.cast_mul,Int.cast_mul,scaled_eq hn (show k-q ≤ N by omega),
    scaled_eq hn hl,scaled_eq hn (show l-q ≤ N by omega),scaled_eq hn hk]
  ring_nf

def prev (k q : ℕ) := if k = q+2 then q else k-1

def testOrder (N : ℕ) : Bool :=
  (List.range (N+1)).all fun k => (List.range (k+1)).all fun q =>
    decide (2 ≤ q ∧ q+2 ≤ k →
      scaled N (k-q) * scaled N (prev k q) ≤ scaled N (prev k q-q) * scaled N k)

theorem step_le (hn : 0 < N) (ok : testOrder N = true) (hk : k ≤ N)
    (hq : 2 ≤ q) (h : q+2 ≤ k) : target N k q ≤ target N (prev k q) q := by
  have a := List.all_eq_true.mp ok k (List.mem_range.mpr (by omega))
  have b := of_decide_eq_true (List.all_eq_true.mp a q (List.mem_range.mpr (by omega)))
  have hp : q ≤ prev k q ∧ prev k q < k := by unfold prev; split <;> omega
  exact (scaled_le hn hk (by omega) (by omega) (by omega)).mp (b ⟨hq,h⟩)

theorem order_le (hn : 0 < N) (ok : testOrder N = true) (hk : k ≤ N)
    (hq : 2 ≤ q) (hl : q ≤ l) (hlk : l ≤ k) (el : l-q ≠ 1) (ek : k-q ≠ 1) :
    target N k q ≤ target N l q := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases hlk.eq_or_lt with e|e
    · rw [e]
    have hp : l ≤ prev k q ∧ prev k q < k ∧ prev k q-q ≠ 1 := by
      unfold prev
      split <;> omega
    exact (step_le hn ok hk hq (by omega)).trans
      (ih _ hp.2.1 (by omega) hp.1 hp.2.2)

set_option maxHeartbeats 5000000 in
theorem below26 : (List.range 26).all testOrder = true := by decide +kernel

theorem reversal : ¬fits 26 {(6,2),(5,2)} := by
  intro h
  have bad := (scaled_le (N := 26) (k := 6) (l := 5) (q := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).mpr (necessary h (by decide))
  exact (by decide +kernel : ¬scaled 26 (6-2)*scaled 26 5 ≤ scaled 26 (5-2)*scaled 26 6) bad

end
end Theory.Droplet.MomentFit
end

/- math/DropletStrictOrder.lean -/
section
/-!
# Strict increase of all admissible equal-order ratios below rank 26

The earlier non-strict check is enough for a pair. Interpolation at
three distinct starting exponents uses strict increase. This is the
entire finite interval required by the lower bound.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


variable {N k l q : ℕ}

def strictTest (N : ℕ) : Bool :=
  (List.range (N+1)).all fun k => (List.range (k+1)).all fun q =>
    decide (2 ≤ q ∧ q+2 ≤ k →
      scaled N (k-q) * scaled N (prev k q) < scaled N (prev k q-q) * scaled N k)

set_option maxHeartbeats 6000000 in
theorem strict_below : (List.range 26).all strictTest = true := by decide +kernel

theorem target_lt (hn : N < 26) (hk : k ≤ N) (hq : 2 ≤ q) (hl : q ≤ l)
    (hlk : l < k) (el : l-q ≠ 1) (ek : k-q ≠ 1) : target N k q < target N l q := by
  have ok := List.all_eq_true.mp strict_below N (List.mem_range.mpr hn)
  have a := List.all_eq_true.mp ok k (List.mem_range.mpr (by omega))
  have b := of_decide_eq_true (List.all_eq_true.mp a q (List.mem_range.mpr (by omega)))
  have hp : l ≤ prev k q ∧ prev k q < k ∧ prev k q-q ≠ 1 := by
    unfold prev
    split <;> omega
  refine lt_of_lt_of_le ?_ (order_le (k:=prev k q) (q:=q) (by omega)
    (List.all_eq_true.mp below26 N (List.mem_range.mpr hn)) (by omega) hq hl hp.1 el hp.2.2)
  exact lt_of_not_ge fun v => (b ⟨hq,by omega⟩).not_ge ((scaled_le (by omega)
    (by omega) hk (by omega) (by omega)).mpr v)

end
end Theory.Droplet.MomentFit
end

/- math/DropletSevenWitness.lean -/
section
/-!
# A positive polynomial with no sixth-order term

The coefficient at six vanishes, so the witness never uses a moment
of the missing charge-one state. It is nonnegative on the whole
nonnegative axis. At rank seven it will have a strictly negative value
on the normalized experimental moments.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open MeasureTheory UnsolvedTargets.DropletProbe

def coeff : Fin 8 → ℝ := ![21600,-102119,155918,-83207,16846,-974,0,1]

def test (m : ℕ → ℝ) :=
  21600*m 0 - 102119*m 1 + 155918*m 2 - 83207*m 3 + 16846*m 4 - 974*m 5 + m 7

theorem expansion (m : ℕ → ℝ) : (∑ i : Fin 8, coeff i*m i.val) = test m := by
  norm_num [Fin.sum_univ_succ,coeff,test]
  ring

theorem sos (x : ℝ) :
    test (fun j => x^j) = 24*(-30+71*x-24*x^2+x^3)^2 + x*(11+17*x-12*x^2+x^3)^2 := by
  unfold test
  ring

theorem Law.test_nonneg {μ : Measure ℝ} (h : Law μ) {b : ℝ} (hb : 0 < b) :
    0 ≤ test (fun i => b^i * moment μ i) := by
  let f := fun (i : Fin 8) (x : ℝ) => (coeff i*b^i.val)*x^i.val
  have k : 0 ≤ ∫ x, ∑ i, f i x ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [h.support] with x hx
    have e : (∑ i, f i x) = test (fun j => (b*x)^j) := by
      rw [← expansion]
      simp only [f,mul_pow,mul_assoc]
    rw [e,sos]
    positivity
  rw [integral_finsetSum _ (fun i _ => (h.finite i.val).const_mul (coeff i*b^i.val))] at k
  rw [← expansion]
  simpa only [f,integral_const_mul,mul_assoc,moment] using k

theorem negative : test (fun j => column 7 (7-j)) = -6735738896/823543 := by
  norm_num [test,column,Finset.sum_range_succ,Nat.factorial]

theorem scale_test (a : ℝ) (m : ℕ → ℝ) : test (fun i => a*m i) = a*test m := by
  unfold test
  ring

/-- Two common gains on the seven selected transitions leave only
a mass normalization and one dilation of the radial coordinate. -/
theorem calibrate {u v : ℝ} (hu : 0 < u) (hv : 0 < v) {r : ℕ → ℝ} (h : 0 < r 4)
    (e0 : u*r 2 = r 0) (e1 : u*r 3 = r 1) (e2 : u*r 4 = r 2)
    (e3 : u*r 5 = r 3) (e5 : u*r 7 = r 5) (g0 : v*r 3 = r 0) (g1 : v*r 4 = r 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ j ≤ 7, j ≠ 6 → b^j*r j = r 0 := by
  have s : v^2 = u^3 := by
    apply mul_right_cancel₀ h.ne'
    linear_combination v*g1 - v*e1 + u*g0 - u*e0 - u^2*e2
  let b := v/u
  have sqb : b^2 = u := by
    unfold b
    rw [div_pow,s]
    field_simp
  have cub : b*u = v := div_mul_cancel₀ _ hu.ne'
  have first : b*r 1 = r 0 := by rw [← e1,← mul_assoc,cub,g0]
  have next (j : ℕ) (a : b^j*r j = r 0) (e : u*r (j+2) = r j) :
      b^(j+2)*r (j+2) = r 0 := by rw [pow_add,sqb,mul_assoc,e,a]
  have zero : b^0*r 0 = r 0 := by simp
  have two := next 0 zero e0
  have three := next 1 (by simpa using first) e1
  have five := next 3 three e3
  refine ⟨b,by unfold b; positivity,?_⟩
  intro j hj h6
  interval_cases j
  · exact zero
  · simpa using first
  · exact two
  · exact three
  · exact next 2 two e2
  · exact five
  · exact (h6 rfl).elim
  exact next 5 five e5

end
end Theory.Droplet.MomentFit
end

/- math/DropletSeven.lean -/
section
/-!
# Seven readings rule out every nonnegative radial law at rank seven

There is a common independent gain for each of orders two and three.
The two order-three readings link the two parity chains and fix their
relative scales. No order-one reading or charge-one moment is used.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.DropletProbe MeasureTheory

def seven : Finset (ℕ × ℕ) := {(2,2),(4,2),(5,2),(6,2),(7,2),(7,3),(6,3)}

theorem legal : allowed 7 seven ∧ seven.card = 7 := by
  constructor
  · intro z hz
    simp only [seven,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with h|h|h|h|h|h|h <;> subst z <;> decide
  decide

theorem normalize {N i q : ℕ} {g : ℕ → ℝ} {μ : Measure ℝ} (p : ∀ j, 0 < moment μ j)
    {s : Finset (ℕ × ℕ)} (a : allowed N s)
    (f : ∀ z ∈ s, g z.2 * (moment μ (N-z.1+z.2) / moment μ (N-z.1)) =
      column N (z.1-z.2) / column N z.1)
    (hi : i ≤ N) (hz : (N-i,q) ∈ s) :
    g q * (moment μ (i+q) / column N (N-(i+q))) = moment μ i / column N (N-i) := by
  have b := a _ hz
  have e := f _ hz
  dsimp at b e
  rw [Nat.sub_sub_self hi,Nat.sub_sub] at e
  have u := positive (N := N) (k := N-i) (by omega) (by omega)
  have v := positive (N := N) (k := N-(i+q)) (by omega) (by omega)
  rw [← mul_div_assoc,div_eq_div_iff (p i).ne' u.ne'] at e
  rw [← mul_div_assoc,div_eq_div_iff v.ne' u.ne',e,mul_comm _ (moment μ i)]

theorem no_seven : ¬fits 7 seven := by
  rintro ⟨μ,g,hμ,h,hg,f⟩
  have a : Law μ := ⟨hμ,fun i => (h i).1,fun i => (h i).2⟩
  let m := fun i => column 7 (7-i)
  let r := fun i => moment μ i / m i
  have p (i : ℕ) (hi : i ≤ 7) (ne : i ≠ 6) : 0 < m i :=
    positive (by omega) (by omega)
  have eq (i q : ℕ) (hi : i ≤ 7) (hz : (7-i,q) ∈ seven) : g q*r (i+q) = r i :=
    normalize a.pos legal.1 f hi hz
  obtain ⟨b,hb,hb'⟩ := calibrate (hg 2) (hg 3) (r := r)
    (div_pos (a.pos _) (p 4 (by decide) (by decide)))
    (eq 0 2 (by decide) (by decide)) (eq 1 2 (by decide) (by decide))
    (eq 2 2 (by decide) (by decide)) (eq 3 2 (by decide) (by decide))
    (eq 5 2 (by decide) (by decide)) (eq 0 3 (by decide) (by decide))
    (eq 1 3 (by decide) (by decide))
  have e (i : ℕ) (hi : i ≤ 7) (ne : i ≠ 6) : b^i*moment μ i = r 0*m i := by
    rw [← hb' i hi ne,mul_assoc]
    exact congrArg (b^i * ·) (div_mul_cancel₀ _ (p i hi ne).ne').symm
  have k : test (fun i => b^i * moment μ i) = r 0*test m := by
    rw [← scale_test]
    simp only [test,e 0 (by decide) (by decide),e 1 (by decide) (by decide),e 2 (by decide) (by decide),
      e 3 (by decide) (by decide),e 4 (by decide) (by decide),e 5 (by decide) (by decide),
      e 7 (by decide) (by decide)]
  have d : test m < 0 := negative.trans_lt (by norm_num)
  have g0 : 0 < r 0 := div_pos (a.pos _) (p 0 (by decide) (by decide))
  exact (mul_neg_of_pos_of_neg g0 d).not_ge (k ▸ a.test_nonneg hb)

end
end Theory.Droplet.MomentFit
end

/- math/DropletSmallLaws.lean -/
section
/-!
# Exact atomic laws through rank six

The required exponents are 0 to N−2 and N. The missing exponent
corresponds to the zero charge-one vector. Each list of positive
masses works simultaneously for every permitted reading at that
rank, with every gain equal to one.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.DropletProbe

variable {s : Finset (ℕ × ℕ)}

set_option maxHeartbeats 1600000 in
theorem all2 (h : allowed 2 s) : fits 2 s := by
  have a0 := atom (a := 1/3) (x := 1) (by norm_num) (by norm_num)
  have a1 := atom (a := 5/12) (x := 2) (by norm_num) (by norm_num)
  refine all_readings ((a0.add a1)) ?_ h
  intro k hk ne
  interval_cases k <;> first | exact (ne rfl).elim | norm_num [column, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 1600000 in
theorem all3 (h : allowed 3 s) : fits 3 s := by
  have a0 := atom (a := 3/5) (x := 1/3) (by norm_num) (by norm_num)
  have a1 := atom (a := 16/135) (x := 3) (by norm_num) (by norm_num)
  have a2 := atom (a := 1/45) (x := 5) (by norm_num) (by norm_num)
  refine all_readings (((a0.add a1).add a2)) ?_ h
  intro k hk ne
  interval_cases k <;> first | exact (ne rfl).elim | norm_num [column, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 1600000 in
theorem all4 (h : allowed 4 s) : fits 4 s := by
  have a0 := atom (a := 386/525) (x := 1/2) (by norm_num) (by norm_num)
  have a1 := atom (a := 3/200) (x := 3) (by norm_num) (by norm_num)
  have a2 := atom (a := 43/896) (x := 4) (by norm_num) (by norm_num)
  have a3 := atom (a := 49/19200) (x := 8) (by norm_num) (by norm_num)
  refine all_readings ((((a0.add a1).add a2).add a3)) ?_ h
  intro k hk ne
  interval_cases k <;> first | exact (ne rfl).elim | norm_num [column, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 1600000 in
theorem all5 (h : allowed 5 s) : fits 5 s := by
  have a0 := atom (a := 704/1125) (x := 1/2) (by norm_num) (by norm_num)
  have a1 := atom (a := 37/450) (x := 1) (by norm_num) (by norm_num)
  have a2 := atom (a := 329/3000) (x := 2) (by norm_num) (by norm_num)
  have a3 := atom (a := 839/56250) (x := 5) (by norm_num) (by norm_num)
  have a4 := atom (a := 157/225000) (x := 10) (by norm_num) (by norm_num)
  refine all_readings (((((a0.add a1).add a2).add a3).add a4)) ?_ h
  intro k hk ne
  interval_cases k <;> first | exact (ne rfl).elim | norm_num [column, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 1600000 in
theorem all6 (h : allowed 6 s) : fits 6 s := by
  have a0 := atom (a := 46550962890625/117751117118229) (x := 1/50) (by norm_num) (by norm_num)
  have a1 := atom (a := 13301/9840768) (x := 1) (by norm_num) (by norm_num)
  have a2 := atom (a := 16532543/54860085) (x := 3/2) (by norm_num) (by norm_num)
  have a3 := atom (a := 4261342625/27296985024) (x := 8/5) (by norm_num) (by norm_num)
  have a4 := atom (a := 36377125/12714623712) (x := 39/5) (by norm_num) (by norm_num)
  have a5 := atom (a := 531206933/4053752749440) (x := 9) (by norm_num) (by norm_num)
  refine all_readings ((((((a0.add a1).add a2).add a3).add a4).add a5)) ?_ h
  intro k hk ne
  interval_cases k <;> first | exact (ne rfl).elim | norm_num [column, Finset.sum_range_succ, Nat.factorial]

theorem small {N : ℕ} (lo : 2 ≤ N) (hi : N ≤ 6) (h : allowed N s) : fits N s := by
  interval_cases N
  · exact all2 h
  · exact all3 h
  · exact all4 h
  · exact all5 h
  exact all6 h

end
end Theory.Droplet.MomentFit
end

/- math/DropletThreshold.lean -/
section
/-!
# Sharp rank thresholds for the positive moment model

All allowed readings are compatible through rank six. At rank seven
a seven-reading obstruction survives independent order gains. Among
tests with at most two readings, rank 26 is the first failure.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.DropletProbe

theorem pairs {N : ℕ} {s : Finset (ℕ × ℕ)} (hn : 2 ≤ N) (a : allowed N s)
    (h : N < 26) (l : s.card ≤ 2) : fits N s := by
  have ok := List.all_eq_true.mp below26 N (List.mem_range.mpr h)
  apply at_most_two a l
  intro k i q b d
  have g := b (k,q) (by simp)
  have f := b (i,q) (by simp)
  exact order_le (by omega) ok g.2.2.1 g.1 f.2.1 d f.2.2.2 g.2.2.2

theorem solution : UnsolvedTargets.dropletMomentThreshold := by
  refine ⟨?_,⟨seven,legal.1,legal.2.le,no_seven⟩,reversal⟩
  intro N hn s a b
  rcases b with h|h|⟨h,l⟩
  · exact small hn h a
  · exact singleton a h
  exact pairs hn a h l

end
end Theory.Droplet.MomentFit
end

/- math/DropletThreePowers.lean -/
section
/-!
# Three transitions never exclude a radial law below rank 26

Use the two-atom interpolation for a common order. If an order
occurs only once its gain can be chosen after fitting the others.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


variable {N k i j q r : ℕ} {s : Finset (ℕ × ℕ)}

theorem add_single (v : fits N s) (f : ∀ z ∈ s, z.2 ≠ q)
    (h : allowed N (insert (k,q) s)) : fits N (insert (k,q) s) := by
  obtain ⟨μ,g,l,m,p,e⟩ := v
  let b := moment μ (N-k+q) / moment μ (N-k)
  have pb : 0 < b := div_pos (m _).2 (m _).2
  have a := h (k,q) (Finset.mem_insert_self _ _)
  have t : 0 < target N k q := target_pos a.1 a.2.1 a.2.2.1 a.2.2.2
  refine ⟨μ,(fun n => if n = q then target N k q / b else g n),l,m,fun n => ?_,?_⟩
  · dsimp only
    split
    · exact div_pos t pb
    exact p _
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|u
  · simp only [if_true]
    exact div_mul_cancel₀ _ pb.ne'
  dsimp only
  rw [if_neg (f z u)]
  exact e z u

theorem ordered_three (hn : N < 26) (a : allowed N {(k,q),(i,q),(j,q)})
    (u : i < k) (v : j < i) : fits N {(k,q),(i,q),(j,q)} := by
  have k₁ := a (k,q) (by simp)
  have i₁ := a (i,q) (by simp)
  have j₁ := a (j,q) (by simp)
  dsimp only at k₁ i₁ j₁
  have o := target_pos k₁.1 k₁.2.1 k₁.2.2.1 k₁.2.2.2
  have b := target_lt hn k₁.2.2.1 k₁.1 i₁.2.1 u i₁.2.2.2 k₁.2.2.2
  have c := target_lt hn i₁.2.2.1 i₁.1 j₁.2.1 v j₁.2.2.2 i₁.2.2.2
  obtain ⟨A,g,m,w,x,y,z⟩ := interpolate (p:=k-i) (r:=i-j) (q:=q)
    o b c (by omega) (by omega) (by omega) (N-k)
  rw [show N-k+(k-i)=N-i by omega] at y z
  rw [show N-i+(i-j)=N-j by omega] at z
  refine realize m (g:=fun _ => g) (fun _ => w) ?_
  intro t ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact x
  · exact y
  exact z

theorem common_three (hn : N < 26) (a : allowed N {(k,q),(i,q),(j,q)})
    (x : k ≠ i) (y : k ≠ j) (z : i ≠ j) : fits N {(k,q),(i,q),(j,q)} := by
  have f (l m n : ℕ) (g : m < l) (h : n < m)
      (w : {(k,q),(i,q),(j,q)} = ({(l,q),(m,q),(n,q)} : Finset _)) :
      fits N {(k,q),(i,q),(j,q)} := by
    rw [w] at a ⊢
    exact ordered_three hn a g h
  rcases lt_or_gt_of_ne x with h|h
  · rcases lt_or_gt_of_ne z with l|l
    · exact f j i k l h (by ext; simp; tauto)
    rcases lt_or_gt_of_ne y with r|r
    · exact f i j k l r (by ext; simp; tauto)
    exact f i k j h r (by ext; simp; tauto)
  rcases lt_or_gt_of_ne y with l|l
  · exact f j k i l h (by ext; simp; tauto)
  rcases lt_or_gt_of_ne z with r|r
  · exact f k j i l r (by ext; simp; tauto)
  exact ordered_three hn a h r

end
end Theory.Droplet.MomentFit
end

/- math/DropletMomentCubic.lean -/
section
/-!
# A sharp cubic inequality for five moments of a positive measure

Integrate a polynomial nonnegative on the whole half-line. The
exponents are m plus 0, 2, 3, 4 and 6 times an arbitrary step.
No probability normalization or negative moment is required.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


def cubicTest (a b c d e u s : ℝ) :=
  u^6*a + 3*u^2*(u^2-s^2)*b + 2*s^3*c + 3*(u^2-s^2)*d + e

theorem cubic_identity (x u s : ℝ) :
    cubicTest 1 (x^2) (x^3) (x^4) (x^6) u s =
      (x^2-s*x+u^2)^2 * (x^2+2*s*x+u^2) := by
  unfold cubicTest
  ring

variable {μ : Measure ℝ} {u s : ℝ}

theorem Law.cubic (l : Law μ) (m h : ℕ) (hs : 0 ≤ s) (u : ℝ) :
    0 ≤ cubicTest (moment μ m) (moment μ (m+h*2)) (moment μ (m+h*3))
      (moment μ (m+h*4)) (moment μ (m+h*6)) u s := by
  let f := fun i : ℕ => fun x : ℝ => x^(m+h*i)
  have w : 0 ≤ ∫ x, cubicTest (x^m) (f 2 x) (f 3 x) (f 4 x) (f 6 x) u s ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [l.support] with x p
    have k : cubicTest (x^m) (f 2 x) (f 3 x) (f 4 x) (f 6 x) u s =
        x^m * cubicTest 1 ((x^h)^2) ((x^h)^3) ((x^h)^4) ((x^h)^6) u s := by
      simp only [cubicTest,f,pow_add,pow_mul]
      ring
    rw [k,cubic_identity]
    positivity
  have i (n : ℕ) : Integrable (f n) μ := l.finite _
  have a := (l.finite m).const_mul (u^6)
  have b := (i 2).const_mul (3*u^2*(u^2-s^2))
  have c := (i 3).const_mul (2*s^3)
  have d := (i 4).const_mul (3*(u^2-s^2))
  have ab : Integrable (fun x => u^6*x^m+3*u^2*(u^2-s^2)*f 2 x) μ := a.add b
  have abc : Integrable (fun x => u^6*x^m+3*u^2*(u^2-s^2)*f 2 x+2*s^3*f 3 x) μ :=
    ab.add c
  have abcd : Integrable (fun x => u^6*x^m+3*u^2*(u^2-s^2)*f 2 x+
      2*s^3*f 3 x+3*(u^2-s^2)*f 4 x) μ := abc.add d
  unfold cubicTest at w
  rw [integral_add abcd (i 6),integral_add abc d,
    integral_add ab c,integral_add a b,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul] at w
  exact w

theorem Law.center (l : Law μ) (m h : ℕ) :
    moment μ (m+h*3)^2 ≤ moment μ (m+h*2) * moment μ (m+h*4) := by
  have p := l.ordered h (show m+h*2 ≤ m+h*3 by omega)
  dsimp only at p
  rw [show m+h*2+h = m+h*3 by omega,show m+h*3+h = m+h*4 by omega,
    div_le_div_iff₀ (l.pos _) (l.pos _),← sq,mul_comm (moment μ (m+h*4))] at p
  exact p

theorem sum_bound {b d v u : ℝ} (e : v^2 = b*d) (hb : 0 < b) :
    2*u*v ≤ u^2*b+d := by
  apply le_of_mul_le_mul_left _ hb
  linarith only [sq_nonneg (u*b-v),e]

theorem cubic_bound {a b c d e u v l : ℝ}
    (hu : 0 < u) (hc : 0 < c) (hb : 0 < b)
    (t : u^6*a+e = 2*u^3*l) (q : v^2 = b*d) (k : c^2 ≤ b*d)
    (p : 0 ≤ cubicTest a b c d e u (2*u*v/c)) :
    v * (4*v^2 - 3*c^2) ≤ l*c^2 := by
  have w := mul_le_mul_of_nonneg_left (sum_bound (u:=u) q hb)
    (show 0 ≤ 3*u^2*(4*v^2-c^2) by
      have : 0 ≤ 4*v^2-c^2 := by linarith only [k,q,sq_nonneg v]
      positivity)
  have z := mul_nonneg (sq_nonneg c) p
  unfold cubicTest at z
  field_simp at z
  apply le_of_mul_le_mul_left _ (show 0 < 2*u^3 by positivity)
  linarith only [z,w,congrArg (· * c^2) t]


theorem cubic_square {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (k : c^2 ≤ b*d) (p : ∀ s : ℝ, 0 ≤ s → ∀ u : ℝ, 0 ≤ cubicTest a b c d e u s) :
    b*d * (4*(b*d)-3*c^2)^2 ≤ (c^2)^2*(a*e) := by
  let u : ℝ := (e/a)^((↑(6:ℕ) : ℝ)⁻¹)
  have hu : 0 < u := by unfold u; positivity
  have eq : u^6*a = e := by
    unfold u
    rw [Real.rpow_inv_natCast_pow (by positivity) (by decide),div_mul_cancel₀ _ ha.ne']
  let v := Real.sqrt (b*d)
  have q : v^2 = b*d := Real.sq_sqrt (by positivity)
  have hv : 0 < v := by unfold v; positivity
  have t : u^6*a+e = 2*u^3*(u^3*a) := by linarith only [eq]
  have y := cubic_bound hu hc hb t q k (p _ (by positivity) u)
  have w : 0 ≤ 4*v^2-3*c^2 := by linarith only [k,q,sq_nonneg v]
  have g := pow_le_pow_left₀ (mul_nonneg hv.le w) y 2
  rw [mul_pow,q,mul_pow,mul_pow,← pow_mul] at g
  rw [show a*e = u^(3*2)*a^2 by rw [← eq]; ring,mul_comm ((c^2)^2)]
  exact g

theorem Law.cubic_square (l : Law μ) (m h : ℕ) :
    let a := moment μ m
    let b := moment μ (m+h*2)
    let c := moment μ (m+h*3)
    let d := moment μ (m+h*4)
    let e := moment μ (m+h*6)
    b*d * (4*(b*d)-3*c^2)^2 ≤ (c^2)^2*(a*e) :=
  MomentFit.cubic_square (l.pos _) (l.pos _) (l.pos _) (l.pos _) (l.pos _) (l.center m h)
    fun _ z => l.cubic m h z

end
end Theory.Droplet.MomentFit
end

/- math/DropletRankPolynomials.lean -/
section
/-!
# The obstruction polynomials at arbitrary rank

Write N = m+7. Multiplying column k by N^k/m! leaves a polynomial of
degree at most seven in m. The same nonnegative polynomial in the
radial variable, with the dilation 7/N, excludes a positive moment fit
at every N ≥ 7. For the two-reading test a second polynomial has
positive coefficients after shifting the origin to N = 26.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.DropletProbe

def rising (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => rising x k * (x+k+1)

theorem factorial_split (m j : ℕ) :
    ((m+j).factorial:ℝ) = m.factorial*rising m j := by
  induction j with
  | zero => simp [rising]
  | succ j ih =>
    rw [show m+(j+1) = m+j+1 by omega,Nat.factorial_succ,rising]
    push_cast
    rw [ih]
    ring

def poly (x : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1),
    (-1:ℝ)^j * rising x (7-k+j) * (x+7)^(k-j) / j.factorial

theorem polynomial (m k : ℕ) (hk : k ≤ 7) :
    (m+7:ℝ)^k * column (m+7) k = m.factorial * poly m k := by
  rw [column,poly,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have h := Finset.mem_range.mp hj
  have hkj : j ≤ k := by omega
  rw [show m+7-k+j = m+(7-k+j) by omega,factorial_split]
  push_cast
  rw [show (m+7:ℝ)^k = (m+7:ℝ)^(k-j)*(m+7:ℝ)^j by
    rw [← pow_add,Nat.sub_add_cancel hkj]]
  field_simp

/- Negating the witness gives a polynomial with strictly positive
coefficients in N−7. -/
set_option maxHeartbeats 2400000 in
theorem cert_sign (x : ℝ) (hx : 0 ≤ x) :
    test (fun j => 7^j * poly x (7-j)) < 0 := by
  rw [← neg_pos]
  norm_num [test,poly,Finset.sum_range_succ,Nat.factorial,rising]
  ring_nf
  linarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5,
    pow_nonneg hx 6, pow_nonneg hx 7]

set_option maxHeartbeats 2400000 in
theorem pair_sign (x : ℝ) (hx : 0 ≤ x) :
    poly (x+19) 3 * poly (x+19) 6 < poly (x+19) 4 * poly (x+19) 5 := by
  rw [← sub_pos]
  norm_num [poly,Finset.sum_range_succ,Nat.factorial,rising]
  ring_nf
  linarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5,
    pow_nonneg hx 6, pow_nonneg hx 7, pow_nonneg hx 8, pow_nonneg hx 9,
    pow_nonneg hx 10, pow_nonneg hx 11, pow_nonneg hx 12, pow_nonneg hx 13,
    pow_nonneg hx 14]

theorem rank_test (m : ℕ) :
    test (fun j => (7/(m+7:ℝ))^j * column (m+7) (7-j)) < 0 := by
  let r := (m.factorial:ℝ)/(m+7:ℝ)^7
  have a (j : ℕ) (h : j ≤ 7) :
      (7/(m+7:ℝ))^j * column (m+7) (7-j) = r*(7^j*poly m (7-j)) := by
    unfold r
    rw [div_pow,show (m+7:ℝ)^7 = (m+7:ℝ)^j*(m+7:ℝ)^(7-j) by
      rw [← pow_add,Nat.add_sub_of_le h]]
    have k := polynomial m (7-j) (by omega)
    field_simp
    linear_combination k
  have e : test (fun j => (7/(m+7:ℝ))^j * column (m+7) (7-j)) =
      r*test (fun j => 7^j*poly m (7-j)) := by
    rw [← scale_test]
    simp only [test,a 0 (by decide),a 1 (by decide),a 2 (by decide),a 3 (by decide),
      a 4 (by decide),a 5 (by decide),a 7 (by decide)]
  rw [e]
  exact mul_neg_of_pos_of_neg (by unfold r; positivity) (cert_sign m (by positivity))

theorem pair_fails {N : ℕ} (hn : 26 ≤ N) : ¬fits N {(6,2),(5,2)} := by
  obtain ⟨m,rfl⟩ : ∃ m, N = m+7 := ⟨N-7,by omega⟩
  intro h
  have b := necessary h (by decide)
  rw [target,target,div_le_div_iff₀ (positive (by omega) (by decide))
    (positive (by omega) (by decide))] at b
  change column (m+7) 4 * column (m+7) 5 ≤ column (m+7) 3 * column (m+7) 6 at b
  have e (i j : ℕ) (hi : i ≤ 7) (hj : j ≤ 7) (s : i+j = 9) :
      (m+7:ℝ)^9 * (column (m+7) i * column (m+7) j) =
      (m.factorial:ℝ)^2 * (poly m i * poly m j) := by
    rw [← s,pow_add,sq]
    rw [show ∀ a b c d : ℝ, a*b*(c*d) = (a*c)*(b*d) by intros; ring,
      polynomial m i hi,polynomial m j hj]
    ring
  have k := mul_le_mul_of_nonneg_left b (show 0 ≤ (m+7:ℝ)^9 by positivity)
  rw [e 4 5 (by decide) (by decide) (by decide),e 3 6 (by decide) (by decide) (by decide),
    mul_le_mul_iff_right₀ (by positivity : 0 < (m.factorial:ℝ)^2)] at k
  have p := pair_sign ((m:ℝ)-19) (by
    have r : 19 ≤ m := by omega
    exact sub_nonneg.mpr (by exact_mod_cast r))
  rw [sub_add_cancel] at p
  exact p.not_ge k

end
end Theory.Droplet.MomentFit
end

/- math/DropletDichotomy.lean -/
section
/-!
# The complete rank classification for moment fits

The seven charges are kept fixed as N varies. This shifts every
moment exponent by N−7. The polynomial certificate remains valid
after multiplication by x^(N−7) and a positive change of scale.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open MeasureTheory UnsolvedTargets.DropletProbe

theorem Law.shifted {μ : Measure ℝ} (h : Law μ) (m : ℕ) {b : ℝ} (hb : 0 < b) :
    0 ≤ test (fun i => b^i * moment μ (m+i)) := by
  let f := fun (i : Fin 8) (x : ℝ) => (coeff i*b^i.val)*x^(m+i.val)
  have k : 0 ≤ ∫ x, ∑ i, f i x ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [h.support] with x hx
    have e : (∑ i, f i x) = x^m * test (fun j => (b*x)^j) := by
      rw [← expansion,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold f
      rw [mul_pow,pow_add]
      ring
    rw [e,sos]
    positivity
  rw [integral_finsetSum _ (fun i _ => (h.finite (m+i.val)).const_mul (coeff i*b^i.val))] at k
  rw [← expansion]
  simpa only [f,integral_const_mul,mul_assoc,moment] using k

theorem seven_legal {N : ℕ} (h : 7 ≤ N) : allowed N seven := by
  intro z hz
  obtain ⟨a,b,c,d⟩ := legal.1 z hz
  exact ⟨a,b,c.trans h,d⟩

theorem seven_fails {N : ℕ} (hn : 7 ≤ N) : ¬fits N seven := by
  obtain ⟨m,rfl⟩ : ∃ m, N = m+7 := ⟨N-7,by omega⟩
  rintro ⟨μ,g,hμ,h,hg,f⟩
  have a : Law μ := ⟨hμ,fun i => (h i).1,fun i => (h i).2⟩
  let w := fun j => column (m+7) (7-j)
  let r := fun j => moment μ (m+j) / w j
  have p (j : ℕ) (hj : j ≤ 7) (ne : j ≠ 6) : 0 < w j :=
    positive (by omega) (by omega)
  have eq (i q : ℕ) (hi : i+q ≤ 7) (hz : (7-i,q) ∈ seven) : g q*r (i+q) = r i := by
    have e := normalize (i := m+i) (q := q) a.pos (seven_legal hn) f (by omega)
      (by rwa [show m+7-(m+i) = 7-i by omega])
    rw [show m+7-(m+i) = 7-i by omega,show m+7-(m+i+q) = 7-(i+q) by omega,
      add_assoc m i q] at e
    exact e
  obtain ⟨b,hb,hb'⟩ := calibrate (hg 2) (hg 3) (r := r)
    (div_pos (a.pos _) (p 4 (by decide) (by decide)))
    (eq 0 2 (by decide) (by decide)) (eq 1 2 (by decide) (by decide))
    (eq 2 2 (by decide) (by decide)) (eq 3 2 (by decide) (by decide))
    (eq 5 2 (by decide) (by decide)) (eq 0 3 (by decide) (by decide))
    (eq 1 3 (by decide) (by decide))
  let c := 7/(m+7:ℝ)
  have e (i : ℕ) (hi : i ≤ 7) (ne : i ≠ 6) :
      (c*b)^i * moment μ (m+i) = r 0*(c^i*w i) := by
    have k := hb' i hi ne
    change b^i*(moment μ (m+i)/w i) = r 0 at k
    rw [← mul_div_assoc,div_eq_iff (p i hi ne).ne'] at k
    rw [mul_pow,mul_assoc,k]
    ring
  have z : test (fun i => (c*b)^i * moment μ (m+i)) =
      r 0 * test (fun i => c^i*w i) := by
    rw [← scale_test]
    simp only [test,e 0 (by decide) (by decide),e 1 (by decide) (by decide),
      e 2 (by decide) (by decide),e 3 (by decide) (by decide),e 4 (by decide) (by decide),
      e 5 (by decide) (by decide),e 7 (by decide) (by decide)]
  have t := a.shifted m (show 0 < c*b by unfold c; positivity)
  rw [z] at t
  have g0 : 0 < r 0 := div_pos (a.pos _) (p 0 (by decide) (by decide))
  exact (mul_neg_of_pos_of_neg g0 (rank_test m)).not_ge t

theorem complete {N : ℕ} (hn : 2 ≤ N) :
    ((∀ s, allowed N s → fits N s) ↔ N ≤ 6) ∧
    ((∀ s, allowed N s → s.card ≤ 2 → fits N s) ↔ N ≤ 25) := by
  constructor
  · refine ⟨fun h => ?_,fun b _ a => small hn b a⟩
    by_contra! n
    exact seven_fails n (h seven (seven_legal n))
  refine ⟨fun h => ?_,fun b _ a l => pairs hn a (by omega) l⟩
  by_contra! n
  apply pair_fails n
  apply h _ _ Finset.card_le_two
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl <;> dsimp <;> omega

end
end Theory.Droplet.MomentFit
end

/- math/DropletTolerance.lean -/
section
/-!
# Relative errors with an unknown gain for each order

The law must reproduce a two-sided relative interval for each
target. At zero tolerance this is the original moment problem.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe

/-- The first argument is the value predicted by a positive measure. -/
def within (δ x y : ℝ) : Prop := (1-δ)*y ≤ x ∧ x ≤ (1+δ)*y

def estimated (μ : Measure ℝ) (g : ℕ → ℝ) (N k q : ℕ) :=
  g q * (moment μ (N-k+q) / moment μ (N-k))

def compatible (N : ℕ) (s : Finset (ℕ × ℕ)) (δ : ℝ) :=
  ∃ (μ : Measure ℝ) (g : ℕ → ℝ), Law μ ∧ (∀ q, 0 < g q) ∧
    ∀ z ∈ s, within δ (estimated μ g N z.1 z.2) (target N z.1 z.2)

variable {δ ε x y a b : ℝ} {N : ℕ} {s : Finset (ℕ × ℕ)}

theorem within.mono (h : within δ x y) (p : 0 ≤ y) (e : δ ≤ ε) : within ε x y :=
  ⟨(mul_le_mul_of_nonneg_right (by linarith only [e] : 1-ε ≤ 1-δ) p).trans h.1,
   h.2.trans (mul_le_mul_of_nonneg_right (by linarith only [e] : 1+δ ≤ 1+ε) p)⟩

theorem within.scale (h : within δ x y) (p : 0 ≤ b) : within δ (b*x) (b*y) := by
  constructor <;> rw [mul_left_comm]
  · exact mul_le_mul_of_nonneg_left h.1 p
  exact mul_le_mul_of_nonneg_left h.2 p

theorem compatible.mono (h : compatible N s δ) (a : allowed N s) (e : δ ≤ ε) :
    compatible N s ε := by
  obtain ⟨μ,g,l,p,r⟩ := h
  refine ⟨μ,g,l,p,fun z hz => ?_⟩
  obtain ⟨u,v,w,k⟩ := a z hz
  exact (r z hz).mono (target_pos u v w k).le e

theorem compatible_zero : compatible N s 0 ↔ fits N s := by
  constructor
  · rintro ⟨μ,g,l,p,r⟩
    refine ⟨μ,g,l.support,fun i => ⟨l.finite i,l.pos i⟩,p,fun z h => ?_⟩
    have a := r z h
    simp only [within,sub_zero,one_mul,add_zero] at a
    exact le_antisymm a.2 a.1
  rintro ⟨μ,g,l,f,p,r⟩
  refine ⟨μ,g,⟨l,fun i => (f i).1,fun i => (f i).2⟩,p,fun z h => ?_⟩
  simp [within,estimated,target,r z h]

theorem within.normalize {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hy : 0 < y)
    (h : within δ (a * (x/u)) (y/v)) : within δ (a * (x/y)) (u/v) := by
  have p := h.scale (div_pos hu hy).le
  rwa [show u/y*(a*(x/u)) = a*(x/y) by field_simp,
    show u/y*(y/v) = u/v by field_simp] at p

end
end Theory.Droplet.MomentFit
end

/- math/DropletFourRatios.lean -/
section
/-!
# The four transition powers and their two gain-independent ratios

The gains may be chosen independently for the two different orders.
Only a comparison within a single order cancels a gain.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


def four : Finset (ℕ × ℕ) := {(6,2),(2,2),(6,3),(3,3)}

theorem four_legal {N : ℕ} (hn : 6 ≤ N) : allowed N four ∧ four.card = 4 := by
  refine ⟨?_,by decide⟩
  intro z h
  simp only [four,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> dsimp <;> omega

def feasibleRatios (x y : ℝ) : Prop := x * (4*x-3*y)^2 ≤ y^2

variable {μ : Measure ℝ} {g : ℕ → ℝ} {N : ℕ}

theorem Law.ratios (l : Law μ) (hg : ∀ i, 0 < g i) (hn : 6 ≤ N) :
    feasibleRatios (estimated μ g N 6 2 / estimated μ g N 2 2)
      (estimated μ g N 6 3 / estimated μ g N 3 3) := by
  let m := N-6
  have u (i) : 0 < moment μ (m+i) := l.pos _
  have v := l.cubic_square m 1
  dsimp only [one_mul] at v
  let a := moment μ m
  let b := moment μ (m+2)
  let c := moment μ (m+3)
  let d := moment μ (m+4)
  let e := moment μ (m+6)
  have ha : 0 < a := l.pos _
  have he : 0 < e := l.pos _
  have hx : estimated μ g N 6 2 / estimated μ g N 2 2 = b*d/(a*e) := by
    unfold estimated
    rw [show N-2 = m+4 by omega,show m+4+2 = m+6 by omega]
    change g 2 * (b/a) / (g 2 * (e/d)) = _
    have := hg 2
    have hd : 0 < d := u _
    field_simp
  have hy : estimated μ g N 6 3 / estimated μ g N 3 3 = c^2/(a*e) := by
    unfold estimated
    rw [show N-3 = m+3 by omega,show m+3+3 = m+6 by omega]
    change g 3 * (c/a) / (g 3 * (e/c)) = _
    have := hg 3
    have hc : 0 < c := u _
    field_simp
  rw [hx,hy,feasibleRatios]
  change b*d * (4*(b*d)-3*c^2)^2 ≤ (c^2)^2*(a*e) at v
  field_simp
  linarith only [v]

def outer (N : ℕ) := (column N 4 * column N 2)/(column N 6 * column N 0)

def innerRatio (N : ℕ) := column N 3 ^ 2/(column N 6 * column N 0)

theorem outer_eq (hn : 6 ≤ N) : target N 6 2 / target N 2 2 = outer N := by
  have h := positive hn (by decide)
  have a := positive (N:=N) (k:=2) (by omega) (by decide)
  have b := positive (N:=N) (k:=0) (by omega) (by decide)
  change column N 4 / column N 6 / (column N 0 / column N 2) = _
  unfold outer
  field_simp

theorem inner_eq (hn : 6 ≤ N) : target N 6 3 / target N 3 3 = innerRatio N := by
  have h := positive hn (by decide)
  have a := positive (N:=N) (k:=3) (by omega) (by decide)
  have b := positive (N:=N) (k:=0) (by omega) (by decide)
  change column N 3 / column N 6 / (column N 0 / column N 3) = _
  unfold innerRatio
  field_simp

theorem outer_pos (hn : 6 ≤ N) : 0 < outer N := by
  rw [← outer_eq hn]
  exact div_pos (target_pos (by decide) (by decide) hn (by decide))
    (target_pos (by decide) (by decide) (by omega) (by decide))

theorem inner_pos (hn : 6 ≤ N) : 0 < innerRatio N := by
  rw [← inner_eq hn]
  exact div_pos (target_pos (by decide) (by decide) hn (by decide))
    (target_pos (by decide) (by decide) (by omega) (by decide))

end
end Theory.Droplet.MomentFit
end

/- math/DropletFourBounds.lean -/
section
/-!
# A test that allows a specified relative error on every power

The same data constrain two independent ratios. Use the worst
possible distortion in opposite directions for the two ratios.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


variable {δ s x y a b c d : ℝ} {N : ℕ}

theorem ratio_lower (p : 0 < a) (_q : 0 < b) (t : 0 < d)
    (_h : 0 ≤ δ) (k : δ < 1) (u : within δ c a) (v : within δ d b) :
    (1-δ)/(1+δ) * (a/b) ≤ c/d := by
  rw [div_mul_div_comm]
  exact div_le_div₀ ((mul_pos (sub_pos.mpr k) p).le.trans u.1) u.1 t v.2

theorem ratio_upper (p : 0 < a) (q : 0 < b) (h : 0 ≤ δ) (k : δ < 1)
    (u : within δ c a) (v : within δ d b) :
    c/d ≤ (a/b) / ((1-δ)/(1+δ)) := by
  rw [show (a/b) / ((1-δ)/(1+δ)) = (1+δ)*a/((1-δ)*b) by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring]
  exact div_le_div₀ (by positivity) u.2 (mul_pos (sub_pos.mpr k) q) v.1

theorem infeasible (p : 0 < a) (q : 0 < y) (u : a ≤ x) (v : y ≤ b)
    (t : 0 < 4*a-3*b) (k : b^2 < a*(4*a-3*b)^2) : ¬feasibleRatios x y := by
  apply not_le.mpr
  apply lt_of_le_of_lt (pow_le_pow_left₀ q.le v 2)
  apply k.trans_le
  exact mul_le_mul u (pow_le_pow_left₀ t.le (by linarith only [u,v]) _)
    (sq_nonneg _) (p.le.trans u)

theorem fails_at (hn : 6 ≤ N) (h : 0 ≤ δ) (k : δ < 1)
    (z : s = (1-δ)/(1+δ)) (t : 0 < 4*s^2*outer N-3*innerRatio N)
    (r : innerRatio N ^ 2 < s*outer N*(4*s^2*outer N-3*innerRatio N)^2) :
    ¬compatible N four δ := by
  rintro ⟨μ,g,l,w,e⟩
  have ps : 0 < s := z.symm ▸ div_pos (sub_pos.mpr k) (by positivity)
  have pe (i j) : 0 < estimated μ g N i j := mul_pos (w _) (div_pos (l.pos _) (l.pos _))
  have t62 : 0 < target N 6 2 := target_pos (by decide) (by decide) hn (by decide)
  have t63 : 0 < target N 6 3 := target_pos (by decide) (by decide) hn (by decide)
  have t22 : 0 < target N 2 2 := target_pos (by decide) (by decide) (by omega) (by decide)
  have t33 : 0 < target N 3 3 := target_pos (by decide) (by decide) (by omega) (by decide)
  have u := ratio_lower t62 t22 (pe 2 2) h k (e (6,2) (by decide)) (e (2,2) (by decide))
  have v := ratio_upper t63 t33 h k (e (6,3) (by decide)) (e (3,3) (by decide))
  rw [outer_eq hn,← z] at u
  rw [inner_eq hn,← z] at v
  apply infeasible (mul_pos ps (outer_pos hn)) (div_pos (pe _ _) (pe _ _)) u v _ _ (l.ratios w hn)
  · field_simp
    linarith only [t]
  field_simp
  linarith only [r]

end
end Theory.Droplet.MomentFit
end

/- math/DropletFourRanks.lean -/
section
/-!
# Uniform bounds for the gain-independent ratios from rank eight

At rank seven the two ratios reduce to rationals. In all subsequent
ranks the change of variable N = x + 8 gives strict sign certificates.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


theorem first_ratios : outer 7 = 202/3217 ∧ innerRatio 7 = 576/16085 := by
  norm_num [outer,innerRatio,column,Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 3200000 in
theorem outer_polynomial (x : ℝ) (p : 0 ≤ x) :
    poly (x+1) 6 * poly (x+1) 0 < 11*(poly (x+1) 4 * poly (x+1) 2) := by
  rw [← sub_pos]
  norm_num [poly,Finset.sum_range_succ,Nat.factorial,rising]
  ring_nf
  linarith [pow_nonneg p 2, pow_nonneg p 3, pow_nonneg p 4, pow_nonneg p 5, pow_nonneg p 6, pow_nonneg p 7, pow_nonneg p 8, pow_nonneg p 9, pow_nonneg p 10, pow_nonneg p 11, pow_nonneg p 12, pow_nonneg p 13, pow_nonneg p 14]

set_option maxHeartbeats 3200000 in
theorem inner_polynomial (x : ℝ) (p : 0 ≤ x) :
    8*(poly (x+1) 3)^2 < 5*(poly (x+1) 4 * poly (x+1) 2) := by
  rw [← sub_pos]
  norm_num [poly,Finset.sum_range_succ,Nat.factorial,rising]
  ring_nf
  linarith [pow_nonneg p 2, pow_nonneg p 3, pow_nonneg p 4, pow_nonneg p 5, pow_nonneg p 6, pow_nonneg p 7, pow_nonneg p 8, pow_nonneg p 9, pow_nonneg p 10, pow_nonneg p 11, pow_nonneg p 12, pow_nonneg p 13, pow_nonneg p 14]

theorem rank_ratio_bounds {N : ℕ} (hn : 8 ≤ N) :
    1/11 < outer N ∧ 8*innerRatio N < 5*outer N := by
  obtain ⟨m,rfl⟩ : ∃ m, N = m+7 := ⟨N-7,by omega⟩
  have e (i j : ℕ) (s : i+j = 6) :
      (m+7:ℝ)^6 * (column (m+7) i * column (m+7) j) =
      (m.factorial:ℝ)^2 * (poly m i * poly m j) := by
    rw [show (m+7:ℝ)^6 = (m+7:ℝ)^i*(m+7:ℝ)^j by rw [← pow_add,s],sq]
    rw [show ∀ a b c d : ℝ, a*b*(c*d) = (a*c)*(b*d) by intros; ring,
      polynomial m i (by omega),polynomial m j (by omega)]
    ring
  have q : 0 ≤ (m:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ m by omega))
  have a := outer_polynomial _ q
  have b := inner_polynomial _ q
  rw [sub_add_cancel] at a b
  have z : 0 < column (m+7) 6 * column (m+7) 0 :=
    mul_pos (positive (by omega) (by decide)) (positive (by omega) (by decide))
  have u := mul_lt_mul_of_pos_left a (by positivity : 0 < (m.factorial:ℝ)^2)
  have v := mul_lt_mul_of_pos_left b (by positivity : 0 < (m.factorial:ℝ)^2)
  have h : 0 < (m+7:ℝ)^6 := by positivity
  unfold outer innerRatio
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) z,one_mul,mul_comm _ 11,
      ← mul_lt_mul_iff_right₀ h,mul_left_comm _ 11,e 6 0 rfl,e 4 2 rfl]
    linarith only [u]
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_div_iff_of_pos_right z,
    ← mul_lt_mul_iff_right₀ h,mul_left_comm _ 8,mul_left_comm _ 5,sq (column _ _),
    e 3 3 rfl,e 4 2 rfl]
  linarith only [v]

end
end Theory.Droplet.MomentFit
end

/- math/DropletFourNoise.lean -/
section
/-!
# A uniform four-reading obstruction at relative error seven in ten thousand

From rank eight the same four transitions allow a larger error.
All statements allow both gains to be chosen freely.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


theorem four_first : ¬compatible 7 four (7/10000) := by
  refine fails_at (by decide) (by norm_num) (by norm_num) rfl ?_ ?_
  all_goals norm_num [first_ratios.1,first_ratios.2]

theorem four_later {N : ℕ} (hn : 8 ≤ N) : ¬compatible N four (1/1000) := by
  let s : ℝ := 999/1001
  obtain ⟨u,v⟩ := rank_ratio_bounds hn
  have h := inner_pos (show 6 ≤ N by omega)
  have a : 10/3*innerRatio N < 4*s^2*outer N-3*innerRatio N := by
    unfold s
    linarith only [v,h]
  have b : 9/100 < s*outer N := by
    unfold s
    linarith only [u]
  refine fails_at (by omega) (by norm_num) (by norm_num) (s:=s) (by unfold s; norm_num)
    (lt_trans (by positivity) a) ?_
  calc
    _ = 9/100 * (10/3 * innerRatio N)^2 := by ring
    _ < _ := lt_of_lt_of_le (mul_lt_mul_of_pos_right b (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a.le 2)
        ((show (0:ℝ) ≤ 9/100 by norm_num).trans b.le))

theorem four_fails {N : ℕ} (hn : 7 ≤ N) {δ : ℝ} (e : δ ≤ 7/10000) :
    ¬compatible N four δ := by
  intro h
  have a := (four_legal (show 6 ≤ N by omega)).1
  rcases hn.eq_or_lt with rfl|u
  · exact four_first (h.mono a e)
  exact four_later u (h.mono a (e.trans (by norm_num)))

theorem four_exact {N : ℕ} (hn : 7 ≤ N) : ¬fits N four :=
  fun h => four_fails hn (by norm_num : (0:ℝ) ≤ 7/10000) (compatible_zero.mpr h)

end
end Theory.Droplet.MomentFit
end

/- math/DropletMinimal.lean -/
section
/-!
# The fewest observations that can disprove a common positive law

There is no obstruction for ranks two through six. Four readings
are necessary and sufficient at ranks seven through twenty-five.
From rank twenty-six onward a pair is necessary and sufficient.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


variable {N k i j q r p : ℕ} {s : Finset (ℕ × ℕ)}

theorem one_order (hn : 2 ≤ N) (hi : N < 26)
    (a : allowed N {(k,q),(i,r),(j,p)}) (h : q ≠ r) (e : q ≠ p) :
    fits N {(k,q),(i,r),(j,p)} := by
  refine add_single (pairs hn (s:={(i,r),(j,p)}) ?_ hi Finset.card_le_two) ?_ a
  · exact fun z hz => a z (Finset.mem_insert_of_mem hz)
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact Ne.symm h
  rw [Finset.mem_singleton.mp hz]
  exact Ne.symm e

theorem triples (hn : 2 ≤ N) (a : allowed N s) (hi : N < 26)
    (c : s.card ≤ 3) : fits N s := by
  rcases c.eq_or_lt with e|e
  · obtain ⟨⟨k,q⟩,⟨i,r⟩,⟨j,p⟩,x,y,z,rfl⟩ := Finset.card_eq_three.mp e
    by_cases w : q = r
    · subst r
      by_cases f : q = p
      · subst p
        simp only [ne_eq,Prod.mk.injEq,and_true] at x y z
        exact common_three hi a x y z
      rw [show ({(k,q),(i,q),(j,p)} : Finset _) = {(j,p),(k,q),(i,q)} by ext; simp; tauto] at a ⊢
      exact one_order hn hi a (Ne.symm f) (Ne.symm f)
    by_cases f : q = p
    · subst p
      rw [Finset.insert_comm] at a ⊢
      exact one_order hn hi a (Ne.symm w) (Ne.symm w)
    exact one_order hn hi a w f
  exact pairs hn a hi (by omega)

def rulesOut (N n : ℕ) := ∃ s, allowed N s ∧ s.card ≤ n ∧ ¬fits N s

theorem minimum (hn : 2 ≤ N) (n : ℕ) :
    rulesOut N n ↔ (7 ≤ N ∧ 4 ≤ n) ∨ (26 ≤ N ∧ 2 ≤ n) := by
  constructor
  · rintro ⟨s,a,b,h⟩
    have p : 7 ≤ N := by by_contra! f; exact h (small hn (by omega) a)
    by_cases k : N < 26
    · exact Or.inl ⟨p,by by_contra! l; exact h (triples hn a k (by omega))⟩
    exact Or.inr ⟨by omega,by by_contra! l; exact h (singleton a (by omega))⟩
  rintro (⟨a,b⟩|⟨a,b⟩)
  · have h := four_legal (N:=N) (by omega)
    exact ⟨four,h.1,h.2.le.trans b,four_exact a⟩
  refine ⟨{(6,2),(5,2)},?_,Finset.card_le_two.trans b,pair_fails a⟩
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl <;> dsimp <;> omega

end
end Theory.Droplet.MomentFit
end

/- math/DropletPairNoise.lean -/
section
/-!
# The exact uniform relative error margin of the two-reading rank test
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe

def pairMargin : ℝ := 10306/13758533

set_option maxHeartbeats 4200000 in
theorem margin_sign (x : ℝ) (hx : 0 ≤ x) :
    (1+pairMargin)*(poly (x+19) 3 * poly (x+19) 6) ≤
    (1-pairMargin)*(poly (x+19) 4 * poly (x+19) 5) := by
  rw [← sub_nonneg]
  norm_num [poly,Finset.sum_range_succ,Nat.factorial,rising,pairMargin]
  ring_nf
  linarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5,
    pow_nonneg hx 6, pow_nonneg hx 7, pow_nonneg hx 8, pow_nonneg hx 9,
    pow_nonneg hx 10, pow_nonneg hx 11, pow_nonneg hx 12, pow_nonneg hx 13,
    pow_nonneg hx 14]

theorem comparison {N : ℕ} (hn : 26 ≤ N) :
    (1+pairMargin)*target N 5 2 ≤ (1-pairMargin)*target N 6 2 := by
  obtain ⟨m,rfl⟩ : ∃ m, N = m+7 := ⟨N-7,by omega⟩
  have e (i j : ℕ) (hi : i ≤ 7) (hj : j ≤ 7) (s : i+j = 9) :
      (m+7:ℝ)^9 * (column (m+7) i * column (m+7) j) =
      (m.factorial:ℝ)^2 * (poly m i * poly m j) := by
    rw [← s,pow_add,sq]
    rw [show ∀ a b c d : ℝ, a*b*(c*d) = (a*c)*(b*d) by intros; ring,
      polynomial m i hi,polynomial m j hj]
    ring
  have p := margin_sign ((m:ℝ)-19) (by
    have r : 19 ≤ m := by omega
    exact sub_nonneg.mpr (by exact_mod_cast r))
  rw [sub_add_cancel] at p
  rw [target,target,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (positive (by omega) (by decide)) (positive (by omega) (by decide)),
    mul_assoc,mul_assoc (1-pairMargin),← mul_le_mul_iff_right₀ (by positivity : 0 < (m+7:ℝ)^9),
    mul_left_comm _ (1+pairMargin),mul_left_comm _ (1-pairMargin),
    e 3 6 (by decide) (by decide) (by decide),e 4 5 (by decide) (by decide) (by decide)]
  linarith only [mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ (m.factorial:ℝ)^2)]

theorem pair_noise {N : ℕ} (hn : 26 ≤ N) {δ : ℝ} (d : δ < pairMargin) :
    ¬compatible N {(6,2),(5,2)} δ := by
  rintro ⟨μ,g,l,w,e⟩
  have a := (e (6,2) (by simp)).1
  have b := (e (5,2) (by simp)).2
  have r : estimated μ g N 6 2 ≤ estimated μ g N 5 2 :=
    mul_le_mul_of_nonneg_left (l.ordered 2 (show N-6 ≤ N-5 by omega)) (w _).le
  have j : 0 < target N 5 2 := target_pos (by decide) (by decide) (by omega) (by decide)
  have k : 0 < target N 6 2 := target_pos (by decide) (by decide) (by omega) (by decide)
  have z : (1-δ)*target N 6 2 ≤ (1+δ)*target N 5 2 := a.trans (r.trans b)
  linarith only [comparison hn,z,mul_pos (sub_pos.mpr d) (add_pos j k)]

end
end Theory.Droplet.MomentFit
end

/- math/DropletRobustMinimum.lean -/
section
/-!
# The minimal number of readings is unchanged by seven in ten thousand error
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe

variable {N n : ℕ} {δ : ℝ} {s : Finset (ℕ × ℕ)}

def excludes (N n : ℕ) (δ : ℝ) :=
  ∃ s, allowed N s ∧ s.card ≤ n ∧ ¬compatible N s δ

theorem rank26 : target 26 6 2 = 259531272/597749 ∧ target 26 5 2 = 342056/789 := by
  norm_num [target,column,Finset.sum_range_succ,Nat.factorial]

theorem pair_edge : compatible 26 {(6,2),(5,2)} pairMargin := by
  obtain ⟨μ,l,h⟩ := unit
  let g := (1+pairMargin)*(342056/789)
  have u : 0 < g := by norm_num [g,pairMargin]
  refine ⟨μ,fun _ => g,l,fun _ => u,?_⟩
  rintro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl <;>
    norm_num [within,estimated,h,g,rank26.1,rank26.2,pairMargin]

theorem pair_uniform :
    (∀ N, 26 ≤ N → ¬compatible N {(6,2),(5,2)} δ) ↔ δ < pairMargin := by
  constructor
  · intro h
    by_contra! no
    refine h 26 le_rfl (pair_edge.mono ?_ no)
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> dsimp <;> omega
  exact fun k _ e => pair_noise e k

theorem robust_minimum (hn : 2 ≤ N) (p : 0 ≤ δ) (e : δ ≤ 7/10000) :
    excludes N n δ ↔ (7 ≤ N ∧ 4 ≤ n) ∨ (26 ≤ N ∧ 2 ≤ n) := by
  constructor
  · rintro ⟨s,a,b,h⟩
    exact (minimum hn n).mp
      ⟨s,a,b,fun f => h ((compatible_zero.mpr f).mono a p)⟩
  rintro (⟨a,b⟩|⟨a,b⟩)
  · have w := four_legal (N:=N) (by omega)
    exact ⟨four,w.1,w.2.le.trans b,four_fails a e⟩
  refine ⟨{(6,2),(5,2)},?_,Finset.card_le_two.trans b,
    pair_noise a (e.trans_lt (by norm_num [pairMargin]))⟩
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl <;> dsimp <;> omega

end
end Theory.Droplet.MomentFit
end

/- Result checks -/
example : UnsolvedTargets.dropletMomentThreshold := Theory.Droplet.MomentFit.solution

#print axioms Theory.Droplet.MomentFit.robust_minimum
#print axioms Theory.Droplet.MomentFit.interpolate
#print axioms Theory.Droplet.MomentFit.four_fails
#print axioms Theory.Droplet.MomentFit.pair_uniform
#print axioms Theory.Droplet.MomentFit.solution
