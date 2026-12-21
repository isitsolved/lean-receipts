import Mathlib

/-!
# ExpandingClocks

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

/- math/ExpandingHistory.lean -/
section
/-!
# Existence throughout the parameter box

Use the time of flight as a coordinate. Continuing the positive speed
by holding it fixed outside [1,2] gives a strictly increasing coordinate
on the whole line. Its inverse stays in [1,2] on the observation interval.
This construction also supplies derivatives at the endpoints.
-/
namespace Theory.ExpandingHistory
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ExpandingProbe Set Filter Real

def clip (a b t : ℝ) := max a (min t b)

theorem clip_mem {a b : ℝ} (h : a ≤ b) (t : ℝ) : clip a b t ∈ Icc a b :=
  ⟨le_max_left _ _,max_le h (min_le_right _ _)⟩

theorem clip_eq {a b t : ℝ} (h : t ∈ Icc a b) : clip a b t = t := by
  rw [clip,min_eq_left h.2,max_eq_right h.1]

theorem clip_cont (a b : ℝ) : Continuous (clip a b) := by unfold clip; fun_prop

theorem fundamental {f : ℝ → ℝ} (hf : Continuous f) (x y : ℝ) :
    HasDerivAt (fun t => ∫ s in x..t, f s) (f y) y :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem difference {f g : ℝ → ℝ} {x y : ℝ} (h : x ≤ y)
    (r : ∀ t ∈ Icc x y, HasDerivAt f (g t) t) :
    ∃ t ∈ Icc x y, f y-f x = g t*(y-x) := by
  rcases h.eq_or_lt with e|e
  · subst y
    exact ⟨x,⟨le_rfl,le_rfl⟩,by ring⟩
  obtain ⟨t,ht,w⟩ := exists_hasDerivAt_eq_slope f g e
    (fun s hs => (r s hs).continuousAt.continuousWithinAt)
    (fun s hs => r s (Ioo_subset_Icc_self hs))
  exact ⟨t,Ioo_subset_Icc_self ht,((eq_div_iff (sub_pos.mpr e).ne').mp w).symm⟩

theorem same {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (z : f 0 = g 0)
    (h : ∀ s ∈ Icc 0 t, ∃ r, HasDerivAt f r s ∧ HasDerivAt g r s) : f t = g t := by
  have v (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt (fun x => f x-g x) 0 s := by
    obtain ⟨r,a,b⟩ := h s hs
    simpa only [sub_self] using a.fun_sub b
  obtain ⟨_,_,e⟩ := difference ht v
  linarith

variable (p : Parameters)

theorem square_bounds {x : ℝ} (u : x ∈ Icc (1:ℝ) 2) : p.speedSq x ∈ Icc (1/4:ℝ) 4 := by
  have a := p.matter
  have b := abs_le.mp p.vacuum
  have c := abs_le.mp p.curvature
  have x₀ : 0 ≤ x := zero_le_one.trans u.1
  have x₂ : x^2 ≤ 4 := by nlinarith [u.2]
  have x₄ : x^4 ≤ 16 := by nlinarith [sq_nonneg x]
  have l := mul_le_mul_of_nonneg_right b.1 (pow_nonneg x₀ 4)
  have r := mul_le_mul_of_nonneg_right b.2 (pow_nonneg x₀ 4)
  have j := mul_le_mul_of_nonneg_right c.1 (sq_nonneg x)
  have k := mul_le_mul_of_nonneg_right c.2 (sq_nonneg x)
  unfold Parameters.speedSq
  constructor <;> nlinarith [a.1,a.2,u.1,u.2]

def speed (x : ℝ) := √(p.speedSq (clip 1 2 x))

theorem speed_range (x : ℝ) : speed p x ∈ Icc (1/2:ℝ) 2 := by
  have h := square_bounds p (clip_mem (by norm_num : (1:ℝ) ≤ 2) x)
  have k := sq_sqrt (by linarith [h.1] : 0 ≤ p.speedSq (clip 1 2 x))
  unfold speed
  constructor <;> nlinarith [sqrt_nonneg (p.speedSq (clip 1 2 x)),h.1,h.2]

theorem speed_pos (x : ℝ) : 0 < speed p x := by linarith [(speed_range p x).1]

theorem speed_cont : Continuous (speed p) := by unfold speed Parameters.speedSq clip; fun_prop

theorem speed_eq {x : ℝ} (hx : x ∈ Icc (1:ℝ) 2) : speed p x = √(p.speedSq x) := by
  rw [speed,clip_eq hx]

theorem speed_sq {x : ℝ} (hx : x ∈ Icc (1:ℝ) 2) : speed p x ^ 2 = p.speedSq x := by
  rw [speed_eq p hx,sq_sqrt (by linarith [(square_bounds p hx).1])]

def flight (x : ℝ) := ∫ s in (1:ℝ)..x, (speed p s)⁻¹

theorem dflight (x : ℝ) : HasDerivAt (flight p) (speed p x)⁻¹ x :=
  fundamental ((speed_cont p).inv₀ (fun t => (speed_pos p t).ne')) 1 x

theorem start : flight p 1 = 0 := by simp [flight]

theorem growth {x y : ℝ} (h : x ≤ y) : (y-x)/2 ≤ flight p y - flight p x := by
  obtain ⟨s,_,q⟩ := difference h (fun t _ => dflight p t)
  have u : (1:ℝ)/2 ≤ (speed p s)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by norm_num) (speed_pos p s)]
    linarith [(speed_range p s).2]
  rw [q]
  linarith [mul_le_mul_of_nonneg_right u (sub_nonneg.mpr h)]

theorem increasing : StrictMono (flight p) := by
  intro a b h
  linarith [growth p h.le]

theorem onto : Function.Surjective (flight p) := by
  intro y
  have h : 1-2*|y| ≤ (1:ℝ) := by linarith [abs_nonneg y]
  have k : 1 ≤ 1+2*|y| := by linarith [abs_nonneg y]
  have c : Continuous (flight p) := continuous_iff_continuousAt.mpr
    (fun x => (dflight p x).continuousAt)
  have u : y ∈ Icc (flight p (1-2*|y|)) (flight p (1+2*|y|)) :=
    ⟨by linarith [growth p h,start p,neg_abs_le y],by linarith [growth p k,start p,le_abs_self y]⟩
  obtain ⟨x,_,a⟩ := intermediate_value_Icc (h.trans k) c.continuousOn u
  exact ⟨x,a⟩

def origin : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (flight p) (increasing p) (onto p)

def scale (t : ℝ) := (origin p).symm t

theorem scale_cont : Continuous (scale p) := (origin p).symm.toHomeomorph.continuous

theorem at_scale (t : ℝ) : flight p (scale p t) = t := (origin p).apply_symm_apply _

theorem scale_start : scale p 0 = 1 := (increasing p).injective ((at_scale p 0).trans (start p).symm)

theorem dscale (t : ℝ) : HasDerivAt (scale p) (speed p (scale p t)) t := by
  have k := HasDerivAt.of_local_left_inverse ((scale_cont p).continuousAt (x := t))
    (dflight p (scale p t)) (inv_ne_zero (speed_pos p _).ne') (Eventually.of_forall (at_scale p))
  rwa [inv_inv] at k

theorem scale_range {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/4)) : scale p t ∈ Icc 1 2 := by
  have z : 1 ≤ scale p t := (increasing p).le_iff_le.mp (by rw [start,at_scale]; exact ht.1)
  exact ⟨z,by linarith [growth p z,at_scale p t,start p,ht.2]⟩

def model : History p where
  a := scale p
  τ t := ∫ x in (0:ℝ)..t, scale p x
  start := ⟨scale_start p,by simp⟩
  evolves t ht := ⟨scale_range p ht, by rw [← speed_eq p (scale_range p ht)]; exact dscale p t,
    fundamental (scale_cont p) 0 t⟩

end
end Theory.ExpandingHistory
end

/- math/OrderedVolume.lean -/
section
/-!
# Ordered volumes and recovery from three linear observations

A lower bound on the determinant of three rows, together with an
entrywise upper bound, yields an explicit stability constant by Cramer's
rule. For the functions A x + B, x² and x⁴ the determinant has a
factorization with a positive Vandermonde factor on increasing samples.
-/
namespace Theory.OrderedVolume
noncomputable section
set_option autoImplicit false
open Set

abbrev Row := Fin 3 → ℝ

def dot (u v : Row) : ℝ := u 0*v 0 + u 1*v 1 + u 2*v 2
def cross (u v : Row) : Row :=
  ![u 1*v 2-u 2*v 1, u 2*v 0-u 0*v 2, u 0*v 1-u 1*v 0]
def det (u v w : Row) := dot u (cross v w)

theorem cycle (u v w : Row) : det u v w = det v w u := by
  simp [det,dot,cross]
  ring

theorem differences (u v w : Row) : det u v w = det u (v-u) (w-v) := by
  simp [det,dot,cross]
  ring

theorem cramer (u v w z : Row) (i : Fin 3) :
    det u v w * z i = dot u z * cross v w i + dot v z * cross w u i + dot w z * cross u v i := by
  fin_cases i <;> simp [det,dot,cross] <;> ring

variable {B E L : ℝ} {u v w z : Row}

def Bounded (B : ℝ) (u : Row) := ∀ i, |u i| ≤ B

theorem cross_le (a : Bounded B u) (b : Bounded B v) (i : Fin 3) :
    |cross u v i| ≤ 2*B^2 := by
  have c := (abs_nonneg _).trans (a 0)
  have k (j l : Fin 3) : |u j*v l| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (a j) (b l) (abs_nonneg _) c
  have d (j l : Fin 3) : |u j*v l-u l*v j| ≤ 2*B^2 :=
    (abs_sub _ _).trans (by linarith [k j l,k l j])
  fin_cases i
  · exact d 1 2
  · exact d 2 0
  exact d 0 1

theorem recover (a : Bounded B u) (b : Bounded B v) (c : Bounded B w)
    (h : 0 < L) (d : L ≤ det u v w)
    (x : |dot u z| ≤ E) (y : |dot v z| ≤ E) (r : |dot w z| ≤ E) (i : Fin 3) :
    |z i| ≤ (6*B^2/L)*E := by
  have e := (abs_nonneg _).trans x
  have f (s t j : Row) (l : |dot s z| ≤ E) (m : Bounded B t) (n : Bounded B j) :
      |dot s z * cross t j i| ≤ E*(2*B^2) := by
    rw [abs_mul]
    exact mul_le_mul l (cross_le m n _) (abs_nonneg _) e
  have g : |det u v w * z i| ≤ 6*B^2*E := by
    rw [cramer]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (f _ _ _ x b c) (f _ _ _ y c a))) (f _ _ _ r a b)).trans_eq ?_)
    ring
  rw [abs_mul,abs_of_pos (h.trans_le d)] at g
  rw [div_mul_eq_mul_div,le_div_iff₀ h,mul_comm]
  exact (mul_le_mul_of_nonneg_right d (abs_nonneg _)).trans g

/-- A bound for every triple separated from zero and from one another by d. -/
def Lower (F : ℝ → Row) (T d m : ℝ) : Prop :=
  ∀ x y z : ℝ, d ≤ x → x+d ≤ y → y+d ≤ z → z ≤ T → m ≤ det (F x) (F y) (F z)

def basis (x : ℝ) : Row := ![18/25*x+7/25,x^2,x^4]

theorem vandermonde (x y z : ℝ) :
    det (basis x) (basis y) (basis z) =
    (y-x)*(z-x)*(z-y)*(18/25*x*y*z*(x+y+z) + 7/25*(x+y)*(x+z)*(y+z)) := by
  simp [basis,det,cross,dot]
  ring

theorem basis_lower {a : ℝ → ℝ} {T : ℝ} (start : ∀ t ∈ Icc 0 T, 1 ≤ a t)
    (growth : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → (t-s)/2 ≤ a t-a s)
    {d : ℝ} (hd : 0 ≤ d) :
    Lower (fun t => basis (a t)) T d (d^3/32) := by
  intro x y z hx hxy hyz hz
  have s : 0 ≤ x := hd.trans hx
  have p := start x ⟨s,by linarith⟩
  have q := start y ⟨by linarith,by linarith⟩
  have r := start z ⟨by linarith,hz⟩
  have l : d/2 ≤ a y-a x := by linarith [growth x y s (by linarith) (by linarith)]
  have m : d/2 ≤ a z-a y := by linarith [growth y z (by linarith) (by linarith) hz]
  have n : d/2 ≤ a z-a x := by linarith
  have X : 0 ≤ a x := by linarith
  have Y : 0 ≤ a y := by linarith
  have Z : 0 ≤ a z := by linarith
  have w : 1/4 ≤ 18/25*a x*a y*a z*(a x+a y+a z) + 7/25*(a x+a y)*(a x+a z)*(a y+a z) := by
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ 7/25*(1:ℝ)*1*1 := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  rw [vandermonde]
  have d₀ : 0 ≤ d/2 := by positivity
  have u₀ := d₀.trans l
  have v₀ := d₀.trans m
  have w₀ := d₀.trans n
  calc
    _ = d/2*(d/2)*(d/2)*(1/4) := by ring
    _ ≤ _ := by gcongr

end
end Theory.OrderedVolume
end

/- math/OrderedPrimitives.lean -/
section
/-!
# Positive integration preserves quantitative three-row separation

The determinant of three increments can be evaluated by three scalar
mean value theorems, one in each row. For increasing arguments all
other increments contribute nonnegatively. Keeping just the second
half of a length-d interval after each sample supplies a uniform
lower bound, with no regularity hypothesis on the weight beyond the
displayed derivative identities.
-/
namespace Theory.OrderedVolume
noncomputable section
set_option autoImplicit false
open Set

def inc (F : ℝ → Row) (a b : ℝ) := F b - F a

structure Primitive (F G : ℝ → Row) (p : ℝ → ℝ) : Prop where
  zero : G 0 = 0
  rate : ∀ t v, HasDerivAt (fun s => dot (G s) v) (p t*dot (F t) v) t

variable {F G : ℝ → Row} {p : ℝ → ℝ} {a b c d e f T r m l : ℝ}

theorem Primitive.scalar (h : Primitive F G p) (hab : a ≤ b) (v : Row) :
    ∃ x ∈ Icc a b, dot (inc G a b) v = p x*(b-a)*dot (F x) v := by
  rcases hab.eq_or_lt with e|e
  · subst b
    exact ⟨a,⟨le_rfl,le_rfl⟩,by simp [dot,inc]⟩
  obtain ⟨x,hx,q⟩ := exists_hasDerivAt_eq_slope (fun s => dot (G s) v)
    (fun s => p s*dot (F s) v) e (fun s _ => (h.rate s v).continuousAt.continuousWithinAt)
    (fun s _ => h.rate s v)
  rw [eq_div_iff (sub_pos.mpr e).ne'] at q
  refine ⟨x,Ioo_subset_Icc_self hx,?_⟩
  simp only [inc,dot,Pi.sub_apply] at q ⊢
  linear_combination -q

theorem Primitive.volume (h : Primitive F G p) (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc c d, ∃ z ∈ Icc e f,
      det (inc G a b) (inc G c d) (inc G e f) =
        p x*(b-a)*(p y*(d-c))*(p z*(f-e))*det (F x) (F y) (F z) := by
  obtain ⟨x,hx,q⟩ := h.scalar hab (cross (inc G c d) (inc G e f))
  obtain ⟨y,hy,s⟩ := h.scalar hcd (cross (inc G e f) (F x))
  obtain ⟨z,hz,t⟩ := h.scalar hef (cross (F x) (F y))
  change det _ _ _ = _ * det _ _ _ at q s t
  refine ⟨x,hx,y,hy,z,hz,?_⟩
  rw [q,cycle (F x),s,cycle (F y),t,cycle (F z)]
  ring

theorem Primitive.positive (h : Primitive F G p) (w : ∀ x ∈ Icc 0 T, 0 ≤ p x)
    (k : Lower F T 0 0) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hde : d ≤ e) (hef : e ≤ f) (hf : f ≤ T) :
    0 ≤ det (inc G a b) (inc G c d) (inc G e f) := by
  obtain ⟨x,⟨u,v⟩,y,⟨s,t⟩,z,⟨i,j⟩,q⟩ := h.volume hab hcd hef
  rw [q]
  have kx := w x ⟨by linarith,by linarith⟩
  have ky := w y ⟨by linarith,by linarith⟩
  have kz := w z ⟨by linarith,by linarith⟩
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg kx (sub_nonneg.mpr hab))
    (mul_nonneg ky (sub_nonneg.mpr hcd))) (mul_nonneg kz (sub_nonneg.mpr hef)))
    (k x y z (by linarith) (by linarith) (by linarith) (by linarith))

theorem trim {v w : Row} (lo : 0 ≤ det (inc G a c) v w) (hi : 0 ≤ det (inc G d b) v w) :
    det (inc G c d) v w ≤ det (inc G a b) v w := by
  simp only [inc,det,dot,Pi.sub_apply] at lo hi ⊢
  linarith

theorem trim₂ {u w : Row} (lo : 0 ≤ det u (inc G a c) w) (hi : 0 ≤ det u (inc G d b) w) :
    det u (inc G c d) w ≤ det u (inc G a b) w := by
  rw [cycle u] at lo hi
  rw [cycle u,cycle u]
  exact trim lo hi

theorem trim₃ {u v : Row} (lo : 0 ≤ det u v (inc G a c)) (hi : 0 ≤ det u v (inc G d b)) :
    det u v (inc G c d) ≤ det u v (inc G a b) := by
  rw [cycle u v] at lo hi
  rw [cycle u v,cycle u v]
  exact trim₂ lo hi

theorem Primitive.restrict (h : Primitive F G p) (w : ∀ x ∈ Icc 0 T, 0 ≤ p x)
    (k : Lower F T 0 0) (hr : 0 ≤ r) (ha : r ≤ a) (hb : a+r ≤ b)
    (hc : b+r ≤ c) (ht : c ≤ T) :
    det (inc G (r/2) r) (inc G (a+r/2) (a+r)) (inc G (b+r/2) (b+r)) ≤ det (G a) (G b) (G c) := by
  have e : det (G a) (G b) (G c) = det (inc G 0 a) (inc G a b) (inc G b c) := by
    rw [differences]
    simp only [inc,h.zero,sub_zero]
  rw [e]
  calc
    _ ≤ det (inc G 0 a) (inc G (a+r/2) (a+r)) (inc G (b+r/2) (b+r)) := by
      apply trim <;> apply h.positive w k <;> linarith
    _ ≤ det (inc G 0 a) (inc G a b) (inc G (b+r/2) (b+r)) := by
      apply trim₂ <;> apply h.positive w k <;> linarith
    _ ≤ _ := by
      apply trim₃ <;> apply h.positive w k <;> linarith

theorem Primitive.lift (h : Primitive F G p) (hl : 0 ≤ l) (w : ∀ x ∈ Icc 0 T, l ≤ p x)
    (k : Lower F T 0 0) (hr : 0 ≤ r) (hm : 0 ≤ m) (g : Lower F T (r/2) m) :
    Lower G T r ((l*(r/2))^3*m) := by
  intro a b c ha hb hc ht
  refine le_trans ?_ (h.restrict (fun x hx => hl.trans (w x hx)) k hr ha hb hc ht)
  obtain ⟨x,⟨u,v⟩,y,⟨s,t⟩,z,⟨i,j⟩,q⟩ := h.volume
    (show r/2 ≤ r by linarith) (show a+r/2 ≤ a+r by linarith) (show b+r/2 ≤ b+r by linarith)
  have kx := w x ⟨by linarith,by linarith⟩
  have ky := w y ⟨by linarith,by linarith⟩
  have kz := w z ⟨by linarith,by linarith⟩
  have bnd := g x y z u (by linarith) (by linarith) (by linarith)
  rw [q,show r-r/2 = r/2 by ring,show a+r-(a+r/2) = r/2 by ring,
    show b+r-(b+r/2) = r/2 by ring,pow_succ,sq]
  have ux := hl.trans kx
  have uy := hl.trans ky
  have uz := hl.trans kz
  gcongr

theorem Primitive.nonnegative (h : Primitive F G p) (w : ∀ x ∈ Icc 0 T, 0 ≤ p x)
    (k : Lower F T 0 0) : Lower G T 0 0 := by
  intro a b c ha hb hc ht
  simpa only [inc,h.zero,sub_zero,← differences] using
    h.positive w k (a := 0) le_rfl ha (c := a) le_rfl (d := b) (by linarith)
      (e := b) le_rfl (f := c) (by linarith) ht

end
end Theory.OrderedVolume
end

/- math/OrderedIntegral.lean -/
section
/-!
# Continuous positive weights

Construct the primitive coordinatewise and control it by a bound
on the entries of the input row. No estimates of derivatives of
the weights are needed.
-/
namespace Theory.OrderedVolume
noncomputable section
set_option autoImplicit false
open Set

def integrate (p : ℝ → ℝ) (F : ℝ → Row) (t : ℝ) : Row :=
  fun i => ∫ s in (0:ℝ)..t, p s * F s i

variable {p : ℝ → ℝ} {F : ℝ → Row} {t T B M : ℝ}

theorem integrate_zero (p : ℝ → ℝ) (F : ℝ → Row) : integrate p F 0 = 0 := by
  funext i
  simp [integrate]

theorem integrate_derivative (hp : Continuous p) (hf : Continuous F) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => integrate p F s i) (p t * F t i) t := by
  have c : Continuous (fun s => p s * F s i) :=
    hp.mul ((continuous_apply _).comp hf)
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem integrate_cont (hp : Continuous p) (hf : Continuous F) :
    Continuous (integrate p F) :=
  continuous_pi (fun i => continuous_iff_continuousAt.mpr fun t =>
    (integrate_derivative hp hf i t).continuousAt)

theorem integrate_primitive (hp : Continuous p) (hf : Continuous F) :
    Primitive F (integrate p F) p := by
  refine ⟨integrate_zero p F,?_⟩
  intro t v
  have k (i : Fin 3) := (integrate_derivative hp hf i t).mul_const (v i)
  apply (((k 0).fun_add (k 1)).fun_add (k 2)).congr_deriv
  unfold dot
  ring

theorem integrate_bound (hp : Continuous p) (hf : Continuous F)
    (p₀ : 0 ≤ M) (b₀ : 0 ≤ B) (m : ∀ t ∈ Icc 0 T, |p t| ≤ M)
    (b : ∀ t ∈ Icc 0 T, Bounded B (F t)) (h : t ∈ Icc 0 T) :
    Bounded (M*B*T) (integrate p F t) := by
  intro i
  rcases h.1.eq_or_lt with e|e
  · rw [← e,integrate_zero,Pi.zero_apply,abs_zero]
    exact mul_nonneg (mul_nonneg p₀ b₀) (h.1.trans h.2)
  obtain ⟨s,hs,v⟩ := exists_hasDerivAt_eq_slope (fun s => integrate p F s i)
    (fun s => p s*F s i) e
    (fun s _ => (integrate_derivative hp hf i s).continuousAt.continuousWithinAt)
    (fun s _ => integrate_derivative hp hf i s)
  rw [integrate_zero,Pi.zero_apply,sub_zero,sub_zero,eq_div_iff e.ne'] at v
  have a : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.le.trans h.2⟩
  rw [← v,abs_mul,abs_mul,abs_of_pos e]
  exact mul_le_mul (mul_le_mul (m s a) (b s a i) (abs_nonneg _) p₀)
    h.2 h.1 (mul_nonneg p₀ b₀)

end
end Theory.OrderedVolume
end

/- math/ExpandingComparison.lean -/
section
/-!
# Exact comparison of two expanding histories

Subtract the equations for the two scales and rationalize the square
roots. A positive integrating factor puts the result in the form of
two weighted primitives. The coefficients multiplying these primitives
are exactly the three parameter differences, even for widely separated
parameters. This is a finite difference identity.
-/
namespace Theory.ExpandingHistory
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ExpandingProbe Set Real OrderedVolume

abbrev spanTime := Icc (0:ℝ) (1/4)
variable {P Q : Parameters} (A : History P) (B : History Q)
  {s t : ℝ}

def extended (t : ℝ) := A.a (clip 0 (1/4) t)

theorem extended_cont : Continuous (extended A) :=
  (show ContinuousOn A.a spanTime from fun x hx =>
    (A.evolves x hx).2.1.continuousAt.continuousWithinAt).comp_continuous (clip_cont _ _)
      (clip_mem (by norm_num))

theorem extended_range (s : ℝ) : extended A s ∈ Icc (1:ℝ) 2 :=
  (A.evolves _ (clip_mem (by norm_num) s)).1

theorem extended_eq (h : t ∈ spanTime) : extended A t = A.a t := by rw [extended,clip_eq h]

def vel (t : ℝ) := speed P (extended A t)

theorem vel_cont : Continuous (vel A) := (speed_cont P).comp (extended_cont A)

theorem vel_range (s : ℝ) : vel A s ∈ Icc (1/2:ℝ) 2 := speed_range P _

theorem da (h : t ∈ spanTime) : HasDerivAt A.a (vel A t) t := by
  have e := A.evolves t h
  rw [vel,extended_eq A h,speed_eq P e.1]
  exact e.2.1

theorem scale_growth (s t : ℝ) (a : 0 ≤ s) (b : s ≤ t) (c : t ≤ 1/4) :
    (t-s)/2 ≤ extended A t-extended A s := by
  have z : Icc s t ⊆ spanTime := Icc_subset_Icc a c
  obtain ⟨r,_,e⟩ := difference b (fun x hx => da A (z hx))
  rw [extended_eq A (z (right_mem_Icc.mpr b)),extended_eq A (z (left_mem_Icc.mpr b)),e]
  linarith [mul_le_mul_of_nonneg_right (vel_range A r).1 (sub_nonneg.mpr b)]

def params (P Q : Parameters) : Row := ![P.κ-Q.κ, -3*(P.k-Q.k), P.Λ-Q.Λ]

def tests (t : ℝ) := basis (extended A t)

theorem tests_cont : Continuous (tests A) := by
  have u := extended_cont A
  apply continuous_pi
  intro i
  fin_cases i <;> simp [tests,basis] <;> fun_prop

theorem tests_bound (s : ℝ) : Bounded 16 (tests A s) := by
  obtain ⟨u,v⟩ := extended_range A s
  have x : 0 ≤ extended A s := by linarith
  have m : extended A s ^ 2 ≤ 4 := by nlinarith
  have n : extended A s ^ 4 ≤ 16 := by nlinarith [sq_nonneg (extended A s)]
  intro i
  rw [abs_le]
  fin_cases i <;> simp [tests,basis] <;> constructor <;> nlinarith [sq_nonneg (extended A s ^ 2)]

theorem tests_lower {d : ℝ} (hd : 0 ≤ d) : Lower (tests A) (1/4) d (d^3/32) :=
  basis_lower (fun t _ => (extended_range A t).1) (scale_growth A) hd

def factor (s : ℝ) := (3*(vel A s+vel B s))⁻¹

theorem denominator (s : ℝ) : 0 < 3*(vel A s+vel B s) := by
  linarith [(vel_range A s).1,(vel_range B s).1]

theorem factor_cont : Continuous (factor A B) :=
  (continuous_const.mul ((vel_cont A).add (vel_cont B))).inv₀
    (fun s => (denominator A B s).ne')

theorem factor_range (s : ℝ) : factor A B s ∈ Icc (1/12:ℝ) (1/3) := by
  obtain ⟨l,u⟩ := vel_range A s
  obtain ⟨m,v⟩ := vel_range B s
  rw [factor,← one_div]
  constructor <;> rw [div_le_div_iff₀] <;>
    first | exact denominator _ _ _ | norm_num <;> linarith

def divided (s : ℝ) :=
  Q.κ*(18/25) + Q.Λ*(extended A s+extended B s)*(extended A s^2+extended B s^2)
    - 3*Q.k*(extended A s+extended B s)

def drift (s : ℝ) := factor A B s * divided A B s

theorem drift_cont : Continuous (drift A B) := by
  have a := extended_cont A
  have b := extended_cont B
  have f := factor_cont A B
  unfold drift divided
  fun_prop

theorem divided_bound (s : ℝ) : |divided A B s| ≤ 6 := by
  obtain ⟨a,b⟩ := extended_range A s
  obtain ⟨c,d⟩ := extended_range B s
  obtain ⟨l,u⟩ := Q.matter
  have e : |extended A s+extended B s| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
  have f : |extended A s^2+extended B s^2| ≤ 8 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have j : |Q.κ| ≤ 4 := abs_le.mpr ⟨by linarith,u⟩
  rw [divided]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,abs_of_pos (show (0:ℝ) < 18/25 by norm_num),
    abs_of_pos (show (0:ℝ) < 3 by norm_num)]
  calc
    _ ≤ 4*(18/25:ℝ)+(1/100)*4*8+3*(1/100)*4 := by
      gcongr <;> first | exact Q.vacuum | exact Q.curvature
    _ ≤ 6 := by norm_num

theorem drift_bound (s : ℝ) : |drift A B s| ≤ 2 := by
  obtain ⟨l,u⟩ := factor_range A B s
  rw [drift,abs_mul,abs_of_pos (show 0 < factor A B s by linarith)]
  exact (mul_le_mul u (divided_bound A B s) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem split (s : ℝ) :
    vel A s-vel B s =
    drift A B s*(extended A s-extended B s) + factor A B s * dot (tests A s) (params P Q) := by
  have h := speed_sq P (extended_range A s)
  have k := speed_sq Q (extended_range B s)
  change vel A s ^ 2 = P.speedSq (extended A s) at h
  change vel B s ^ 2 = Q.speedSq (extended B s) at k
  have e : vel A s + vel B s ≠ 0 := by linarith [(denominator A B s)]
  simp [drift,factor,divided,tests,basis,params,dot]
  unfold Parameters.speedSq at h k
  field_simp
  linear_combination 75*h - 75*k

end
end Theory.ExpandingHistory
end

/- math/ExpandingRows.lean -/
section
/-!
# Two integrations for proper time differences

All coefficients are determined along the two compared histories.
Bounds hold on the whole time interval. Neither history has to be
close to the other for the identities or the constants to apply.
-/
namespace Theory.ExpandingHistory
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ExpandingProbe Set Real OrderedVolume

variable {P Q : Parameters} (A : History P) (B : History Q) {t : ℝ}

def exponent (t : ℝ) := ∫ s in (0:ℝ)..t, drift A B s
def weight (t : ℝ) := exp (exponent A B t)
def firstWeight (t : ℝ) := factor A B t / weight A B t

theorem dweight (t : ℝ) : HasDerivAt (weight A B) (weight A B t * drift A B t) t :=
  (fundamental (drift_cont A B) 0 t).exp

theorem weight_pos (s : ℝ) : 0 < weight A B s := exp_pos _

theorem weight_cont : Continuous (weight A B) :=
  continuous_iff_continuousAt.mpr fun t => (dweight A B t).continuousAt

theorem first_cont : Continuous (firstWeight A B) :=
  (factor_cont A B).div (weight_cont A B) (fun t => (weight_pos A B t).ne')

theorem exponent_bound (h : t ∈ spanTime) : |exponent A B t| ≤ 1/2 := by
  have e (s : ℝ) : HasDerivAt (exponent A B) (drift A B s) s :=
    fundamental (drift_cont A B) 0 s
  obtain ⟨s,_,k⟩ := difference h.1 (fun x _ => e x)
  have z : exponent A B 0 = 0 := by simp [exponent]
  rw [z,sub_zero,sub_zero] at k
  rw [k,abs_mul,abs_of_nonneg h.1]
  exact (mul_le_mul (drift_bound A B s) h.2 h.1 (by norm_num)).trans (by norm_num)

theorem weight_range (h : t ∈ spanTime) : weight A B t ∈ Icc (1/2:ℝ) 2 := by
  have j : exp (1/2) ≤ 2 := (exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans (by norm_num)
  have k := abs_le.mp (exponent_bound A B h)
  constructor
  · have r : exp (-(exponent A B t)) ≤ 2 := (exp_le_exp.mpr (by linarith)).trans j
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)] at r
    unfold weight
    linarith
  exact (exp_le_exp.mpr k.2).trans j

theorem first_range (h : t ∈ spanTime) : firstWeight A B t ∈ Icc (1/24:ℝ) 1 := by
  obtain ⟨x,y⟩ := factor_range A B t
  obtain ⟨u,v⟩ := weight_range A B h
  rw [firstWeight]
  exact ⟨(le_div_iff₀ (weight_pos A B t)).mpr (by linarith),
    (div_le_one (weight_pos A B t)).mpr (by linarith)⟩

def firstRow := integrate (firstWeight A B) (tests A)
def secondRow := integrate (weight A B) (firstRow A B)

theorem first_primitive : Primitive (tests A) (firstRow A B) (firstWeight A B) :=
  integrate_primitive (first_cont A B) (tests_cont A)

theorem row_cont : Continuous (firstRow A B) :=
  integrate_cont (first_cont A B) (tests_cont A)

theorem second_primitive : Primitive (firstRow A B) (secondRow A B) (weight A B) :=
  integrate_primitive (weight_cont A B) (row_cont A B)

theorem first_bound (h : t ∈ spanTime) : Bounded 4 (firstRow A B t) := by
  have m (x : ℝ) (hx : x ∈ spanTime) : |firstWeight A B x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(first_range A B hx).1],(first_range A B hx).2⟩
  have e := integrate_bound (first_cont A B) (tests_cont A)
    (by norm_num) (by norm_num) m (fun s _ => tests_bound A s) h
  norm_num at e
  exact e

theorem second_bound (h : t ∈ spanTime) : Bounded 2 (secondRow A B t) := by
  have m (x : ℝ) (hx : x ∈ spanTime) : |weight A B x| ≤ 2 :=
    abs_le.mpr ⟨by linarith [(weight_range A B hx).1],(weight_range A B hx).2⟩
  have e := integrate_bound (weight_cont A B) (row_cont A B)
    (by norm_num) (by norm_num) m (fun _ hs => first_bound A B hs) h
  norm_num at e
  exact e

theorem scale_gap (h : t ∈ spanTime) :
    (A.a t-B.a t) / weight A B t = dot (firstRow A B t) (params P Q) := by
  refine same (f := fun s => (A.a s-B.a s)/weight A B s)
    (g := fun s => dot (firstRow A B s) (params P Q)) h.1 ?_ ?_
  · rw [A.start.1,B.start.1,(first_primitive A B).zero]
    simp [dot]
  intro s hs
  have m : s ∈ spanTime := ⟨hs.1,hs.2.trans h.2⟩
  have p := weight_pos A B s
  refine ⟨_,?_,(first_primitive A B).rate s (params P Q)⟩
  apply (((da A m).fun_sub (da B m)).fun_div (dweight A B s) p.ne').congr_deriv
  rw [split,extended_eq A m,extended_eq B m,firstWeight]
  field_simp
  ring

theorem time_gap (h : t ∈ spanTime) :
    A.τ t-B.τ t = dot (secondRow A B t) (params P Q) := by
  refine same (f := fun s => A.τ s-B.τ s)
    (g := fun s => dot (secondRow A B s) (params P Q)) h.1 ?_ ?_
  · rw [A.start.2,B.start.2,(second_primitive A B).zero]
    simp [dot]
  intro s hs
  have m : s ∈ spanTime := ⟨hs.1,hs.2.trans h.2⟩
  refine ⟨_,?_,(second_primitive A B).rate s (params P Q)⟩
  rw [← scale_gap A B m,mul_div_cancel₀ _ (weight_pos A B s).ne']
  exact (A.evolves s m).2.2.fun_sub (B.evolves s m).2.2

def margin : ℝ :=
  ((1/2)*(1/32/2))^3 * (((1/24)*(1/64/2))^3 * ((1/128)^3/32))

theorem margin_pos : 0 < margin := by unfold margin; positivity

theorem volume : Lower (secondRow A B) (1/4) (1/32) margin := by
  have z : Lower (tests A) (1/4) 0 0 := by
    simpa using (tests_lower A (d := 0) le_rfl)
  have w (x : ℝ) (hx : x ∈ spanTime) : 1/24 ≤ firstWeight A B x := (first_range A B hx).1
  have k := (first_primitive A B).nonnegative (fun x hx => (by linarith [w x hx])) z
  have m : Lower (tests A) (1/4) (1/64/2) ((1/128)^3/32) := by
    rw [show (1:ℝ)/64/2 = 1/128 by norm_num]
    exact tests_lower A (by norm_num)
  have e := (first_primitive A B).lift (by norm_num) w z
    (show (0:ℝ) ≤ 1/64 by norm_num) (by norm_num) m
  unfold margin
  apply (second_primitive A B).lift (by norm_num) (fun x hx => (weight_range A B hx).1)
    k (by norm_num) (by norm_num)
  rw [show (1:ℝ)/32/2 = 1/64 by norm_num]
  exact e

end
end Theory.ExpandingHistory
end

/- math/ExpandingFringes.lean -/
section
/-!
# Uniform conditioning of the two clock readings

Both phases stay inside [1/64,1/2]. The derivative of either fringe
is bounded away from zero there. This aligns the two fits at the first
history's event times and bounds the remaining proper time discrepancy.
-/
namespace Theory.ExpandingHistory
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ExpandingProbe Set Real

abbrev phaseWindow := Icc (1/64:ℝ) (1/2)

def rate (p : ℝ) := 2*p*(1-p)*sin (1/64)

theorem rate_pos {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : 0 < rate p :=
  mul_pos (mul_pos (mul_pos (by norm_num) hp.1) (sub_pos.mpr hp.2))
    (sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three]))

theorem dfringe (p t : ℝ) : HasDerivAt (fringe p) (-(2*p*(1-p))*sin t) t := by
  apply ((((Real.hasDerivAt_cos t).const_sub 1).const_mul (2*p*(1-p))).const_sub 1).congr_deriv
  ring

theorem one_sided {p x y : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hx : x ∈ phaseWindow)
    (hy : y ∈ phaseWindow) (h : x ≤ y) :
    (y-x)*rate p ≤ fringe p x-fringe p y := by
  obtain ⟨z,hz,e⟩ := difference h (fun t _ => dfringe p t)
  have k := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ (1:ℝ)/64 by linarith [pi_gt_three])
    (show z ≤ π/2 by linarith [pi_gt_three,hz.2,hy.2]) (hx.1.trans hz.1)
  have r := mul_le_mul_of_nonneg_left k
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hp.1.le)
      (sub_nonneg.mpr hp.2.le)) (sub_nonneg.mpr h))
  unfold rate
  linarith

theorem align {p x y ε : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hx : x ∈ phaseWindow)
    (hy : y ∈ phaseWindow) (h : |fringe p x-fringe p y| ≤ ε) :
    |x-y| ≤ ε/rate p := by
  rw [le_div_iff₀ (rate_pos hp)]
  rcases le_total x y with l|l
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
    exact (one_sided hp hx hy l).trans ((le_abs_self _).trans h)
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  exact (one_sided hp hy hx l).trans ((le_abs_self _).trans ((abs_sub_comm _ _).le.trans h))

variable {P Q : Parameters} (A : History P) {s t : ℝ}

theorem proper (h : t ∈ Icc (0:ℝ) (1/4)) : A.τ t ∈ Icc t (2*t) := by
  have r (s : ℝ) (hs : s ∈ Icc 0 t) := A.evolves s ⟨hs.1,hs.2.trans h.2⟩
  obtain ⟨x,hx,e⟩ := difference h.1 (fun s hs => (r s hs).2.2)
  obtain ⟨l,u⟩ := (r x hx).1
  rw [A.start.2,sub_zero,sub_zero] at e
  constructor <;> nlinarith [h.1]

theorem proper_lip (a : s ∈ Icc (0:ℝ) (1/4)) (b : t ∈ Icc (0:ℝ) (1/4)) :
    |A.τ s-A.τ t| ≤ 2*|s-t| := by
  have k {x y : ℝ} (u : x ∈ Icc (0:ℝ) (1/4)) (v : y ∈ Icc (0:ℝ) (1/4)) (l : x ≤ y) :
      |A.τ y-A.τ x| ≤ 2*|y-x| := by
    have r (w : ℝ) (hw : w ∈ Icc x y) := A.evolves w ⟨u.1.trans hw.1,hw.2.trans v.2⟩
    obtain ⟨z,hz,e⟩ := difference l (fun w hw => (r w hw).2.2)
    obtain ⟨i,j⟩ := (r z hz).1
    rw [e,abs_mul,abs_of_pos (show 0 < A.a z by linarith)]
    exact mul_le_mul_of_nonneg_right j (abs_nonneg _)
  rcases le_total t s with l|l
  · exact k b a l
  rw [abs_sub_comm,abs_sub_comm s t]
  exact k a b l

theorem limits {x : Fin 3 → ℝ} (hx : times x) (i : Fin 3) :
    x i ∈ Icc (1/32:ℝ) (6/32) := by
  have l : (0:ℝ) ≤ i.val := by positivity
  have r : (i.val:ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
  constructor <;> linarith [(hx i).1,(hx i).2]

theorem phase_limits (h : t ∈ Icc (1/32:ℝ) (6/32)) :
    t ∈ Icc (0:ℝ) (1/4) ∧ t ∈ phaseWindow ∧ 3/4*A.τ t ∈ phaseWindow := by
  obtain ⟨u,v⟩ := h
  have z : t ∈ Icc (0:ℝ) (1/4) := ⟨by linarith,by linarith⟩
  have k := proper A z
  exact ⟨z,⟨by linarith,by linarith⟩,⟨by linarith [k.1],by linarith [k.2]⟩⟩

def alignment : ℝ := 2/rate (7/25) + (4/3)/rate (24/25)

theorem alignment_pos : 0 < alignment := by
  have a := rate_pos (show (7/25:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
  have b := rate_pos (show (24/25:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
  unfold alignment
  positivity

theorem proper_error (B : History Q) {x y : Fin 3 → ℝ} {ε : ℝ}
    (hx : times x) (hy : times y) (h : UnsolvedTargets.ExpandingProbe.close A B x y ε) (i : Fin 3) :
    |A.τ (x i)-B.τ (x i)| ≤ alignment*ε := by
  obtain ⟨a,b,c⟩ := phase_limits A (limits hx i)
  obtain ⟨d,e,f⟩ := phase_limits B (limits hy i)
  have j := align (p := 7/25) (by constructor <;> norm_num) b e (h i).1
  have k := align (p := 24/25) (by constructor <;> norm_num) c f (h i).2
  rw [← mul_sub,abs_mul,abs_of_pos (show (0:ℝ) < 3/4 by norm_num)] at k
  have u := proper_lip B d a
  rw [abs_sub_comm (y i)] at u
  refine (abs_sub_le _ (B.τ (y i)) _).trans ?_
  unfold alignment
  simp only [div_eq_mul_inv] at j k ⊢
  linarith

end
end Theory.ExpandingHistory
end

/- math/ThreeConstantRecovery.lean -/
section
/-!
# Three pairs of noisy readings determine three constants

The inverse estimate is global on the parameter box. Each history
has its own unobserved conformal times. The constant here is a
conservative certificate and no optimal conditioning is asserted.
-/
namespace Theory.ExpandingHistory
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ExpandingProbe OrderedVolume Set

def stability : ℝ := 3 * (6*2^2/margin) * alignment

theorem stability_pos : 0 < stability :=
  mul_pos (mul_pos (by norm_num) (div_pos (by norm_num) margin_pos)) alignment_pos

variable {P Q : Parameters} (A : History P) (B : History Q)
  {x y : Fin 3 → ℝ} {ε : ℝ}

theorem observations (hx : times x) :
    margin ≤ det (secondRow A B (x 0)) (secondRow A B (x 1)) (secondRow A B (x 2)) := by
  have a := hx 0
  have b := hx 1
  have c := hx 2
  norm_num at a b c
  apply volume A B <;> linarith

theorem coordinates (hx : times x) (hy : times y) (h : UnsolvedTargets.ExpandingProbe.close A B x y ε)
    (i : Fin 3) : |params P Q i| ≤ (6*2^2/margin)*(alignment*ε) := by
  have t (j : Fin 3) := (phase_limits A (limits hx j)).1
  have q (j : Fin 3) : |dot (secondRow A B (x j)) (params P Q)| ≤ alignment*ε := by
    rw [← time_gap A B (t j)]
    exact proper_error A B hx hy h j
  exact recover (second_bound A B (t 0)) (second_bound A B (t 1)) (second_bound A B (t 2))
    margin_pos (observations A B hx) (q 0) (q 1) (q 2) i

theorem inverse (hx : times x) (hy : times y) (h : UnsolvedTargets.ExpandingProbe.close A B x y ε) :
    |P.κ-Q.κ| + |P.Λ-Q.Λ| + |P.k-Q.k| ≤ stability*ε := by
  have a := coordinates A B hx hy h 0
  have b := coordinates A B hx hy h 1
  have c := coordinates A B hx hy h 2
  change |P.Λ-Q.Λ| ≤ (6*2^2/margin)*(alignment*ε) at c
  norm_num [params,abs_mul] at a b
  norm_num [stability] at c ⊢
  linarith [abs_nonneg (P.k-Q.k)]

theorem exact_parameters (hx : times x) (hy : times y) (h : UnsolvedTargets.ExpandingProbe.close A B x y 0) :
    P.κ = Q.κ ∧ P.Λ = Q.Λ ∧ P.k = Q.k := by
  have e := inverse A B hx hy h
  rw [mul_zero] at e
  have a := abs_nonneg (P.κ-Q.κ)
  have b := abs_nonneg (P.Λ-Q.Λ)
  have c := abs_nonneg (P.k-Q.k)
  refine ⟨?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> apply abs_eq_zero.mp <;> linarith

theorem solution : UnsolvedTargets.threeConstantRecovery :=
  ⟨fun p => ⟨model p⟩,stability,stability_pos,fun _ _ a b _ _ hx hy _ _ h =>
    inverse a b hx hy h⟩

end
end Theory.ExpandingHistory
end

/- Result checks -/
example : UnsolvedTargets.threeConstantRecovery := Theory.ExpandingHistory.solution

#print axioms Theory.ExpandingHistory.solution
#print axioms Theory.ExpandingHistory.inverse
#print axioms Theory.ExpandingHistory.exact_parameters
