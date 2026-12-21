import Mathlib

/-!
# JacobiClocks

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

/- math/JacobiBounds.lean -/
section
/-!
# Uniform short-time control of scalar Jacobi channels

Use the mean value theorem twice and a maximum on the whole launch
interval. The estimates require only the supplied differential
equations, the magnitude bound and the variation bound on the channel.
-/
namespace Theory.JacobiBounds
noncomputable section
set_option autoImplicit false
open Set UnsolvedTargets.MovingProbe

variable {f v : ℝ → ℝ} {x t M h : ℝ}

theorem increment (ht : x ≤ t) (d : ∀ s ∈ Icc x t, HasDerivAt f (v s) s)
    (b : ∀ s ∈ Icc x t, |v s| ≤ M) : |f t-f x| ≤ M*(t-x) := by
  rcases ht.eq_or_lt with rfl|l
  · simp
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope f v l
    (fun s a => (d s a).continuousAt.continuousWithinAt)
    (fun s a => d s (Ioo_subset_Icc_self a))
  have k := b s (Ioo_subset_Icc_self hs)
  rw [e,abs_div,abs_of_pos (sub_pos.mpr l),div_le_iff₀ (sub_pos.mpr l)] at k
  exact k

theorem linear_error (ht : 0 ≤ t) (hm : 0 ≤ M)
    (d : ∀ s ∈ Icc 0 t, HasDerivAt f (v s) s)
    (b : ∀ s ∈ Icc 0 t, ∃ a, HasDerivAt v a s ∧ |a| ≤ M) :
    |f t-f 0-t*v 0| ≤ M*t^2 := by
  have r (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt v (deriv v s) s := by
    obtain ⟨a,j,_⟩ := b s hs
    rw [j.deriv]
    exact j
  have w (s : ℝ) (hs : s ∈ Icc 0 t) : |deriv v s| ≤ M := by
    obtain ⟨a,j,l⟩ := b s hs
    rwa [j.deriv]
  have q (s : ℝ) (hs : s ∈ Icc 0 t) : |v s-v 0| ≤ M*t := by
    have sub := Icc_subset_Icc_right (b := (0:ℝ)) hs.2
    have e := increment hs.1 (fun y hy => r y (sub hy)) (fun y hy => w y (sub hy))
    rw [sub_zero] at e
    exact e.trans (mul_le_mul_of_nonneg_left hs.2 hm)
  have u (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun y => f y-y*v 0) (v s-v 0) s := by
    simpa only [one_mul] using (d s hs).fun_sub ((hasDerivAt_id' s).mul_const (v 0))
  have e := increment ht u q
  simp only [zero_mul,sub_zero,mul_assoc,← sq] at e
  rw [sub_right_comm]
  exact e

theorem envelope (hh : 0 < h) (hi : h ≤ 1/1000) (hf : |f 0| ≤ 1) (hv : |v 0| ≤ 1)
    (d : ∀ s ∈ Icc 0 (2*h), HasDerivAt f (v s) s)
    (b : ∀ s ∈ Icc 0 (2*h), ∃ a, HasDerivAt v a s ∧ |a| ≤ |f s|)
    (t : ℝ) (ht : t ∈ Icc 0 (2*h)) : |f t| ≤ 2 := by
  have c : ContinuousOn (fun s => |f s|) (Icc 0 (2*h)) :=
    fun s a => (d s a).continuousAt.abs.continuousWithinAt
  obtain ⟨x,hx,z⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by positivity)) c
  have sub := Icc_subset_Icc_right (b := (0:ℝ)) hx.2
  have w := linear_error hx.1 (abs_nonneg (f x)) (fun s a => d s (sub a))
    (fun s a => by
      obtain ⟨k,e,r⟩ := b s (sub a)
      exact ⟨k,e,r.trans (z (sub a))⟩)
  have u : |x*v 0| ≤ x := by
    rw [abs_mul,abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right hx.1 hv
  have e : |f x| ≤ |f x| * x^2+x+1 := by
    have p := (abs_add_le (f x-f 0-x*v 0) (x*v 0)).trans (add_le_add w u)
    rw [sub_add_cancel] at p
    simpa only [sub_add_cancel] using (abs_add_le (f x-f 0) (f 0)).trans (add_le_add p hf)
  have l : x ≤ 1/4 := by linarith [hx.2]
  have r : x^2 ≤ 1/4 := by nlinarith [hx.1]
  exact (z ht).trans (show |f x| ≤ 2 by linarith [mul_le_mul_of_nonneg_left r (abs_nonneg (f x))])

variable (a : Run h)

theorem accel (hs : x ∈ Icc 0 (2*h)) (y : ℝ) : |-(a.K x)*y| ≤ |y| := by
  rw [abs_mul,abs_neg]
  exact mul_le_of_le_one_left (abs_nonneg _) (a.bounded x hs)

theorem bounded_A (hh : 0 < h) (hi : h ≤ 1/1000) (s : ℝ) (hs : s ∈ Icc 0 (2*h)) :
    |a.A s| ≤ 2 := by
  exact envelope hh hi (by simp [a.start.1]) (by simp [a.start.2.2.1])
    (fun t ht => (a.motion t ht).1) (fun t ht =>
      ⟨_,(a.motion t ht).2.2.1,accel a ht _⟩) s hs

theorem bounded_B (hh : 0 < h) (hi : h ≤ 1/1000) (s : ℝ) (hs : s ∈ Icc 0 (2*h)) :
    |a.B s| ≤ 2 := by
  exact envelope hh hi (by simp [a.start.2.1]) (by simp [a.start.2.2.2])
    (fun t ht => (a.motion t ht).2.1) (fun t ht =>
      ⟨_,(a.motion t ht).2.2.2,accel a ht _⟩) s hs

theorem first_A (hh : 0 < h) (hi : h ≤ 1/1000) (ht : t ∈ Icc 0 (2*h)) :
    |a.A t-1| ≤ 2*t^2 := by
  have s := Icc_subset_Icc_right (b := (0:ℝ)) ht.2
  have e := linear_error ht.1 (show (0:ℝ) ≤ 2 by norm_num)
    (fun x hx => (a.motion x (s hx)).1) (fun x hx =>
      ⟨_,(a.motion x (s hx)).2.2.1,(accel a (s hx) _).trans (bounded_A a hh hi x (s hx))⟩)
  simpa [a.start.1,a.start.2.2.1] using e

theorem first_B (hh : 0 < h) (hi : h ≤ 1/1000) (ht : t ∈ Icc 0 (2*h)) :
    |a.B t| ≤ 2*t := by
  have s := Icc_subset_Icc_right (b := (0:ℝ)) ht.2
  have e := linear_error ht.1 (show (0:ℝ) ≤ 2 by norm_num)
    (fun x hx => (a.motion x (s hx)).2.1) (fun x hx =>
      ⟨_,(a.motion x (s hx)).2.2.2,(accel a (s hx) _).trans (bounded_B a hh hi x (s hx))⟩)
  rw [a.start.2.1,a.start.2.2.2,sub_zero,mul_one] at e
  rw [abs_le] at e ⊢
  have r : t ≤ 1/2 := by linarith [ht.2]
  constructor <;> nlinarith [ht.1]

end
end Theory.JacobiBounds
end

/- math/JacobiChange.lean -/
section
/-!
# The change of variable in a Jacobi equation

For a change of time φ with positive derivative q, the functions
1/√q and φ/√q solve the same scalar equation. Their Wronskian is one.
The curvature is half the Schwarzian derivative of φ. Explicit bounds
on four derivatives give a sufficient condition for the permitted
curvature and its variation.
-/
namespace Theory.JacobiBounds
noncomputable section
set_option autoImplicit false
open Real Set UnsolvedTargets.MovingProbe

structure Curve where
  φ : ℝ → ℝ
  q : ℝ → ℝ
  u : ℝ → ℝ
  p : ℝ → ℝ
  j : ℝ → ℝ
  first : ∀ t, HasDerivAt φ (q t) t
  second : ∀ t, HasDerivAt q (u t) t
  third : ∀ t, HasDerivAt u (p t) t
  fourth : ∀ t, HasDerivAt p (j t) t

namespace Curve
variable (f : Curve) {t : ℝ}

def A (t : ℝ) := (√(f.q t))⁻¹
def B (t : ℝ) := f.φ t * f.A t
def v (t : ℝ) := (-(f.u t)/(2*f.q t))*f.A t
def w (t : ℝ) := f.q t*f.A t + f.φ t*f.v t
def K (t : ℝ) := f.p t/(2*f.q t) - 3*(f.u t)^2/(4*(f.q t)^2)
def slope (t : ℝ) :=
  f.j t/(2*f.q t) - 2*f.u t*f.p t/(f.q t)^2 + 3*(f.u t)^3/(2*(f.q t)^3)

theorem A_sq (hq : 0 < f.q t) : f.A t ^ 2 = (f.q t)⁻¹ := by
  rw [A,inv_pow,sq_sqrt hq.le]

theorem wronskian (hq : 0 < f.q t) : f.A t*f.w t - f.B t*f.v t = 1 := by
  rw [B,w]
  linear_combination f.q t*(f.A_sq hq) + mul_inv_cancel₀ hq.ne'

theorem dA (hq : 0 < f.q t) : HasDerivAt f.A (f.v t) t := by
  have a := ((f.second t).sqrt hq.ne').fun_inv (sqrt_pos.2 hq).ne'
  apply a.congr_deriv
  rw [v,A,sq_sqrt hq.le]
  field_simp

theorem dB (hq : 0 < f.q t) : HasDerivAt f.B (f.w t) t :=
  (f.first t).fun_mul (f.dA hq)

theorem dv (hq : 0 < f.q t) : HasDerivAt f.v (-(f.K t)*f.A t) t := by
  have z := (f.third t).fun_neg.fun_div ((f.second t).const_mul 2) (by positivity)
  apply (z.fun_mul (f.dA hq)).congr_deriv
  unfold K v
  field_simp
  ring

theorem dw (hq : 0 < f.q t) : HasDerivAt f.w (-(f.K t)*f.B t) t := by
  have l := (f.second t).fun_mul (f.dA hq)
  have r := (f.first t).fun_mul (f.dv hq)
  apply (l.fun_add r).congr_deriv
  unfold B v
  field_simp
  ring

theorem dK (hq : 0 < f.q t) : HasDerivAt f.K (f.slope t) t := by
  have l := (f.fourth t).fun_div ((f.second t).const_mul 2) (by positivity)
  have r := (((f.third t).fun_pow 2).const_mul 3).fun_div
    (((f.second t).fun_pow 2).const_mul 4) (by positivity)
  apply (l.fun_sub r).congr_deriv
  norm_num [slope]
  field_simp
  ring

structure Control (t : ℝ) : Prop where
  regular : 1/2 ≤ f.q t
  u : |f.u t| ≤ 1/10
  p : |f.p t| ≤ 1/10
  j : |f.j t| ≤ 1/2

variable {f}

theorem Control.pos (h : f.Control t) : 0 < f.q t := by linarith [h.regular]

theorem Control.magnitude (h : f.Control t) : |f.K t| ≤ 1 := by
  have hq := h.pos
  rw [K]
  refine (abs_sub _ _).trans ?_
  simp only [abs_div,abs_mul,abs_pow,abs_of_pos hq,abs_of_pos (show (0:ℝ)<3 by norm_num),
    abs_of_pos (show (0:ℝ)<2 by norm_num),abs_of_pos (show (0:ℝ)<4 by norm_num)]
  calc
    _ ≤ (1/10:ℝ)/(2*(1/2)) + 3*(1/10)^2/(4*(1/2)^2) := by
      gcongr <;> first | exact h.p | exact h.u | exact h.regular
    _ ≤ 1 := by norm_num

theorem Control.rate (h : f.Control t) : |f.slope t| ≤ 1 := by
  have hq := h.pos
  rw [slope]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  simp only [abs_div,abs_mul,abs_pow,abs_of_pos hq,abs_of_pos (show (0:ℝ)<3 by norm_num),
    abs_of_pos (show (0:ℝ)<2 by norm_num)]
  calc
    _ ≤ (1/2:ℝ)/(2*(1/2)) + 2*(1/10)*(1/10)/(1/2)^2 +
        3*(1/10)^3/(2*(1/2)^3) := by
      gcongr <;> first | exact h.p | exact h.u | exact h.j | exact h.regular
    _ ≤ 1 := by norm_num

theorem lipschitz {h : ℝ} (c : ∀ s ∈ Icc 0 (2*h), f.Control s)
    {s : ℝ} (hs : s ∈ Icc 0 (2*h)) (ht : t ∈ Icc 0 (2*h)) :
    |f.K s - f.K t| ≤ |s-t| := by
  have k {x y} (a : x ∈ Icc 0 (2*h)) (b : y ∈ Icc 0 (2*h)) (e : x ≤ y) :
      |f.K y - f.K x| ≤ |y-x| := by
    have r (z : ℝ) (hz : z ∈ Icc x y) : f.Control z :=
      c z ⟨a.1.trans hz.1,hz.2.trans b.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr e)]
    simpa only [one_mul] using increment e (fun z hz => f.dK (r z hz).pos)
      (fun z hz => (r z hz).rate)
  rcases le_total t s with e|e
  · exact k ht hs e
  rw [abs_sub_comm,abs_sub_comm s t]
  exact k hs ht e

end Curve
end
end Theory.JacobiBounds
end

/- math/JacobiWarp.lean -/
section
/-!
# A family with hidden launch curvature

Writing r = h + ε/h², the added part of φ at time t is
t³ ((h−t)²/h + ε/h²) / 1000. At the reading time h the first
part and its derivative vanish exactly. The second part produces
an error small enough to hide inside the allowed noise.
-/
namespace Theory.JacobiBounds
noncomputable section
set_option autoImplicit false
open Real Set UnsolvedTargets.MovingProbe

def warp (h r : ℝ) : Curve where
  φ t := t + (r*t^3-2*t^4+t^5/h)/1000
  q t := 1 + (3*r*t^2-8*t^3+5*t^4/h)/1000
  u t := (6*r*t-24*t^2+20*t^3/h)/1000
  p t := (6*r-48*t+60*t^2/h)/1000
  j t := (-48+120*t/h)/1000
  first t := by
    have d := (((hasDerivAt_pow 3 t).const_mul r).fun_sub
      ((hasDerivAt_pow 4 t).const_mul 2)).fun_add ((hasDerivAt_pow 5 t).div_const h)
    apply ((hasDerivAt_id' t).fun_add (d.div_const 1000)).congr_deriv
    norm_num
    ring
  second t := by
    have d := (((hasDerivAt_pow 2 t).const_mul (3*r)).fun_sub
      ((hasDerivAt_pow 3 t).const_mul 8)).fun_add (((hasDerivAt_pow 4 t).const_mul 5).div_const h)
    apply ((d.div_const 1000).const_add 1).congr_deriv
    norm_num
    ring
  third t := by
    have d := (((hasDerivAt_id' t).const_mul (6*r)).fun_sub
      ((hasDerivAt_pow 2 t).const_mul 24)).fun_add (((hasDerivAt_pow 3 t).const_mul 20).div_const h)
    apply (d.div_const 1000).congr_deriv
    norm_num
    ring
  fourth t := by
    have d := (((hasDerivAt_id' t).const_mul 48).const_sub (6*r)).fun_add
      (((hasDerivAt_pow 2 t).const_mul 60).div_const h)
    apply (d.div_const 1000).congr_deriv
    norm_num
    ring

variable {h ε r : ℝ}

theorem control (hh : 0 < h) (hi : h ≤ 1/1000) (hr : r ∈ Icc (0:ℝ) 2)
    (t : ℝ) (ht : t ∈ Icc 0 (2*h)) : (warp h r).Control t := by
  have t₀ := ht.1
  have t₁ : t ≤ 1/2 := by linarith [ht.2]
  have r₀ := hr.1
  have r₁ := hr.2
  have u₀ : 0 ≤ t/h := by positivity
  have u₁ : t/h ≤ 2 := (div_le_iff₀ hh).mpr ht.2
  have t₂ : t^2 ≤ 1 := pow_le_one₀ t₀ (by linarith)
  have t₃ : t^3 ≤ 1 := pow_le_one₀ t₀ (by linarith)
  constructor
  · change 1/2 ≤ 1+(3*r*t^2-8*t^3+5*t^4/h)/1000
    linarith [show 0 ≤ 3*r*t^2 by positivity,show 0 ≤ 5*t^4/h by positivity]
  · change |(6*r*t-24*t^2+20*t^3/h)/1000| ≤ 1/10
    rw [show 20*t^3/h = 20*t^2*(t/h) by ring,abs_le]
    have v := mul_le_mul t₂ u₁ u₀ zero_le_one
    have z := mul_le_mul r₁ t₁ t₀ (by norm_num)
    constructor <;> linarith [sq_nonneg t,mul_nonneg r₀ t₀,mul_nonneg (sq_nonneg t) u₀]
  · change |(6*r-48*t+60*t^2/h)/1000| ≤ 1/10
    rw [show 60*t^2/h = 60*t*(t/h) by ring,abs_le]
    have v := mul_le_mul t₁ u₁ u₀ (by norm_num)
    constructor <;> linarith [mul_nonneg t₀ u₀]
  change |(-48+120*t/h)/1000| ≤ 1/2
  rw [mul_div_assoc,abs_le]
  constructor <;> linarith

theorem launch (h r : ℝ) : (warp h r).K 0 = 3*r/1000 := by
  norm_num [Curve.K,warp]
  ring

theorem parameter (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ∈ Icc 0 (h^2)) :
    h+ε/h^2 ∈ Icc (0:ℝ) 2 := by
  have p := he.1
  exact ⟨by positivity,by linarith [(div_le_one (by positivity : 0 < h^2)).mpr he.2]⟩

def altered (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ∈ Icc 0 (h^2)) : Run h :=
  let f := warp h (h+ε/h^2)
  let c := control hh hi (parameter hh hi he)
  { K := f.K, A := f.A, B := f.B, v := f.v, w := f.w
    t := h
    time := ⟨le_rfl,by linarith⟩
    start := by simp [f,Curve.A,Curve.B,Curve.v,Curve.w,warp]
    bounded := fun s hs => (c s hs).magnitude
    variation := fun _ hs _ ht => Curve.lipschitz c hs ht
    motion := fun s hs =>
      let p := (c s hs).pos
      ⟨f.dA p,f.dB p,f.dv p,f.dw p⟩ }

theorem endpoint (hh : 0 < h) (ε : ℝ) :
    let f := warp h (h+ε/h^2)
    f.φ h = h+h*ε/1000 ∧ f.q h = 1+3*ε/1000 := by
  dsimp [warp]
  constructor <;> field_simp <;> ring

end
end Theory.JacobiBounds
end

/- math/JacobiReading.lean -/
section
/-!
# From the two fundamental solutions to the first cost

The first cost has quadratic coefficient 1-K(0). The second cost
provides a clock for this expansion through its difference with the
first cost. All estimates hold on the full launch interval.
-/
namespace Theory.JacobiBounds
noncomputable section
set_option autoImplicit false
open Set UnsolvedTargets.MovingProbe

variable {h t : ℝ} (a : Run h)

theorem cubic_A (hh : 0 < h) (hi : h ≤ 1/1000) (ht : t ∈ Icc 0 (2*h)) :
    |a.A t-1+a.K 0*t^2/2| ≤ 2*t^3 := by
  let F := fun s => a.A s + a.K 0*s^2/2
  let V := fun s => a.v s + a.K 0*s
  have sub := Icc_subset_Icc_right (b := (0:ℝ)) ht.2
  have e (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt F (V s) s := by
    apply ((a.motion s (sub hs)).1.fun_add
      (((hasDerivAt_pow 2 s).const_mul (a.K 0)).div_const 2)).congr_deriv
    norm_num [V]
    ring
  have k (s : ℝ) (hs : s ∈ Icc 0 t) : ∃ c, HasDerivAt V c s ∧ |c| ≤ 2*t := by
    have r := (a.motion s (sub hs)).2.2.1.fun_add ((hasDerivAt_id' s).const_mul (a.K 0))
    refine ⟨_,r,?_⟩
    have w := a.variation 0 ⟨le_rfl,by positivity⟩ s (sub hs)
    rw [zero_sub,abs_neg,abs_of_nonneg hs.1] at w
    rw [mul_one,show -a.K s*a.A s+a.K 0 = (a.K 0-a.K s) + -a.K s*(a.A s-1) by ring]
    refine (abs_add_le _ _).trans ((add_le_add w
      ((accel a (sub hs) _).trans (first_A a hh hi (sub hs)))).trans ?_)
    have u : s ≤ 1/2 := by linarith [(sub hs).2]
    nlinarith [hs.1,hs.2]
  have b := linear_error ht.1 (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ht.1) e k
  simp only [F,V,a.start.1,a.start.2.2.1,mul_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,add_zero,sub_zero] at b
  rw [show a.A t-1+a.K 0*t^2/2 = a.A t+a.K 0*t^2/2-1 by ring]
  exact b.trans_eq (by ring)

theorem cubic_B (hh : 0 < h) (hi : h ≤ 1/1000) (ht : t ∈ Icc 0 (2*h)) :
    |a.B t-t| ≤ 2*t^3 := by
  have sub := Icc_subset_Icc_right (b := (0:ℝ)) ht.2
  have e := linear_error ht.1 (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ht.1)
    (fun x hx => (a.motion x (sub hx)).2.1) (fun x hx =>
      ⟨_,(a.motion x (sub hx)).2.2.2,((accel a (sub hx) _).trans
        (first_B a hh hi (sub hx))).trans (by linarith [hx.2])⟩)
  rw [a.start.2.1,a.start.2.2.2,sub_zero,mul_one] at e
  simpa only [show 2*t*t^2 = 2*t^3 by ring] using e

def cost (s : ℝ) := a.A s^2 + a.B s^2

theorem quadratic (hh : 0 < h) (hi : h ≤ 1/1000) (ht : t ∈ Icc 0 (2*h)) :
    |cost a t - 1 - (1-a.K 0)*t^2| ≤ 5*t^3 := by
  have hp := ht.1
  have m : t ≤ 1/10 := by linarith [ht.2]
  have u : |(a.A t-1)^2| ≤ 4*t^4 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (first_A a hh hi ht) 2).trans_eq (by ring)
  have v : |(a.B t-t)*(a.B t+t)| ≤ 6*t^4 := by
    have k : |a.B t+t| ≤ 3*t := (abs_add_le _ _).trans (by
      rw [abs_of_nonneg hp]
      linarith [first_B a hh hi ht])
    rw [abs_mul]
    exact (mul_le_mul (cubic_B a hh hi ht) k (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have w : |2*(a.A t-1+a.K 0*t^2/2)| ≤ 4*t^3 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [cubic_A a hh hi ht]
  have e : cost a t - 1 - (1-a.K 0)*t^2 =
      (a.A t-1)^2 + 2*(a.A t-1+a.K 0*t^2/2) + (a.B t-t)*(a.B t+t) := by
    unfold cost
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add u w)) v).trans ?_)
  linarith [mul_le_mul_of_nonneg_right m (pow_nonneg hp 3)]

end
end Theory.JacobiBounds
end

/- math/JacobiDecoder.lean -/
section
/-!
# A decoder with unknown observation times

Each pair of costs supplies its own time estimate. The two channels
may have different observation times. The same formula works for
every admissible h and error.
-/
namespace Theory.JacobiBounds
noncomputable section
set_option autoImplicit false
open Set UnsolvedTargets.MovingProbe

def dial (x : Report) := (x.2-x.1-1)/2
def estimate (x : Report) := 1+(1-x.1)/(dial x)^2
def decoder (x y : Report) := estimate y - 4*estimate x

variable {h ε : ℝ} {a : Run h} {x : Report}

theorem dial_error (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ≤ h^2) (r : a.reports ε x) :
    |dial x - a.t| ≤ 2*h^2 := by
  have q : a.t ∈ Icc 0 (2*h) := ⟨hh.le.trans a.time.1,a.time.2⟩
  have z : |dial x-a.B a.t| ≤ ε := by
    obtain ⟨e,f⟩ := r
    unfold dial
    rw [abs_le] at e f ⊢
    constructor <;> linarith
  have p := pow_le_pow_left₀ q.1 q.2 3
  have t : 2*a.t^3 ≤ h^2 := by
    linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg h),sq_nonneg h]
  exact (abs_sub_le _ (a.B a.t) _).trans ((add_le_add (z.trans he)
    ((cubic_B a hh hi q).trans t)).trans_eq (by ring))

theorem dial_bounds (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ≤ h^2) (r : a.reports ε x) :
    h/2 ≤ dial x ∧ dial x ≤ 3*h := by
  have e := abs_le.mp (dial_error hh hi he r)
  constructor <;> nlinarith [a.time.1,a.time.2]

theorem dial_square (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ≤ h^2) (r : a.reports ε x) :
    |dial x ^ 2 - a.t^2| ≤ 10*h^3 := by
  obtain ⟨l,u⟩ := dial_bounds hh hi he r
  have e : |dial x+a.t| ≤ 5*h :=
    abs_le.mpr ⟨by linarith [a.time.1],by linarith [a.time.2]⟩
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul e (dial_error hh hi he r) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem numerator_bound (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ≤ h^2)
    (r : a.reports ε x) :
    |1-x.1+(1-a.K 0)*dial x^2| ≤ ε+60*h^3 := by
  have t : a.t ∈ Icc 0 (2*h) := ⟨hh.le.trans a.time.1,a.time.2⟩
  have k : |1-a.K 0| ≤ 2 := by
    have z := a.bounded 0 ⟨le_rfl,by positivity⟩
    rw [abs_le] at z ⊢
    constructor <;> linarith
  have e : |(1-a.K 0)*(dial x^2-a.t^2)| ≤ 20*h^3 := by
    rw [abs_mul]
    exact (mul_le_mul k (dial_square hh hi he r) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have q : |cost a a.t-1-(1-a.K 0)*a.t^2| ≤ 40*h^3 :=
    (quadratic a hh hi t).trans (by linarith [pow_le_pow_left₀ t.1 t.2 3])
  have z : |cost a a.t-x.1| ≤ ε := by rw [abs_sub_comm]; exact r.1
  rw [show 1-x.1+(1-a.K 0)*dial x^2 = cost a a.t-x.1 -
    (cost a a.t-1-(1-a.K 0)*a.t^2)+(1-a.K 0)*(dial x^2-a.t^2) by ring]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add z q)) e).trans_eq (by ring))

theorem error (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ∈ Icc 0 (h^2))
    (r : a.reports ε x) : |estimate x - a.K 0| ≤ 240*h+4*(ε/h^2) := by
  have p := (dial_bounds hh hi he.2 r).1
  have u : 0 < dial x := (by positivity : 0 < h/2).trans_le p
  have e : estimate x-a.K 0 = (1-x.1+(1-a.K 0)*dial x^2)/dial x^2 := by
    unfold estimate
    field_simp
    ring
  rw [e,abs_div,abs_of_nonneg (sq_nonneg (dial x)),div_le_iff₀ (by positivity)]
  have hp := he.1
  calc
    _ ≤ ε+60*h^3 := numerator_bound hh hi he.2 r
    _ = (240*h+4*(ε/h^2))*(h/2)^2 := by field_simp; ring
    _ ≤ _ := by gcongr

theorem guarantee (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ∈ Icc 0 (h^2)) :
    succeeds h ε (1200*h+20*(ε/h^2)) := by
  refine ⟨decoder,?_⟩
  intro a b x y rx ry
  rw [decoder,density,show estimate y-4*estimate x-(b.K 0-4*a.K 0) =
    estimate y-b.K 0-4*(estimate x-a.K 0) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (show (0:ℝ)<4 by norm_num)]
  linarith [error hh hi he rx,error hh hi he ry]

end
end Theory.JacobiBounds
end

/- math/JacobiAmbiguity.lean -/
section
/-!
# A pair of indistinguishable launches

The flat run and a run obtained by a polynomial change of time share
a report. They differ in launch curvature by 3(h+ε/h²)/1000.
The ambiguity remains at ε = 0 with the observation time fixed.
-/
namespace Theory.JacobiBounds
noncomputable section
set_option autoImplicit false
open Real Set UnsolvedTargets.MovingProbe

variable {h ε : ℝ}

def flat (hh : 0 < h) : Run h where
  K _ := 0
  A _ := 1
  B s := s
  v _ := 0
  w _ := 1
  t := h
  time := ⟨le_rfl,by linarith⟩
  start := ⟨rfl,rfl,rfl,rfl⟩
  bounded := by intros; norm_num
  variation := by intros; simp
  motion := by
    intro s _
    simp only [neg_zero,zero_mul]
    exact ⟨hasDerivAt_const _ _,hasDerivAt_id' _,hasDerivAt_const _ _,hasDerivAt_const _ _⟩

def observation (h : ℝ) : Report := (1+h^2,1+h^2+1+2*h)

theorem flat_report (hh : 0 < h) (he : 0 ≤ ε) : (flat hh).reports ε (observation h) := by
  simp [Run.reports,flat,observation,he]

theorem endpoint_A (hh : 0 < h) (he : 0 ≤ ε) :
    let f := warp h (h+ε/h^2)
    0 ≤ f.A h ∧ f.A h ≤ 1 ∧ |1-f.A h| ≤ 3*ε/1000 ∧ |1-f.A h^2| ≤ 3*ε/1000 := by
  intro f
  have e : f.q h = 1+3*ε/1000 := (endpoint hh ε).2
  have q : 0 < f.q h := by rw [e]; positivity
  have p : 0 < f.A h := by unfold Curve.A; positivity
  have z : f.A h^2*(1+3*ε/1000) = 1 := by
    rw [f.A_sq q,← e,inv_mul_cancel₀ q.ne']
  have b : f.A h ^ 2 ≤ 1 := by linarith [mul_nonneg (sq_nonneg (f.A h)) he]
  have u : f.A h ≤ 1 := by nlinarith
  have l : 1-3*ε/1000 ≤ f.A h ^ 2 := by linarith [mul_le_mul_of_nonneg_right b he]
  refine ⟨p.le,u,?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr u)]
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr b)]
  linarith

theorem endpoint_B (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ∈ Icc 0 (h^2)) :
    let f := warp h (h+ε/h^2)
    0 ≤ f.B h ∧ f.B h ≤ 1 ∧ |h-f.B h| ≤ 4*ε/1000 := by
  intro f
  obtain ⟨a,u,l,_⟩ := endpoint_A hh he.1
  change 0 ≤ f.A h at a
  change f.A h ≤ 1 at u
  change |1-f.A h| ≤ 3*ε/1000 at l
  have e : f.B h = (h+h*ε/1000)*f.A h := by
    rw [Curve.B, show f.φ h = h+h*ε/1000 from (endpoint hh ε).1]
  have p := he.1
  have b : ε ≤ 1 := by nlinarith [he.2]
  have t : h*ε ≤ h := mul_le_of_le_one_right hh.le b
  have n : h ≤ 1 := by linarith
  have g : h*ε ≤ ε := mul_le_of_le_one_left p n
  have r : f.B h ≤ h+h*ε/1000 := by rw [e]; exact mul_le_of_le_one_right (by positivity) u
  refine ⟨by rw [e]; positivity,by linarith,?_⟩
  rw [abs_le]
  have z := mul_le_mul_of_nonneg_left (abs_le.mp l).2 hh.le
  have k : h*f.A h ≤ f.B h := by rw [e]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) a
  constructor <;> linarith

theorem altered_report (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ∈ Icc 0 (h^2)) :
    (altered hh hi he).reports ε (observation h) := by
  let f := warp h (h+ε/h^2)
  have a : |1-f.A h^2| ≤ 3*ε/1000 := (endpoint_A hh he.1).2.2.2
  have b : 0 ≤ f.B h ∧ f.B h ≤ 1 ∧ |h-f.B h| ≤ 4*ε/1000 := endpoint_B hh hi he
  have p := he.1
  have k : |h^2-f.B h^2| ≤ 8*ε/1000 := by
    have w : |h+f.B h| ≤ 2 := abs_le.mpr ⟨by linarith [b.1],by linarith [b.2.1]⟩
    rw [sq_sub_sq,abs_mul]
    exact (mul_le_mul w b.2.2 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  change |1+h^2-(f.A h^2+f.B h^2)| ≤ ε ∧
    |1+h^2+1+2*h-(f.A h^2+f.B h^2+1+2*f.B h)| ≤ ε
  obtain ⟨l,m⟩ := abs_le.mp a
  obtain ⟨u,v⟩ := abs_le.mp k
  obtain ⟨e,r⟩ := abs_le.mp b.2.2
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem impossible (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ∈ Icc 0 (h^2))
    {R : ℝ} (hr : 2*R < 3*(h+ε/h^2)/1000) : ¬succeeds h ε R := by
  rintro ⟨g,k⟩
  have x := flat_report hh he.1
  have y := altered_report hh hi he
  have a := k _ _ _ _ x x
  have b := k _ _ _ _ x y
  have z : density (flat hh) (flat hh) = 0 := by simp [density,flat]
  have w : density (flat hh) (altered hh hi he) = 3*(h+ε/h^2)/1000 := by
    simp only [density,flat,altered,launch,mul_zero,sub_zero]
  rw [z,sub_zero,abs_le] at a
  rw [w,abs_le] at b
  linarith

theorem solution : UnsolvedTargets.movingClockDensity := by
  intro h hh hi ε he r
  have p := he.1
  have u : 0 ≤ ε/h^2 := by positivity
  constructor
  · obtain ⟨g,e⟩ := guarantee hh hi he
    exact ⟨g,fun a b x y k l => (e a b x y k l).trans (by unfold r; linarith)⟩
  exact impossible hh hi he (by unfold r; linarith)

end
end Theory.JacobiBounds
end

/- Result checks -/
example : UnsolvedTargets.movingClockDensity := Theory.JacobiBounds.solution

#print axioms Theory.JacobiBounds.guarantee
#print axioms Theory.JacobiBounds.impossible
#print axioms Theory.JacobiBounds.altered_report
#print axioms Theory.JacobiBounds.solution
