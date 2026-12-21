import Mathlib

/-!
# ScalarReturns

Source revision: https://github.com/kuprel/physics-lean/tree/adea852dae7b83f2e16bb6fd43adadd630dc578d/lean/math
The modules below follow dependency order, with imports collected above.
Each source block keeps its own scope. The closing checks name the results.
-/

/- math/FractionalGram.lean -/
section
/-!
# Strict negative type from fractional powers of finite Gram matrices

For a positive semidefinite matrix with unit diagonal and off-diagonal
entries in [0,1), the entrywise kernel (1 - t G) ^ α is strictly
conditionally negative for 0 < t, α < 1. The proof uses finite sums and
the mean value theorem. Entrywise powers become diagonally dominant.
This supplies the sign for a high derivative uniformly in t. Descend
one derivative at a time, using the Schur product theorem at t = 0.
-/
namespace Theory.FractionalGram
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped Classical Matrix

variable {I : Type*}

structure Correlation (G : Matrix I I ℝ) : Prop where
  psd : G.PosSemidef
  diag : ∀ i, G i i = 1
  nonneg : ∀ i j, 0 ≤ G i j
  separated : ∀ i j, i ≠ j → G i j < 1

variable {G : Matrix I I ℝ} {α t : ℝ} {n : ℕ}

theorem Correlation.le (h : Correlation G) (i j : I) : G i j ≤ 1 := by
  by_cases e : i = j
  · exact le_of_eq (e ▸ h.diag i)
  exact (h.separated i j e).le

theorem Correlation.base (h : Correlation G) (ht : t ∈ Ico (0:ℝ) 1) (i j : I) :
    0 < 1-t*G i j := by nlinarith [h.le i j,ht.1,ht.2]

variable [Fintype I]

def derivSum (G : Matrix I I ℝ) (c : I → ℝ) (α : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, c i*c j*(G i j)^n * (1-t*G i j)^(α-(n:ℝ))

theorem derivSum_rate (h : Correlation G) (c : I → ℝ) (α : ℝ) (n : ℕ)
    (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivAt (derivSum G c α n) (((n:ℝ)-α)*derivSum G c α (n+1) t) t := by
  unfold derivSum
  simp only [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have r : HasDerivAt (fun s : ℝ => 1-s*G i j) (-G i j) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (G i j)).const_sub 1
  apply ((r.rpow_const (p := α-(n:ℝ)) (.inl (h.base ht i j).ne')).const_mul _).congr_deriv
  rw [Nat.cast_add,Nat.cast_one, ← sub_sub, pow_succ]
  ring

omit [Fintype I] in
theorem schur_power (h : G.PosSemidef) (hn : 1 ≤ n) :
    (Matrix.of fun i j => G i j ^ n).PosSemidef := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show (Matrix.of fun i j => G i j ^ 1) = G by ext; simp]
    exact h
  | succ n _ ih =>
    rw [show (Matrix.of fun i j => G i j ^ (n+1)) =
      (Matrix.of fun i j => G i j ^ n) ⊙ G by ext; simp [pow_succ]]
    exact ih.hadamard h

theorem initial (h : G.PosSemidef) (c : I → ℝ) (α : ℝ) (hn : 1 ≤ n) :
    0 ≤ derivSum G c α n 0 := by
  have a := (schur_power h hn).dotProduct_mulVec_nonneg c
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum] at a
  simpa [derivSum,mul_comm,mul_left_comm,mul_assoc] using a

def lower (G : Matrix I I ℝ) (c : I → ℝ) (n : ℕ) : ℝ :=
  ∑ i, ∑ j, if i = j then c i ^ 2 else -|c i*c j| * G i j ^ n

theorem lower_limit (h : Correlation G) (c : I → ℝ) :
    Tendsto (lower G c) atTop (𝓝 (∑ i, c i ^ 2)) := by
  have k (i : I) : (∑ j : I, if i = j then c i ^ 2 else (0:ℝ)) = c i ^ 2 := by simp
  conv => rhs; arg 1; rw [show (∑ i, c i ^ 2) = ∑ i, ∑ j : I,
    if i = j then c i ^ 2 else (0:ℝ) by simp only [k]]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  by_cases e : i = j
  · simpa only [if_pos e] using (tendsto_const_nhds (x := c i^2) (f := atTop (α := ℕ)))
  simp only [if_neg e]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (h.nonneg i j)
    (h.separated i j e)).const_mul (-|c i*c j|)

theorem lower_positive (h : Correlation G) {c : I → ℝ} (hc : c ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 < lower G c n := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
  have s : 0 < ∑ i, c i ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  exact ((eventually_ge_atTop 1).and ((lower_limit h c).eventually (lt_mem_nhds s))).exists

theorem uniform_lower (h : Correlation G) (c : I → ℝ) (ha : α < 1) (hn : 1 ≤ n)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    lower G c n * (1-t)^(α-(n:ℝ)) ≤ derivSum G c α n t := by
  unfold lower derivSum
  simp only [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases e : i = j
  · subst j
    simp [h.diag,sq]
  rw [if_neg e]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hg := h.nonneg i j
  have p := h.base ⟨ht.1.le,ht.2⟩ i j
  have r := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht.2)
    (show 1-t ≤ 1-t*G i j by nlinarith [h.le i j,ht.1]) (sub_nonpos.mpr (ha.le.trans hn'))
  exact (mul_le_mul_of_nonpos_left r (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (abs_nonneg _)) (pow_nonneg hg n))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_abs_le _) (pow_nonneg hg n))
        (Real.rpow_nonneg p.le _))

theorem mean (h : Correlation G) (c : I → ℝ) (α : ℝ) (n : ℕ)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ s ∈ Ioo (0:ℝ) 1, ((n:ℝ)-α)*derivSum G c α (n+1) s =
      (derivSum G c α n t - derivSum G c α n 0) / t := by
  have r (s : ℝ) (hs : s ∈ Icc 0 t) :=
    derivSum_rate h c α n (show s ∈ Ico (0:ℝ) 1 from ⟨hs.1,hs.2.trans_lt ht.2⟩)
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope (derivSum G c α n)
    (fun x => ((n:ℝ)-α)*derivSum G c α (n+1) x) ht.1
    (fun x hx => (r x hx).continuousAt.continuousWithinAt) (fun x hx => r x (Ioo_subset_Icc_self hx))
  exact ⟨s,⟨hs.1,hs.2.trans ht.2⟩,by simpa only [sub_zero] using e⟩

theorem first_positive (h : Correlation G) {c : I → ℝ} (hc : c ≠ 0) (ha : α < 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < derivSum G c α 1 t := by
  obtain ⟨N,hN,p⟩ := lower_positive h hc
  suffices ∀ n, n ≤ N → 1 ≤ n → ∀ s ∈ Ioo (0:ℝ) 1, 0 < derivSum G c α n s from
    this 1 hN le_rfl t ht
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self =>
    intro _ s hs
    exact lt_of_lt_of_le (mul_pos p (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _))
      (uniform_lower h c ha hN hs)
  | of_succ n _ ih =>
    intro lo x hx
    obtain ⟨s,hs,e⟩ := mean h c α n hx
    have r : α < n := ha.trans_le (by exact_mod_cast lo)
    have d := mul_pos (sub_pos.mpr r) (ih (by omega) s hs)
    rw [e,lt_div_iff₀ hx.1, zero_mul] at d
    exact lt_of_le_of_lt (initial h.psd c α lo) (sub_pos.mp d)

theorem strict (h : Correlation G) {c : I → ℝ} (hc : c ≠ 0) (hz : ∑ i, c i = 0)
    (ha : α ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∑ i, ∑ j, c i*c j*(1-t*G i j)^α) < 0 := by
  obtain ⟨s,hs,e⟩ := mean h c α 0 ht
  have r := first_positive h hc ha.2 hs
  have d := mul_neg_of_neg_of_pos (show ((0:ℕ):ℝ)-α < 0 by simpa using ha.1) r
  have z : derivSum G c α 0 0 = 0 := by simp [derivSum,← Finset.mul_sum,hz]
  rw [e,z,sub_zero,div_lt_iff₀ ht.1,zero_mul] at d
  simpa [derivSum] using d

end
end Theory.FractionalGram
end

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

/- math/ScalarSeparation.lean -/
section
/-!
# One exact reference and one noisy return

The fitted radius varies with the trial dimension. Strict convexity
orders the fitted curves at every interior separation. One threshold
then handles infinitely many dimensions. Closed error intervals meeting
at even a single reading prevent a uniform decision.
-/
namespace Theory.ScalarSeparation
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ScalarProbe Real Set

variable {d e : ℕ} {B u v x ε : ℝ}

theorem radius_pos (hd : 0 < d) (hB : B ∈ Ioo (0:ℝ) 1) : 0 < fitted d B := by
  rw [fitted, sub_pos]
  exact Real.one_lt_rpow (one_lt_inv₀ hB.1 |>.mpr hB.2) (by positivity)

theorem reference (hd : 0 < d) (hB : B ∈ Ioo (0:ℝ) 1) :
    signal d (fitted d B) 1 = B := by
  rw [signal, fitted, mul_one, add_sub_cancel, ← Real.rpow_mul_natCast (inv_nonneg.mpr hB.1.le)]
  push_cast
  rw [one_div_mul_cancel (by positivity), Real.rpow_one, inv_inv]

theorem radius_unique (hd : 0 < d) (hu : 0 < u) (h : signal d u 1 = B) :
    fitted d B = u := by
  rw [← h,signal,mul_one,fitted,inv_inv,← Real.rpow_natCast_mul (by positivity)]
  push_cast
  rw [mul_one_div_cancel (by positivity),Real.rpow_one,add_sub_cancel_left]

theorem power_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h : (a^(2*d))⁻¹ = (b^(2*e))⁻¹) :
    b ^ ((e:ℝ)/d) = a := by
  apply (pow_left_inj₀ (Real.rpow_nonneg hb.le _) ha.le (show 2*d ≠ 0 by positivity)).mp
  rw [← Real.rpow_mul_natCast hb.le, inv_inj.mp h, ← Real.rpow_natCast b (2*e)]
  congr 1
  push_cast
  field_simp

theorem chord {q : ℝ} (hq : 1 < q) (hv : 0 < v) (hx : x ∈ Ioo (0:ℝ) 1) :
    (1+v*x)^q < 1 + ((1+v)^q - 1)*x := by
  have h := (strictConvexOn_rpow hq).2
    (mem_Ici.mpr (zero_le_one' ℝ))
    (mem_Ici.mpr (show 0 ≤ 1+v by positivity))
    (by linarith : (1:ℝ) ≠ 1+v) (sub_pos.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  simp only [smul_eq_mul,Real.one_rpow] at h
  rw [show (1-x)*1+x*(1+v) = 1+v*x by ring] at h
  linarith only [h]

theorem compare (hd : 0 < d) (he : d < e) (hu : 0 < u) (hv : 0 < v)
    (hx : x ∈ Ioo (0:ℝ) 1) (h : signal d u 1 = signal e v 1) :
    signal d u x < signal e v x := by
  rw [signal,signal,mul_one,mul_one] at h
  have a := power_ratio (by positivity) (by positivity) hd h
  have q : 1 < (e:ℝ)/d := (one_lt_div (by positivity)).mpr (by exact_mod_cast he)
  have b := chord q hv hx
  rw [a,add_sub_cancel_left] at b
  have : 0 < x := hx.1
  have c := pow_lt_pow_left₀ b (by positivity) (show 2*d ≠ 0 by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),
    show (e:ℝ)/d*((2*d:ℕ):ℝ) = ((2*e:ℕ):ℝ) by push_cast; field_simp,
    Real.rpow_natCast] at c
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr c

theorem ordered (hd : 0 < d) (he : d < e) (hB : B ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    curve d B x < curve e B x :=
  compare hd he (radius_pos hd hB) (radius_pos (hd.trans he) hB) hx
    ((reference hd hB).trans (reference (hd.trans he) hB).symm)

theorem ordered_le (hd : 0 < d) (he : d ≤ e) (hB : B ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioo (0:ℝ) 1) : curve d B x ≤ curve e B x := by
  rcases he.eq_or_lt with rfl | he
  · exact le_rfl
  exact (ordered hd he hB hx).le

theorem possible (hB : B ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1)
    (he : 2*ε < separation d B x) : decodes d B x ε := by
  refine ⟨Iic (curve d B x + ε), fun j hj u hu ref y hy => ?_⟩
  rw [← radius_unique (by omega : 0 < j) hu ref, ← curve, abs_le] at hy
  rw [mem_Iic]
  constructor
  · intro b
    by_contra! hj'
    have z := ordered_le (Nat.succ_pos d) hj' hB hx
    unfold separation at he
    linarith
  intro b
  have z := ordered_le (show 0 < j by omega) b hB hx
  linarith

theorem necessary (hd : 2 ≤ d) (hB : B ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1)
    (h : decodes d B x ε) : 2*ε < separation d B x := by
  obtain ⟨S,H⟩ := h
  have p : 0 < d := by omega
  have hlt := ordered p (Nat.lt_succ_self d) hB hx
  let y := (curve d B x + curve (d+1) B x)/2
  by_contra! he
  unfold separation at he
  have step (j : ℕ) (hj : 2 ≤ j) (w : |y-curve j B x| ≤ ε) : y ∈ S ↔ j ≤ d :=
    H j hj _ (radius_pos (by omega) hB) (reference (by omega) hB) _ w
  have a := (step d hd (by rw [abs_le]; dsimp [y]; constructor <;> linarith)).mpr le_rfl
  have b := (step (d+1) (by omega) (by rw [abs_le]; dsimp [y]; constructor <;> linarith)).mp a
  omega

theorem threshold (hd : 2 ≤ d) (hB : B ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < separation d B x ∧ ∀ ε : ℝ, 0 ≤ ε → (decodes d B x ε ↔ 2*ε < separation d B x) :=
  ⟨sub_pos.mpr (ordered (by omega) (Nat.lt_succ_self d) hB hx),
    fun _ _ => ⟨necessary hd hB hx,possible hB hx⟩⟩

end
end Theory.ScalarSeparation
end

/- math/ShellRigidity.lean -/
section
/-!
# Recovering an exponent from spherical data

The sample locations can be different in the two models. A fit at
a strictly larger exponent would require the new locations to be
affinely independent. In dimension m, m + 2 distinct locations force
the exponent and every scaled chord length. The argument also applies
when the two ambient dimensions differ.
-/
namespace Theory.ShellRigidity
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ScalarProbe FractionalGram Set
open scoped InnerProductSpace

variable {I E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {x : I → E} {y : I → F} {u v α : ℝ} {d e : ℕ}

def correlation (x : I → E) : Matrix I I ℝ :=
  Matrix.of fun i j => (1+⟪x i,x j⟫_ℝ)/2

theorem bounds (hx : ∀ i, ‖x i‖ = 1) (i j : I) :
    ⟪x i,x j⟫_ℝ ∈ Icc (-1:ℝ) 1 := by
  have h := abs_real_inner_le_norm (x i) (x j)
  rw [hx,hx,mul_one] at h
  exact abs_le.mp h

theorem base_pos (hx : ∀ i, ‖x i‖ = 1) (hu : 0 < u) (i j : I) :
    0 < 1+u*((1-⟪x i,x j⟫_ℝ)/2) := by
  have h := sub_nonneg.mpr (bounds hx i j).2
  positivity

variable [Fintype I]

theorem correlation_valid (hx : ∀ i, ‖x i‖ = 1) (hin : Function.Injective x) :
    Correlation (correlation x) := by
  constructor
  · have e : correlation x = (1/2:ℝ) •
        (Matrix.gram ℝ (fun _ : I => (1:ℝ)) + Matrix.gram ℝ x) := by
      ext i j
      simp [correlation, Matrix.gram_apply]
      ring
    rw [e]
    exact ((Matrix.posSemidef_gram ℝ _).add (Matrix.posSemidef_gram ℝ _)).smul (by norm_num)
  · intro i
    norm_num [correlation,real_inner_self_eq_norm_sq,hx]
  · intro i j
    change 0 ≤ (1+⟪x i,x j⟫_ℝ)/2
    linarith [(bounds hx i j).1]
  intro i j ne
  have k := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hin.ne ne)))
  rw [norm_sub_sq_real,hx,hx] at k
  change (1+⟪x i,x j⟫_ℝ)/2 < 1
  linarith

theorem strict_type (hx : ∀ i, ‖x i‖ = 1) (hin : Function.Injective x)
    (hu : 0 < u) {c : I → ℝ} (hc : c ≠ 0) (hz : ∑ i, c i = 0)
    (ha : α ∈ Ioo (0:ℝ) 1) :
    (∑ i, ∑ j, c i*c j*(1+u*((1-⟪x i,x j⟫_ℝ)/2))^α) < 0 := by
  have ht : u/(1+u) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  have cr := correlation_valid hx hin
  have e (i j : I) : (1+u*((1-⟪x i,x j⟫_ℝ)/2))^α =
      (1-u/(1+u)*correlation x i j)^α * (1+u)^α := by
    rw [← Real.mul_rpow (cr.base (Ioo_subset_Ico_self ht) i j).le (by positivity)]
    congr 1
    simp only [correlation,Matrix.of_apply]
    field_simp
    ring
  simp_rw [e,← mul_assoc _ _ ((1+u)^α),← Finset.sum_mul]
  exact mul_neg_of_neg_of_pos (strict cr hc hz ha ht) (by positivity)

theorem affine_zero {c : I → ℝ} (hz : ∑ i, c i = 0) (hy : ∑ i, c i • y i = 0) (v : ℝ) :
    (∑ i, ∑ j, c i*c j*(1+v*((1-⟪y i,y j⟫_ℝ)/2))) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have k : (∑ j, c j * ⟪y i,y j⟫_ℝ) = 0 := by
    simp_rw [← real_inner_smul_right,← inner_sum,hy,inner_zero_right]
  have e (j : I) : c i*c j*(1+v*((1-⟪y i,y j⟫_ℝ)/2)) =
      c i*(1+v/2)*c j - c i*(v/2)*(c j*⟪y i,y j⟫_ℝ) := by ring
  simp_rw [e,Finset.sum_sub_distrib,← Finset.mul_sum,hz,k,mul_zero,sub_zero]

theorem larger_independent (hx : ∀ i, ‖x i‖ = 1) (hin : Function.Injective x)
    (hy : ∀ i, ‖y i‖ = 1) (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (hlt : d < e)
    (fit : ∀ i j, signal d u ((1-⟪x i,x j⟫_ℝ)/2) =
      signal e v ((1-⟪y i,y j⟫_ℝ)/2)) :
    LinearIndependent ℝ (fun i => ((1:ℝ), y i)) := by
  by_contra hh
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hh
  have h0 : c ≠ 0 := fun e => hi (congrFun e i)
  have hz : ∑ i, c i = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hc
  have hsum : ∑ i, c i • y i = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd hc
  have he := hd.trans hlt
  have ha : (d:ℝ)/e ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)⟩
  have k := strict_type hx hin hu h0 hz ha
  have q (i j : I) := ScalarSeparation.power_ratio (base_pos hy hv i j)
    (base_pos hx hu i j) he (fit i j).symm
  simp_rw [q,affine_zero hz hsum] at k
  exact (lt_irrefl _) k

theorem identify [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hx : ∀ i, ‖x i‖ = 1) (ix : Function.Injective x)
    (hy : ∀ i, ‖y i‖ = 1) (iy : Function.Injective y)
    (dimx : 1 + Module.finrank ℝ E < Fintype.card I)
    (dimy : 1 + Module.finrank ℝ F < Fintype.card I)
    (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (he : 0 < e)
    (fit : ∀ i j, signal d u ((1-⟪x i,x j⟫_ℝ)/2) =
      signal e v ((1-⟪y i,y j⟫_ℝ)/2)) :
    d = e ∧ ∀ i j, u*(1-⟪x i,x j⟫_ℝ) = v*(1-⟪y i,y j⟫_ℝ) := by
  have eq : d = e := by
    rcases lt_trichotomy d e with h|h|h
    · have b := (larger_independent hx ix hy hu hv hd h fit).fintype_card_le_finrank
      rw [Module.finrank_prod,Module.finrank_self] at b
      exact (dimy.not_ge b).elim
    · exact h
    have b := (larger_independent hy iy hx hv hu he h
      (fun i j => (fit i j).symm)).fintype_card_le_finrank
    rw [Module.finrank_prod,Module.finrank_self] at b
    exact (dimx.not_ge b).elim
  subst e
  refine ⟨rfl,fun i j => ?_⟩
  have g := (pow_left_inj₀ (base_pos hx hu i j).le (base_pos hy hv i j).le
    (show 2*d ≠ 0 by positivity)).mp (inv_inj.mp (fit i j))
  linarith

end
end Theory.ShellRigidity
end

/- math/ThreeReturnClock.lean -/
section
/-!
# Three returns of one rotating clock

With step in (0, π) and no collision at lag three, the first three
returns determine the exponent, radius parameter and step. The proof
allows different steps in the two fits. At two lags an exact collision
already occurs between exponents two and four.
-/
namespace Theory.ThreeReturns
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ScalarProbe Real Set
open scoped InnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def axis (a : Clock) (i : Fin 4) : Plane :=
  WithLp.toLp 2 ![cos ((i.val:ℝ)*a.step),sin ((i.val:ℝ)*a.step)]

theorem axis_dot (a : Clock) (i j : Fin 4) :
    ⟪axis a i,axis a j⟫_ℝ = cos ((j.val:ℝ)*a.step - (i.val:ℝ)*a.step) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [axis,dotProduct,Fin.sum_univ_two,cos_sub]

theorem axis_unit (a : Clock) (i : Fin 4) : ‖axis a i‖ = 1 := by
  have h := axis_dot a i i
  rw [sub_self,cos_zero,real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (axis a i)]

theorem inside (a : Clock) : cos a.step ∈ Ioo (-1:ℝ) 1 := by
  have m := Ioo_subset_Icc_self a.branch
  have l := strictAntiOn_cos m (right_mem_Icc.mpr pi_pos.le) a.branch.2
  have r := strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) m a.branch.1
  rw [cos_pi] at l
  rw [cos_zero] at r
  exact ⟨l,r⟩

theorem lag (a : Clock) (i j : Fin 4) (h : i ≤ j) :
    ⟪axis a i,axis a j⟫_ℝ = cos (((j.val-i.val : ℕ):ℝ)*a.step) := by
  rw [axis_dot,Nat.cast_sub (show i.val ≤ j.val from h),sub_mul]

theorem different (a : Clock) (i j : Fin 4) (h : i < j) : axis a i ≠ axis a j := by
  intro eq
  have k := lag a i j h.le
  rw [eq,real_inner_self_eq_norm_sq,axis_unit,one_pow] at k
  have h₁ := (inside a).1
  have h₂ := (inside a).2
  rcases show j.val-i.val = 1 ∨ j.val-i.val = 2 ∨ j.val-i.val = 3 by omega with l|l|l
  · rw [l,Nat.cast_one,one_mul] at k
    exact h₂.ne k.symm
  · rw [l,Nat.cast_ofNat,cos_two_mul] at k
    nlinarith
  rw [l,Nat.cast_ofNat] at k
  exact a.distinct k.symm

theorem axis_injective (a : Clock) : Function.Injective (axis a) := by
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact (different a i j h eq).elim
  · exact h
  exact (different a j i h eq.symm).elim

variable {a b : Clock}

theorem table (h₁ : a.read 1 = b.read 1) (h₂ : a.read 2 = b.read 2)
    (h₃ : a.read 3 = b.read 3) (i j : Fin 4) :
    signal a.d a.u ((1-⟪axis a i,axis a j⟫_ℝ)/2) =
      signal b.d b.u ((1-⟪axis b i,axis b j⟫_ℝ)/2) := by
  have k (n : ℕ) (l : n < 4) : a.read n = b.read n := by
    interval_cases n
    · simp [Clock.read,signal]
    · exact h₁
    · exact h₂
    · exact h₃
  rcases le_total i j with h|h
  · rw [lag a i j h,lag b i j h]
    exact k (j.val-i.val) (by omega)
  rw [real_inner_comm,real_inner_comm (axis b j),lag a j i h,lag b j i h]
  exact k (i.val-j.val) (by omega)

theorem rigidity (h₁ : a.read 1 = b.read 1) (h₂ : a.read 2 = b.read 2)
    (h₃ : a.read 3 = b.read 3) : a = b := by
  have n : 1 + Module.finrank ℝ Plane < Fintype.card (Fin 4) := by simp [Plane]
  obtain ⟨d,fit⟩ := ShellRigidity.identify (axis_unit a) (axis_injective a)
    (axis_unit b) (axis_injective b) n n a.positive b.positive
    (by have := a.valid; omega) (by have := b.valid; omega) (table h₁ h₂ h₃)
  have one := fit 0 1
  have two := fit 0 2
  norm_num [axis_dot,cos_two_mul] at one two
  have p := mul_pos a.positive (sub_pos.mpr (inside a).2)
  have z : a.u*(1-cos a.step)*(cos a.step-cos b.step) = 0 := by
    linear_combination two/2 - (1+cos b.step)*one
  have c := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left p.ne')
  have s := strictAntiOn_cos.injOn (Ioo_subset_Icc_self a.branch) (Ioo_subset_Icc_self b.branch) c
  rw [c] at one
  have u := mul_right_cancel₀ (sub_pos.mpr (inside b).2).ne' one
  cases a
  cases b
  simp_all only

def first : Clock :=
  ⟨2,le_rfl,9,by norm_num, arccos (1/3),
    ⟨arccos_pos.mpr (by norm_num),arccos_lt_pi.mpr (by norm_num)⟩,
    by rw [cos_three_mul,cos_arccos (by norm_num) (by norm_num)]; norm_num⟩

def second : Clock :=
  ⟨4,by norm_num,2,by norm_num, π/2,
    ⟨by positivity,by linarith [pi_pos]⟩, by rw [cos_three_mul,cos_pi_div_two]; norm_num⟩

theorem collision :
    first.read 1 = 1/256 ∧ second.read 1 = 1/256 ∧
    first.read 2 = 1/6561 ∧ second.read 2 = 1/6561 ∧
    first.read 3 = (3/28)^4 ∧ second.read 3 = 1/256 := by
  norm_num [first,second,Clock.read,signal,cos_two_mul,cos_three_mul,cos_pi_div_two,
    cos_arccos (show (-1:ℝ) ≤ 1/3 by norm_num) (by norm_num)]

theorem solution : UnsolvedTargets.threeReturnClock := by
  constructor
  · intro a b i j k
    rw [rigidity i j k]
    exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  obtain ⟨a,b,c,d,e,f⟩ := collision
  exact ⟨first,second,by decide,a.trans b.symm,c.trans d.symm,by rw [e,f]; norm_num⟩

end
end Theory.ThreeReturns
end

/- math/ShellSimplex.lean -/
section
/-!
# A sharp sample threshold in each positive dimension

Centre and rescale the coordinate vectors in the hyperplane perpendicular
to the vector of ones. For the resulting regular simplex, two unequal
scales and exponents give exactly the same probabilities. Every pair of
distinct vertices nevertheless has a different distance in the two fits.
-/
namespace Theory.ShellRigidity
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ScalarProbe Real
open scoped InnerProductSpace

variable {m : ℕ}
abbrev Ambient (m : ℕ) := EuclideanSpace ℝ (Fin (m+1))

def ones (m : ℕ) : Ambient m := WithLp.toLp 2 (fun _ => (1:ℝ))

theorem ones_sq (m : ℕ) : ⟪ones m,ones m⟫_ℝ = (m:ℝ)+1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [ones,dotProduct]

theorem ones_ne (m : ℕ) : ones m ≠ 0 := by
  intro h
  have k := ones_sq m
  rw [h,inner_zero_left] at k
  exact (show 0 < (m:ℝ)+1 by positivity).ne k

def vertex (i : Fin (m+1)) : Ambient m :=
  √(1/((m:ℝ)*(m+1:ℝ))) • (((m:ℝ)+1) • EuclideanSpace.single i 1 - ones m)

theorem perp (i : Fin (m+1)) : vertex i ∈ (ℝ ∙ ones m)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,vertex,
    real_inner_smul_right,inner_sub_right,real_inner_smul_right,ones_sq,
    EuclideanSpace.inner_single_right]
  simp [ones]

theorem vertices (hm : 0 < m) (i j : Fin (m+1)) :
    ⟪vertex i, vertex j⟫_ℝ = if i = j then 1 else -1/(m:ℝ) := by
  have h : 0 < (m:ℝ) := by positivity
  rw [vertex,vertex,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
    sq_sqrt (by positivity),inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    ones_sq, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right]
  by_cases e : i = j <;> simp [ones,PiLp.single_apply,e] <;> field_simp <;> ring

theorem simplex (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hm : 0 < m) (dim : Module.finrank ℝ E = m) :
    ∃ x : Fin (m+1) → E, (∀ i, ‖x i‖ = 1) ∧ Function.Injective x ∧
      ∀ i j, i ≠ j → ⟪x i,x j⟫_ℝ = -1/(m:ℝ) := by
  let : Fact (Module.finrank ℝ (Ambient m) = m+1) := ⟨by simp [Ambient]⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) m (ones_ne m)
  let c := (stdOrthonormalBasis ℝ E).reindex (finCongr dim)
  let T := b.repr.trans c.repr.symm
  let x : Fin (m+1) → E := fun i => T ⟨vertex i,perp i⟩
  have dot (i j : Fin (m+1)) : ⟪x i,x j⟫_ℝ = if i = j then 1 else -1/(m:ℝ) := by
    unfold x
    rw [T.inner_map_map]
    exact vertices hm i j
  refine ⟨x,?_,?_,fun i j hij => (dot i j).trans (if_neg hij)⟩
  · intro i
    have h := dot i i
    rw [if_pos rfl,real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (x i)]
  intro i j h
  by_contra ne
  have a := dot i j
  rw [h,dot,if_pos rfl,if_neg ne] at a
  have n : -1/(m:ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  linarith

/-- The bound of m + 2 is necessary even if both fits use exactly
the same directions. The exponents can be chosen to be two and four. -/
theorem obstruction (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hm : 0 < m) (dim : Module.finrank ℝ E = m) :
    ∃ (x : Fin (m+1) → E) (u v : ℝ),
      (∀ i, ‖x i‖ = 1) ∧ Function.Injective x ∧ 0 < u ∧ 0 < v ∧
      (∀ i j, signal 2 u ((1-⟪x i,x j⟫_ℝ)/2) = signal 4 v ((1-⟪x i,x j⟫_ℝ)/2)) ∧
      ∀ i j, i ≠ j → 1+u*(1-⟪x i,x j⟫_ℝ) = 7 ∧ 1+v*(1-⟪x i,x j⟫_ℝ) = 3 := by
  obtain ⟨x,hx,hi,k⟩ := simplex E hm dim
  let u := 6*(m:ℝ)/(m+1:ℝ)
  let v := 2*(m:ℝ)/(m+1:ℝ)
  have t (i j) (h : i ≠ j) :
      1+u*(1-⟪x i,x j⟫_ℝ) = 7 ∧ 1+v*(1-⟪x i,x j⟫_ℝ) = 3 := by
    rw [k i j h]
    unfold u v
    constructor <;> field_simp <;> ring
  refine ⟨x,u,v,hx,hi,by unfold u; positivity,by unfold v; positivity,?_,t⟩
  intro i j
  by_cases e : i = j
  · subst j
    simp [signal,hx]
  obtain ⟨a,b⟩ := t i j e
  rw [signal,signal,show 1+u*((1-⟪x i,x j⟫_ℝ)/2) = 4 by linarith,
    show 1+v*((1-⟪x i,x j⟫_ℝ)/2) = 2 by linarith]
  norm_num

end
end Theory.ShellRigidity
end

/- math/SixStateGeometry.lean -/
section
/-!
# Four spatial directions and the six-state threshold

At six or more distinct unit directions, every fit gives the same
dimension and hyperbolic distances. At five directions the simplex
construction confuses two and four, with distances arcosh 7 and arcosh 3.
-/
namespace Theory.SixStateGeometry
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ScalarProbe Real
open scoped Quaternion InnerProductSpace

theorem recover {n : ℕ} (hn : 6 ≤ n) (a b : Shell n) (h : a.table = b.table) :
    a.d = b.d ∧ a.distance = b.distance := by
  have dim : 1 + Module.finrank ℝ ℍ < Fintype.card (Fin n) := by
    rw [Quaternion.finrank_eq_four,Fintype.card_fin]
    omega
  obtain ⟨d,r⟩ := ShellRigidity.identify a.unit a.distinct b.unit b.distinct dim dim
    a.positive b.positive (by have := a.valid; omega) (by have := b.valid; omega)
    (fun i j => congrFun (congrFun h i) j)
  refine ⟨d,?_⟩
  funext i j
  rw [Shell.distance,Shell.distance,r]

theorem ambiguity : ∃ a b : Shell 5, a.table = b.table ∧ a.d = 2 ∧ b.d = 4 ∧
    ∀ i j, i ≠ j → a.distance i j = arcosh 7 ∧ b.distance i j = arcosh 3 := by
  obtain ⟨x,u,v,hx,hi,hu,hv,s,r⟩ := ShellRigidity.obstruction ℍ (m := 4)
    (by norm_num) Quaternion.finrank_eq_four
  refine ⟨⟨2,le_rfl,u,hu,x,hx,hi⟩,⟨4,by norm_num,v,hv,x,hx,hi⟩,
    funext fun i => funext (s i),rfl,rfl,fun i j h => ?_⟩
  exact ⟨congrArg arcosh (r i j h).1,congrArg arcosh (r i j h).2⟩

theorem solution : UnsolvedTargets.sixStateGeometry := by
  refine ⟨recover le_rfl,?_⟩
  obtain ⟨a,b,h,d,e,r⟩ := ambiguity
  refine ⟨a,b,h,by rw [d,e]; norm_num,?_⟩
  intro eq
  obtain ⟨l,k⟩ := r 0 1 (by decide)
  rw [eq,k] at l
  have z := congrArg cosh l
  rw [cosh_arcosh (by norm_num),cosh_arcosh (by norm_num)] at z
  norm_num at z

end
end Theory.SixStateGeometry
end

/- math/ScalarOptimum.lean -/
section
/-!
# Optimal angular separation for a dimension test

An interior maximum exists by continuity. Two distinct interior global
maxima would give three stationary points. The logarithm of the ratio
of the two speeds has a derivative with affine numerator, ruling this out.
-/
namespace Theory.ScalarSeparation
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ScalarProbe Real Set Filter Topology

def speed (d : ℕ) (u x : ℝ) := (2*(d:ℝ)*u)/(1+u*x)^(2*d+1)

variable {d : ℕ} {u v B x y : ℝ}

theorem speed_pos (hd : 0 < d) (hu : 0 < u) (hx : 0 ≤ x) : 0 < speed d u x := by
  unfold speed
  positivity

theorem rate (hd : 0 < d) (hu : 0 < u) (hx : 0 ≤ x) :
    HasDerivAt (signal d u) (-speed d u x) x := by
  have h : HasDerivAt (fun t : ℝ => 1+u*t) u x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul u).const_add 1
  have p : 0 < 1+u*x := by positivity
  have h₁ := (h.fun_pow (2*d)).inv (pow_ne_zero _ p.ne')
  apply h₁.congr_deriv
  simp only [speed, Nat.cast_mul, Nat.cast_ofNat, pow_succ (1+u*x) (2*d)]
  have j : (1+u*x)^(2*d) = (1+u*x)^(2*d-1)*(1+u*x) :=
    by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [j]
  field_simp

def logRate (d : ℕ) (u x : ℝ) :=
  Real.log (2*(d:ℝ)*u) - (2*(d:ℝ)+1)*Real.log (1+u*x)

def decay (d : ℕ) (u x : ℝ) := (2*(d:ℝ)+1)*u/(1+u*x)

theorem log_speed (hd : 0 < d) (hu : 0 < u) (hx : 0 ≤ x) :
    Real.log (speed d u x) = logRate d u x := by
  rw [speed,Real.log_div (by positivity) (by positivity), Real.log_pow, logRate]
  push_cast
  rfl

theorem log_rate (d : ℕ) (hu : 0 < u) (hx : 0 ≤ x) :
    HasDerivAt (logRate d u) (-decay d u x) x := by
  have h : HasDerivAt (fun t : ℝ => 1+u*t) u x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul u).const_add 1
  apply (((h.log (by positivity)).const_mul (2*(d:ℝ)+1)).const_sub _).congr_deriv
  rw [decay,mul_div_assoc]

theorem single_decay (hu : 0 < u) (hv : 0 < v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : decay d u x = decay (d+1) v x) (b : decay d u y = decay (d+1) v y) :
    x = y := by
  rw [decay,decay,div_eq_div_iff (by positivity) (by positivity)] at a b
  push_cast at a b
  have e : (x-y)*(2*u*v) = 0 := by linear_combination b - a
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by positivity))

def difference (d : ℕ) (u v t : ℝ) := logRate d u t - logRate (d+1) v t

theorem between (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) (hx : 0 ≤ x) (hxy : x < y)
    (a : speed d u x = speed (d+1) v x) (b : speed d u y = speed (d+1) v y) :
    ∃ t ∈ Ioo x y, decay d u t = decay (d+1) v t := by
  have r (z : ℝ) (hz : 0 ≤ z) : HasDerivAt (difference d u v)
      (-decay d u z - -decay (d+1) v z) z :=
    (log_rate d hu hz).sub (log_rate _ hv hz)
  have e : difference d u v x = difference d u v y := by
    have hy := hx.trans hxy.le
    simp only [difference, ← log_speed hd hu hx, ← log_speed (Nat.succ_pos d) hv hx,
      ← log_speed hd hu hy, ← log_speed (Nat.succ_pos d) hv hy, a,b,sub_self]
  obtain ⟨z,hz,k⟩ := exists_deriv_eq_zero hxy
    (fun t ht => (r t (hx.trans ht.1)).continuousAt.continuousWithinAt) e
  rw [(r z (hx.trans hz.1.le)).deriv] at k
  exact ⟨z,hz,by linarith⟩

theorem gap_derivative (hd : 0 < d) (hB : B ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) :
    HasDerivAt (separation d B)
      (-speed (d+1) (fitted (d+1) B) x - -speed d (fitted d B) x) x :=
  (rate (Nat.succ_pos d) (radius_pos (Nat.succ_pos d) hB) hx).sub
    (rate hd (radius_pos hd hB) hx)

theorem no_tie (hd : 0 < d) (hB : B ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) (hxy : x < y)
    (a : deriv (separation d B) x = 0) (b : deriv (separation d B) y = 0)
    (e : separation d B x = separation d B y) : False := by
  have q (s : ℝ) (hs : 0 ≤ s) (v : deriv (separation d B) s = 0) :
      speed d (fitted d B) s = speed (d+1) (fitted (d+1) B) s := by
    rw [(gap_derivative hd hB hs).deriv] at v
    linarith
  obtain ⟨z,hz,k⟩ := exists_deriv_eq_zero hxy
    (fun t ht => (gap_derivative hd hB (hx.trans ht.1)).continuousAt.continuousWithinAt) e
  have hu := radius_pos hd hB
  have hv := radius_pos (Nat.succ_pos d) hB
  have hz₀ := hx.trans hz.1.le
  have v := q z hz₀ k
  obtain ⟨s,hs,l⟩ := between hd hu hv hx hz.1 (q x hx a) v
  obtain ⟨t,ht,r⟩ := between hd hu hv hz₀ hz.2 v (q y (hx.trans hxy.le) b)
  exact (hs.2.trans ht.1).ne (single_decay hu hv (hx.trans hs.1.le) (hz₀.trans ht.1.le) l r)

theorem optimum (hd : 2 ≤ d) (hB : B ∈ Ioo (0:ℝ) 1) :
    ∃ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, y ≠ x → separation d B y < separation d B x := by
  have pd : 0 < d := by omega
  have c : ContinuousOn (separation d B) (Icc 0 1) :=
    fun x hx => (gap_derivative pd hB hx.1).continuousAt.continuousWithinAt
  have m : 0 < separation d B (1/2) := (threshold hd hB (by constructor <;> norm_num)).1
  have inner {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (p : 0 < separation d B z) :
      z ∈ Ioo (0:ℝ) 1 := by
    refine ⟨hz.1.lt_of_ne ?_,hz.2.lt_of_ne ?_⟩
    · rintro rfl
      simp [separation,curve,signal] at p
    rintro rfl
    rw [separation,curve,curve,reference (Nat.succ_pos d) hB,reference pd hB,sub_self] at p
    exact (lt_irrefl _) p
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) c
  have a := inner hz (m.trans_le (hmax (by constructor <;> norm_num)))
  have v := (hmax.isLocalMax (Icc_mem_nhds a.1 a.2)).deriv_eq_zero
  refine ⟨z,a, fun t ht ne => (hmax ht).lt_of_ne ?_⟩
  intro e
  have b := inner ht (by rw [e]; exact m.trans_le (hmax (by constructor <;> norm_num)))
  have mt : IsMaxOn (separation d B) (Icc 0 1) t := fun i hi => (hmax hi).trans_eq e.symm
  have w := (mt.isLocalMax (Icc_mem_nhds b.1 b.2)).deriv_eq_zero
  rcases ne.lt_or_gt with h|h
  · exact no_tie pd hB ht.1 h w v e
  exact no_tie pd hB hz.1 h v w e.symm

theorem solution : UnsolvedTargets.scalarResolution :=
  fun _ hd _ hB => ⟨fun _ hx => threshold hd hB hx,optimum hd hB⟩

end
end Theory.ScalarSeparation
end

/- Result checks -/
example : UnsolvedTargets.scalarResolution := Theory.ScalarSeparation.solution
example : UnsolvedTargets.threeReturnClock := Theory.ThreeReturns.solution
example : UnsolvedTargets.sixStateGeometry := Theory.SixStateGeometry.solution

#print axioms Theory.ThreeReturns.solution
#print axioms Theory.ThreeReturns.collision
#print axioms Theory.SixStateGeometry.solution
#print axioms Theory.SixStateGeometry.ambiguity
#print axioms Theory.ScalarSeparation.solution
