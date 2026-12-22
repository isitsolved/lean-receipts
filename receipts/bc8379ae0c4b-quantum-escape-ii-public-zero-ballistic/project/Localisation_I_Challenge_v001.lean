module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Algebra.Group.Fin.Basic
/-! # Theorem II. No ballistic current for stationary real lattice Hamiltonians

The full disorder law is on the diagonal and the hopping matrix. Only cell
translations are stationary. Label arithmetic enumerates the finite orbital
differences and does not impose any physical symmetry between orbitals.
The last declaration is the only challenge slot. -/
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory Measure ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp ENNReal
section
variable {ι : Type*} [DecidableEq ι]
abbrev Space (ι : Type*) := ℓ²(ι, ℂ)

def site (i : ι) : Space ι := lp.single 2 i 1
def K (x : Space ι) : Space ι :=
  ⟨fun i => conj (x i), (lp.memℓp x).mono' fun _ => (Complex.norm_conj _).le⟩
def dom (q : ι → ℝ) : Set (Space ι) := {x | ∃ y : Space ι, ∀ i, y i = (q i : ℂ) * x i}
def diag (q : ι → ℝ) (x : Space ι) : Space ι := by
  classical
  exact if h : x ∈ dom q then Classical.choose h else 0
section
variable {Ω E : Type*}
abbrev Op (ι : Type*) := Space ι →L[ℂ] Space ι
end
abbrev Lattice (d : ℕ) := Fin d → ℤ
structure RealHop (L : Op ι) : Prop where
  sym : ∀ u v, ⟪L u,v⟫ = ⟪u,L v⟫
  real : ∀ u, K (L u) = L (K u)
end
variable {Ω β ι : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [DecidableEq ι]
abbrev Samples (ι β : Type*) := (ι → ℝ) × β

def rest (i : ι) (ω : Samples ι β) : Samples ι β :=
  (Function.update ω.1 i 0,ω.2)

def siteRandom (P : Measure (Samples ι β)) [IsProbabilityMeasure P] : Prop :=
  ∀ i : ι, ∀ᵐ x ∂P.map (rest i), ∀ a, condDistrib (fun ω => ω.1 i) (rest i) P x ≠ dirac a

namespace Cell
structure Spec where
  dim : ℕ
  extra : ℕ
  steps : Finset (Ballistic.Lattice dim × Fin (extra+1))
  cap : ℝ

abbrev Orb (d : Spec) := Fin (d.extra+1)
abbrev Index (d : Spec) := Ballistic.Lattice d.dim × Orb d
abbrev Vec (d : Spec) := Space (Index d)
variable {d : Spec}

def pos (j : Fin d.dim) (i : Index d) : ℝ := i.1 j
structure Hop (d : Spec) where
  L : Op (Index d)
  real : RealHop L
  bound : ‖L‖ ≤ |d.cap|
  zero : ∀ i, L (site i) i = 0
  band : ∀ i k, k-i ∉ d.steps → L (site k) i = 0

def matrix (A : Hop d) (i k : Index d) := A.L (site k) i
instance hopSigma (d : Spec) : MeasurableSpace (Hop d) := MeasurableSpace.comap matrix inferInstance
instance stateMeas (d : Spec) : MeasurableSpace (Vec d) := borel _
instance stateBorel (d : Spec) : BorelSpace (Vec d) := ⟨rfl⟩
abbrev Base (d : Spec) := Samples (Index d) (Hop d)
def uniform (d : Spec) : Measure (Orb d) :=
  (↑(Fintype.card (Orb d)) : ℝ≥0∞)⁻¹ • Measure.count
def distOrigin (i : Index d) := Real.sqrt (∑ j : Fin d.dim, (i.1 j : ℝ)^2)

def exteriorMass (y : Vec d) (r : ℝ) :=
  ∑' i, if r < distOrigin i then ‖y i‖^2 else 0

def secondMoment (y : Vec d) :=
  ∑' i, (distOrigin i)^2 * ‖y i‖^2
end Cell
end Ballistic

namespace TransportI
open Filter Set MeasureTheory ProbabilityTheory Ballistic Ballistic.Cell
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp
abbrev Parameters := Spec
variable {d : Parameters}
abbrev Fields (d : Spec) := Base d → Op (Index d)
abbrev Evolution (d : Spec) := Base d → ℝ → Op (Index d)
abbrev Currents (d : Spec) := Fin d.dim → Fields d

/-- Translation of every matrix entry by one common cell displacement. -/
def Moves (a : Lattice d.dim) (w z : Base d) : Prop :=
  (∀ i, z.1 i = w.1 (i+(a,0))) ∧
    ∀ i k, matrix z.2 i k = matrix w.2 (i+(a,0)) (k+(a,0))

def Stationary (P : Measure (Base d)) : Prop :=
  ∀ a, ∃ θ : Base d → Base d, MeasurePreserving θ P P ∧ ∀ w, Moves a w (θ w)

/-- A strongly continuous unitary group solving the Schrödinger equation on
the full multiplication domain, with the current specified by its entries. -/
def Dynamics (U : Evolution d) (J : Currents d) : Prop :=
  (∀ w, (∀ x, U w 0 x = x) ∧ (∀ t s x, U w t (U w s x) = U w (t+s) x) ∧
    (∀ t x, ‖U w t x‖ = ‖x‖) ∧ (∀ x, Continuous fun t => U w t x) ∧
    ∀ x ∈ dom w.1, ∀ t, U w t x ∈ dom w.1 ∧
      HasDerivAt (fun s => U w s x)
        (-Complex.I • (w.2.L (U w t x) + diag w.1 (U w t x))) t) ∧
    ∀ j w i k, J j w (site k) i =
      Complex.I * ((pos j k : ℂ) - (pos j i : ℂ)) * matrix w.2 i k

/-- Bounded measurable fields covariant under cell translations.
Each equivalence class admits a bounded everywhere-covariant representative. -/
def Regular (A : Fields d) : Prop :=
  (∀ x, Measurable fun w => A w x) ∧ (∃ C : ℝ, ∀ w, ‖A w‖ ≤ C) ∧
    ∀ a w z, Moves a w z → ∀ x y : Vec d, (∀ i, y i = x (i+(a,0))) →
      ∀ i, A z y i = A w x (i+(a,0))

theorem atTwo : Nat.AtLeastTwo (1+1) := inferInstance
attribute [local instance high] atTwo

abbrev Ambient (P : Measure (Base d)) := Lp (Vec d) 2 (P.prod (uniform d))

/-- Each origin column is read in its own labelled basis. Addition of b
only permutes output labels. The uniform measure gives the factor 1/m. -/
def Column (P : Measure (Base d)) (A : Fields d) (f : Ambient P) : Prop :=
  ∀ b : Orb d, ∀ᵐ w ∂P, ∀ i, f (w,b) i = A w (site (0,b)) (i+(0,b))

def rotate (U : Evolution d) (t : ℝ) (A : Fields d) : Fields d := fun w =>
  (U w (-t)).comp ((A w).comp (U w t))

/-- The trace space is exactly the closed span of the covariant columns.
The action is specified on a dense set by conjugation. Zero projection means
orthogonality to every complex vector invariant for all real times. -/
def ZeroProjection (P : Measure (Base d)) (U : Evolution d) (J : Currents d) : Prop :=
  ∃ (S : Submodule ℂ (Ambient P)) (T : ℝ → (↥S →ₗᵢ[ℂ] ↥S)),
    IsClosed (S : Set (Ambient P)) ∧
    (∀ y, T 0 y = y) ∧ (∀ t s y, T t (T s y) = T (t+s) y) ∧
    Dense {y : S | ∃ A, Regular A ∧ Column P A y.val} ∧
    (∀ A, Regular A → ∃ y : S, Column P A y.val ∧
      ‖y‖^2 = (Fintype.card (Orb d) : ℝ)⁻¹ * ∑ b : Orb d,
        (∫ w, ‖A w (site (0,b))‖^2 ∂P) ∧
      ∀ t, Column P (rotate U t A) (T t y).val) ∧
    ∀ j, Regular (J j) ∧ ∃ y : S, Column P (J j) y.val ∧
      ∀ z : S, (∀ t, T t z = z) → ⟪y,z⟫ = 0

def finite (x : Vec d) := Summable fun i => Cell.distOrigin i ^ 2 * ‖x i‖^2

/-- One full event for real time tending to either end of the line. The last
conjunct is the disorder average for each fixed finite-moment initial state. -/
def Transport (P : Measure (Base d)) (U : Evolution d) (J : Currents d) : Prop :=
  (∀ᵐ w ∂P,
    (∀ j : Fin d.dim,
      (∀ x, Tendsto (fun t : ℝ => t⁻¹ • ∫ s in (0:ℝ)..t, U w (-s) (J j w (U w s x)))
        (atTop ⊔ atBot) (𝓝 0)) ∧
      ∀ x ∈ dom (pos j), (∀ t, U w t x ∈ dom (pos j)) ∧
        Tendsto (fun t => ‖diag (pos j) (U w t x)‖ / |t|) (atTop ⊔ atBot) (𝓝 0)) ∧
    (∀ x (v : ℝ), 0 < v → Tendsto (fun t => exteriorMass (U w t x) (v*|t|))
      (atTop ⊔ atBot) (𝓝 0)) ∧
    (∀ x, finite x → Tendsto (fun t => secondMoment (U w t x) / t^2)
      (atTop ⊔ atBot) (𝓝 0))) ∧
  ∀ x, finite x →
    (∀ t, (∀ w, finite (U w t x)) ∧ Integrable (fun w => secondMoment (U w t x)) P) ∧
    Tendsto (fun t => (∫ w, secondMoment (U w t x) ∂P) / t^2) (atTop ⊔ atBot) (𝓝 0)

theorem zero_ballistic (P : Measure (Base d)) [IsProbabilityMeasure P]
    (hs : Stationary P) (hr : siteRandom P) :
    ∃ U J, Dynamics U J ∧ ZeroProjection P U J ∧ Transport P U J := by
  sorry
end TransportI
