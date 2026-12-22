module
public import Localisation_I_Paper_v001
@[expose] public section
noncomputable section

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

theorem shift_ok (a : Lattice d.dim) (w : Base d) : Moves a w (rebase (a,0) w) :=
  ⟨fun _ => rfl,fun i k => matrix_shift _ _ i k⟩

theorem shift_only {a : Lattice d.dim} {w z : Base d} (e : Moves a w z) :
    z = rebase (a,0) w := by
  refine Prod.ext (funext e.1) (matrix_injective d ?_)
  funext i k; exact (e.2 i k).trans (matrix_shift _ _ i k).symm

def asLaw (P : Measure (Base d)) [IsProbabilityMeasure P] (hs : Stationary P) : Law d where
  P := P
  prob := inferInstance
  inv a := by
    obtain ⟨θ,mp,hθ⟩ := hs a
    rw [← show θ = rebase (a,0) from funext fun w => shift_only (hθ w)]
    exact mp

theorem regular_iff (A : Fields d) : Regular A ↔ CellRegular A := by
  constructor
  · rintro ⟨m,b,h⟩
    refine ⟨?_,m,b⟩
    intro a w x; apply lp.ext; funext i
    exact h a w _ (shift_ok a w) x (tr (a,0) x) (fun _ => rfl) i
  · rintro ⟨h,m,b⟩
    refine ⟨m,b,?_⟩
    intro a w z e x y hy i
    rw [shift_only e,show y = tr (a,0) x from lp.ext (funext hy),h]
    rfl

variable (μ : Law d)
theorem column_id (B : BF d) :
    Column μ.P (restrict0 B) (cEmbed (liftLaw μ) B).val := by
  intro b
  have h := (all_orbitals μ (fun z => (ensEmbed (liftLaw μ) B).val z =
    B.val z (site 0))).mp (ensColumn_ae (liftLaw μ) B) b
  filter_upwards [h] with w hw
  intro i
  change (ensEmbed (liftLaw μ) B).val (w,b) i = _
  rw [hw,cell_field B w b]
  have he : tr ((0,-b) : Index d) (site 0) = site (0,b) := by
    simpa [show (0 : Index d) = (0,0) from rfl] using Cell.tr_site ((0,-b) : Index d) (0,b)
  rw [he,Cell.tr_at]; rfl

def evolve (w : Base d) := (U w).U
def amps (j : Fin d.dim) (w : Base d) := J j w

theorem dynamical : Dynamics (evolve (d := d)) amps := by
  refine ⟨fun w => ⟨(U w).init,group 1 (w,0),(U w).norm,cont 1 (w,0),?_⟩,J_matrix⟩
  intro x hx t
  exact ⟨(model_solution w).inv x hx t,(model_solution w).eqn x hx t⟩

theorem projected (hr : siteRandom μ.P) : ZeroProjection μ.P evolve amps := by
  let ν := liftLaw μ
  refine ⟨cTrace ν,cHeis ν, isClosed_closure,cZero ν,cGroup ν,?_,?_,?_⟩
  · intro y
    refine closure_mono ?_ (cDense ν y)
    rintro _ ⟨B,rfl⟩
    exact ⟨restrict0 B,(regular_iff _).mpr (restriction B),column_id μ B⟩
  · intro A ha
    let B : BF d := ⟨expand A,expansion ((regular_iff A).mp ha)⟩
    have e : restrict0 B = A := funext (expand_zero A)
    rw [← e]
    refine ⟨cEmbed ν B,column_id μ B,cell_norm μ B,?_⟩
    intro t
    refine (congrArg (fun y : TC ν => Column μ.P (rotate evolve t (restrict0 B)) y.val) (cAction ν t B)).mpr ?_
    exact column_id μ (turn 1 t B)
  · intro j
    refine ⟨(regular_iff _).mpr (restriction (instJ j)),
      cEmbed ν (instJ j),column_id μ (instJ j),?_⟩
    intro z hz
    have h := (Submodule.mem_orthogonal' (cFixed ν) _).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := cFixed ν) (cEmbed ν (instJ j))) z hz
    have eq : (cFixed ν).starProjection (cEmbed ν (instJ j)) = 0 :=
      (paperTheoremI μ hr).1 j
    rw [eq,sub_zero] at h
    exact h

theorem transported (hr : siteRandom μ.P) : Transport μ.P evolve amps := by
  obtain ⟨_,⟨a,b⟩,g⟩ := paperTheoremI μ hr
  refine ⟨?_,fun x hx => ⟨g x hx,b x hx⟩⟩
  filter_upwards [a] with w hw
  refine ⟨fun j => ⟨(hw.1 j).1,fun x hx => ?_⟩,hw.2⟩
  exact ⟨(position j w).inv x hx,(hw.1 j).2 x hx⟩

theorem zero_ballistic (P : Measure (Base d)) [IsProbabilityMeasure P]
    (hs : Stationary P) (hr : siteRandom P) :
    ∃ U J, Dynamics U J ∧ ZeroProjection P U J ∧ Transport P U J := by
  let ν := asLaw P hs
  exact ⟨evolve,amps,dynamical,projected ν hr,transported ν hr⟩

#print axioms zero_ballistic
end TransportI
