module
public import Localisation_I_Lattice_v001
public import Localisation_I_Projection_v001
/-!
# Sufficient trace identities without any limiting hypothesis
One orbital per cell. In a concrete model p(A) is the diagonal indicator
of a translated event and square(t) represents the square of the residual.
The trace field construction remains an input.
-/
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory Function Ballistic.Dual
open scoped Topology RealInnerProductSpace
variable {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {a : Action E}

structure Indicators (P : Measure Ω) (a : Action E) where
  p : Set Ω → E
  empty : p ∅ = 0
  one : ∀ t, a.T t (p univ) = p univ
  comp : ∀ A, MeasurableSet A → p A + p Aᶜ = p univ
  finite : ∀ (s : Finset ℕ) (d : ℕ → Set Ω), (∀ i, MeasurableSet (d i)) →
    Pairwise (Disjoint on d) → p (⋃ i ∈ s, d i) = ∑ i ∈ s, p (d i)
  mass : ∀ A, MeasurableSet A → ⟪p A,p univ⟫ = P.real A
  pos : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ t, 0 ≤ ⟪a.T t (p A),p B⟫

def Indicators.tests (p : Indicators P a) (r : ℝ) : EventTests P E where
  q A k := a.T (-(r*k)) (p.p A)
  empty k := by rw [p.empty,map_zero]
  station A B _ _ k l := by
    rw [← a.ip (r*l) (a.T _ _) (a.T _ _),a.mul,a.mul,add_neg_cancel,a.zero]
    simp only [Int.cast_zero,mul_zero,neg_zero,a.zero,Int.cast_sub]
    rw [show r*l + -(r*k) = -(r*((k:ℝ)-l)) by ring]
  pos A B ha hb k := by
    simp only [Int.cast_zero,mul_zero,neg_zero,a.zero]
    exact p.pos _ _ ha hb _
  bound s d md dis A ha k := by
    simp only [Int.cast_zero,mul_zero,neg_zero,a.zero,← inner_sum,← p.finite s d md dis]
    let B := ⋃ j ∈ s, d j
    have mb : MeasurableSet B := MeasurableSet.biUnion (Set.to_countable _) (fun j _ => md j)
    have e : ⟪a.T (-(r*k)) (p.p A),p.p B + p.p Bᶜ⟫ = P.real A := by
      rw [p.comp B mb,← p.one (-(r*k)),a.ip,p.mass A ha]
    rw [inner_add_right] at e
    exact (le_add_of_nonneg_right (p.pos A Bᶜ ha mb.compl _)).trans_eq e

variable [DecidableEq ι] {U : Ω → Flow (Space ι) K}
    {C : Ω → ℝ → Op ι} {W : Ω → Op ι}

/-- Single-orbital trace and square tests. No pointwise or mean convergence
is part of this structure. All identities are at fixed finite times. -/
structure Realisation (P : Measure Ω) (a : Action E)
    (U : Ω → Flow (Space ι) K) (C : Ω → ℝ → Op ι) (W : Ω → Op ι) where
  events : ι → Indicators P a
  square : ℝ → E
  b : ℝ
  rep : ∀ i : ι, ‖a.Q‖^2 = ∫ ω, ‖W ω (site i)‖^2 ∂P
  column : ∀ i : ι, ∀ t : ℝ, t ≠ 0 →
    ‖a.mean t - a.Q‖^2 = ∫ ω, ‖(C ω t - W ω) (site i)‖^2 ∂P
  bd : ∀ t, t ≠ 0 → ‖square t‖^2 ≤ b * ‖a.mean t - a.Q‖^2
  meas : ∀ i : ι, ∀ t, Measurable (fun ω => ‖(C ω t - W ω) (site i)‖)
  integ : ∀ i : ι, ∀ t s,
    Integrable (fun ω => ‖(C ω t - W ω) ((U ω).U s (site i))‖^2) P
  eval : ∀ i : ι, ∀ t s, t ≠ 0 → ∀ A, MeasurableSet A →
    ⟪a.T (-s) ((events i).p A),square t⟫ =
      ∫ ω in A, ‖(C ω t - W ω) ((U ω).U s (site i))‖^2 ∂P

theorem Realisation.columns (h : Realisation P a U C W) : ColumnData E P U C W := by
  intro i r hr
  have hn : ∀ n : ℕ, r*(n+1:ℝ) ≠ 0 := fun n =>
    mul_ne_zero (abs_pos.mp (by rw [hr]; exact zero_lt_one)) (by positivity)
  refine ⟨(h.events i).tests r, ⟨⟨fun n => h.square (r*(n+1:ℝ)), h.b, ?_,?_,?_,?_,?_⟩⟩⟩
  · apply (a.signed_error r hr).congr
    intro n; simp only [err,mul_zero,Flow.init,h.column i _ (hn n)]
  · intro n
    simp only [err,mul_zero,Flow.init,← h.column i _ (hn n)]
    exact h.bd _ (hn n)
  · intro n; simpa only [err,mul_zero,Flow.init] using h.meas i (r*(n+1:ℝ))
  · intro m k; exact h.integ i _ _
  · intro m k A ha
    simpa only [Indicators.tests,err,Int.cast_natCast] using
      h.eval i _ (r*k) (hn m) A ha

theorem Realisation.projection (h : Realisation P a U C W)
    (i : ι) (hz : ∀ᵐ ω ∂P, W ω = 0) : a.Q = 0 := by
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [h.rep i,← integral_zero Ω ℝ (μ := P)]
  apply integral_congr_ae
  filter_upwards [hz] with ω hw
  simp [hw]


/-- The one-orbital iid Anderson target with explicit construction obligations.
The conclusion includes the actual invariant projection, simultaneous strong
limits, arbitrary-state exterior probabilities and the averaged second moment. -/
theorem conditionalTheoremI {d : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    {U : (Lattice d → ℝ) → Flow (Space (Lattice d)) K}
    {C : Fin d → (Lattice d → ℝ) → ℝ → Op (Lattice d)}
    {W : Fin d → (Lattice d → ℝ) → Op (Lattice d)} {B : Fin d → ℝ}
    (a : Fin d → Action E)
    (nd : ∀ x, μ ≠ Measure.dirac x) (hc : c ≠ 0)
    (meas : ∀ t x i, Measurable (fun ω => (U ω).U t x i))
    (trace : ∀ j, Realisation (Measure.infinitePi (fun _ : Lattice d => μ))
      (a j) U (C j) (W j))
    (good : ∀ᵐ ω ∂Measure.infinitePi (fun _ : Lattice d => μ),
      Solves (U ω) (dom (potential c ω)) (ham (hopping d) c ω) ∧
      ∀ j, PositionIdentity (coordinate j) (U ω) (C j ω) ∧
        (∀ t x, W j ω ((U ω).U t x) = (U ω).U t (W j ω x)) ∧
        ∀ t, ‖C j ω t - W j ω‖ ≤ B j) :
    (∀ j, (a j).Q = 0) ∧
    Conclusion (Measure.infinitePi (fun _ : Lattice d => μ)) coordinate U C W := by
  have res := andersonConditional nd hc meas (fun j => (trace j).columns) good
  exact ⟨fun j => (trace j).projection 0 (res.1.mono fun _ h => (h.1 j).1), res⟩

#print axioms Realisation.columns
#print axioms Realisation.projection
#print axioms conditionalTheoremI
end Ballistic
