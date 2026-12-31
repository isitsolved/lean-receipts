import Physics.Frame.Planes
import Physics.Quantum.Field
import Physics.Scalar.Selection
import Physics.Spinor.Slice

section
namespace Observables
section ChiralTime

open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBridge
open FrameBoost FrameBoost.Slice FrameBoost.Transport

/-- The same weighted first jets as the marked Cauchy equation, tested
against an arbitrary complex-linear time generator on the spinor core. -/
def realizesCauchy (H η : ℝ) (G : Op) : Prop :=
  let w := fun t => (1 / (H * Real.cos t)) ^ (-3/2 : ℝ)
  ∀ (u : ℝ → Spinor) (u' : Spinor), HasDerivAt u u' η →
    ∃ v : Spinor, HasDerivAt (fun t => w t • u t) v η ∧
      (geometricCauchy (H * Real.cos η : ℝ) (H * Real.sin η : ℝ) (w η • u η) v = 0 ↔
        u' + Complex.I • G (u η) = 0)

/-- An affine curve through each spinor tests the generator on that spinor.
Uniqueness of the weighted derivative identifies the two geometric jets. -/
theorem realizesCauchy_iff {H η : ℝ} (hH : 0 < H) (hη : η ∈ strip) (G : Op) :
    realizesCauchy H η G ↔ G = dirac := by
  have hc := Real.cos_pos_of_mem_Ioo hη
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    let y := -(Complex.I • dirac x)
    let u := fun t : ℝ => x + (t - η) • y
    have hu : u η = x := by
      change x + (η - η) • y = x
      rw [sub_self]
      exact (congrArg (fun v : Spinor => x + v) (zero_smul ℝ y)).trans (add_zero x)
    have du : HasDerivAt u y η := by
      simpa only [one_smul] using
        ((((hasDerivAt_id' η).sub_const η).smul_const y).const_add x)
    obtain ⟨v, dv, eqG⟩ := h u y du
    obtain ⟨z, dz, eqD⟩ := deSitter_cauchy_equivalence hH hc du
    rw [dv.unique dz] at eqG
    have hg := eqG.mp (eqD.mpr (by rw [hu]; exact neg_add_cancel _))
    rw [hu] at hg
    apply smul_right_injective Spinor Complex.I_ne_zero
    exact add_left_cancel (hg.trans (neg_add_cancel _).symm)
  · rintro rfl u u' du
    exact deSitter_cauchy_equivalence hH hc du

end ChiralTime

section SignedState

open FieldTheory.Vacuum FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.WeylOccupation
  FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.FieldEvolution
open scoped ComplexOrder

/-- Readings on the completed free algebra; no state is returned by this definition. -/
def hasSignedReadings (φ : State FieldAlgebra) : Prop :=
  φ 1 = 1 ∧ ∀ k (z : ℂ),
    φ (field (z • completedBasis k) * star (field (z • completedBasis k))) =
      if 0 < omega k then ((‖z • completedBasis k‖ ^ 2 : ℝ) : ℂ) else 0

/-- Invariance does not narrow the state fibre: it follows for every state
with the exact readings, and that fibre is inhabited and a singleton. -/
theorem signedStateFibre :
    (∃! φ, hasSignedReadings φ) ∧
    {φ | hasSignedReadings φ} =
      {φ | hasSignedReadings φ ∧ ∀ t A, φ (fieldEvolution t A) = φ A} := by
  have unique : ∃! φ, hasSignedReadings φ := completed_signed_determination
  refine ⟨unique, ?_⟩
  obtain ⟨base, _, same⟩ := unique
  obtain ⟨w, ⟨readings, invariant⟩, _⟩ := signed_vacuum_fixed
  ext φ
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun readingsAtφ => ⟨readingsAtφ, ?_⟩, And.left⟩
  rw [(same φ readingsAtφ).trans (same w readings).symm]
  exact invariant

end SignedState

section JointReadings

open FieldTheory.Vacuum FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.WeylOccupation
  FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.GlobalOccupation
  FieldTheory.Vacuum.FieldEvolution
open FrameBoost FrameBoost.Slice FrameBoost.Transport
open scoped ComplexOrder

/-- A candidate reports its click weights on every Cauchy vector. -/
structure Prediction where
  evolution : strip → Op
  state : State FieldAlgebra
  weight : FullSpinor → ℂ

/-- Only the original tests and the meaning of the reported observable.
No off-diagonal matrix element or superposition probability is prescribed. -/
def consistent (p : Prediction) : Prop :=
  (∀ t, SliceTest (p.evolution t) (slope t.val)) ∧ hasSignedReadings p.state ∧
  ∀ u, p.weight u = p.state (field u * star (field u))

noncomputable def spectralPrediction : Prediction where
  evolution := fun _ => dirac
  state := completedWeylState
  weight := fun u => ∑' k, if 0 < omega k then ((‖completedBasis.repr u k‖ ^ 2 : ℝ) : ℂ) else 0

private theorem signedModel : hasSignedReadings completedWeylState := by
  refine ⟨vacuumState_one, (normalized_iff_scaled _).mp ?_⟩
  intro k
  simpa only [field_mode, eq_self, true_and] using SignedOccupation.signed_covariance k k

/-- The graph is inhabited and every different joint report fails.
The last equality checks that recording all probabilities excludes no state. -/
theorem predictionFibre :
    (∀ p, consistent p ↔ p = spectralPrediction) ∧
    (∀ u : FullSpinor, ‖u‖ = 1 →
      IsStarProjection (field u * star (field u)) ∧
      0 ≤ spectralPrediction.weight u ∧ spectralPrediction.weight u ≤ 1) ∧
    {φ | hasSignedReadings φ} =
      {φ | hasSignedReadings φ ∧ ∀ u, φ (field u * star (field u)) =
        spectralPrediction.weight u} := by
  obtain ⟨_, _, unique⟩ := signedStateFibre.1
  have same (φ) (h : hasSignedReadings φ) : φ = completedWeylState :=
    (unique φ h).trans (unique _ signedModel).symm
  have probability (u : FullSpinor) :
      completedWeylState (field u * star (field u)) = spectralPrediction.weight u :=
    SignedOccupation.completed_reading u
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨L, φ, w⟩
    constructor
    · intro z
      change (∀ η : strip, SliceTest (L η) (slope η.val)) ∧ hasSignedReadings φ ∧
        (∀ u, w u = φ (field u * star (field u))) at z
      obtain ⟨t, h, r⟩ := z
      have e : L = fun _ => dirac := funext fun η =>
        (instant (L η) η.val).mp (t η)
      have f : φ = completedWeylState := same φ h
      have g : w = spectralPrediction.weight := funext fun u =>
        (r u).trans (by rw [f]; exact probability u)
      subst L
      subst φ
      subst w
      rfl
    · intro h
      rw [h]
      exact ⟨fun η => (instant dirac η.val).mpr rfl,
        signedModel, fun u => (probability u).symm⟩
  · intro u hu
    rw [← probability]
    exact ⟨SmearedCAR.normalized_projection u hu, SmearedCAR.normalized_probability u hu⟩
  · ext φ
    change hasSignedReadings φ ↔ hasSignedReadings φ ∧ _
    refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
    rw [same φ h]
    exact probability

end JointReadings

end Observables
end

section
namespace Single
noncomputable section
open FrameBoost FrameBoost.Slice FrameBoost.Transport
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.ConcreteWeyl
open scoped ComplexOrder

/- The chosen chiral spin representation, extended linearly from its spatial
   frame. For spatial skew matrices this takes the coefficient of every
   generator once. Rotation here uses the pinned doubled-boost convention. -/
def lift (A : Mat) : Op :=
  (2 : ℂ)⁻¹ • ∑ i : J, ∑ j : J, (A i.succ j.succ : ℂ) • rotation i j

theorem rotation_swap (i j : J) : rotation j i = -rotation i j := by
  unfold rotation br
  abel

private theorem matrix_unit {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : J → J → V) (i j : J) :
    (∑ a : J, ∑ b : J, (((if a=i ∧ b=j then (1:ℝ) else 0) : ℝ) : ℂ) • f a b) = f i j := by
  simp [ite_and, ite_smul]
private theorem half_diff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (x : V) : (2 : ℂ)⁻¹ • (x - -x) = x := by
  rw [sub_neg_eq_add, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem lift_plane (i j : J) : lift (standard i j) = rotation i j := by
  unfold lift
  simp_rw [standardEntry, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
  rw [matrix_unit rotation i j, matrix_unit rotation j i, rotation_swap i j]
  exact half_diff _

def test (R : Planes) (G : Op) (r : ℂ) : Prop :=
  Norms G ∧ ∀ i j,
    br (tilt (G+G) (pos i) (cliff i) (shift i) r)
       (tilt (G+G) (pos j) (cliff j) (shift j) r) =
      (1-r*r) • lift (R i j)
theorem test_iff (G : Op) (r : ℂ) : test standard G r ↔ SliceTest G r := by
  simp only [test, SliceTest, lift_plane]

/- This is an additional measurement rule: read the sign of the frequency
   of the CANDIDATE evolution, on the pinned core mode vectors.
   No numerical frequencies or superposition weights are included. -/
def readings (L : strip → Op) (φ : State FieldAlgebra) : Prop :=
  φ 1 = 1 ∧ ∀ k : Mode, ∃ ν : ℝ,
    (∀ t, L t (coreMode k) = (ν : ℂ) • coreMode k) ∧
    φ (algebraMode k * star (algebraMode k)) = if 0 < ν then 1 else 0

theorem reads_iff (L : strip → Op) (φ : State FieldAlgebra)
    (h : ∀ t, SliceTest (L t) (slope t.val)) :
    readings L φ ↔ Observables.hasSignedReadings φ := by
  have he (t : strip) : L t = dirac := (instant _ _).mp (h t)
  unfold readings Observables.hasSignedReadings
  rw [← normalized_iff_scaled]
  apply and_congr_right
  intro _
  constructor
  · intro hread k
    obtain ⟨ν, hn, hν⟩ := hread k
    let t : strip := ⟨0, by
      have p := Real.pi_pos
      constructor <;> linarith⟩
    have hz := hn t
    rw [he, coreMode_frequency] at hz
    have hc : (omega k : ℂ) = ν := smul_left_injective ℂ (orthonormal_coreMode.ne_zero k) hz
    have eq : omega k = ν := by exact_mod_cast hc
    rw [eq]
    exact hν
  · intro hn k
    exact ⟨omega k, fun t => by rw [he, coreMode_frequency], hn k⟩

def joint (R : Planes) (p : Observables.Prediction) : Prop :=
  (∀ t, test R (p.evolution t) (slope t.val)) ∧ readings p.evolution p.state ∧
  ∀ u, p.weight u = p.state (field u * star (field u))

theorem joint_iff (p : Observables.Prediction) : joint standard p ↔ p = Observables.spectralPrediction := by
  rw [← Observables.predictionFibre.1 p]
  unfold joint Observables.consistent
  simp only [test_iff]
  exact and_congr_right fun h => and_congr_left' (reads_iff _ _ h)

end
end Single
end

section
namespace Single
noncomputable section
open FieldTheory.RealForm FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.ReflectedLieAction
open FieldTheory.Scalar.ReflectedFixedPoints
attribute [local instance] LieRing.ofAssociativeRing

/- A rotation is read out from a commutator on the very covariance
   retained after the scalar test. No rotation entries are prescribed. -/
def readPlanes (p : Mat × Mat) (C : Cov) (R : Planes) : Prop :=
  ∀ i j, ∃ X Y : Alg 5,
    realizes C (boostMatrix p i) X ∧ realizes C (boostMatrix p j) Y ∧
    realizes C (R i j) ⁅X,Y⁆

theorem readPlanes_iff (C : Cov) (hC : C ∈ Observables.massiveCovariances 5) (R : Planes) :
    readPlanes ground C R ↔ R = standard := by
  constructor
  · intro test
    funext i j
    obtain ⟨X,Y,hx,hy,hxy⟩ := test i j
    apply unwind
    rw [← hxy.1, ← boostBracket, rotations, wick_matrix_bracket]
    change X.val * Y.val - Y.val * X.val = _
    rw [hx.1,hy.1]
  · rintro rfl i j
    let X (r : J) := Z 1 (space r) (axis 0)
    have hx (r : J) : realizes C (boostMatrix ground r) (X r) := by
      rw [boostMatrix, from_ground]
      exact measuredZ C hC _ _ _
    refine ⟨X i,X j,hx i,hx j,?_⟩
    have eq : ⁅X i,X j⁆ = Z 1 (space i) (space j) := by
      apply Subtype.ext
      change (X i).val * (X j).val - (X j).val * (X i).val = wickMatrix mark (standard i j)
      rw [(hx i).1, (hx j).1, ← wick_matrix_bracket, ← boostBracket]
      rfl
    rw [eq]
    exact measuredZ C hC _ _ _

/- The coefficient is a reported number, tested in the faithful
   representation for every resolution of this very covariance. -/
def readCoefficient (h : Cal) (C : Cov) (a : ℝ) : Prop :=
  ∀ (b t : ℝ) (_ : 0 < b) (ht : 0 < t),
    (∀ f, C f = ((b⁻¹ : ℝ) : ℂ) • massiveResolvent t ht f) →
    let ρ := representation (0 : Ix) t ht
    ⁅ρ (Z h.val (axis 1) (axis 4)), ρ (Z h.val (axis 2) (axis 4))⁆ =
      ρ (Z a (axis 1) (axis 2))

theorem readCoefficient_iff (h : Cal) (C : Cov) (hC : C ∈ Observables.massiveCovariances 5) (a : ℝ) :
    readCoefficient h C a ↔ a = -(h.val^2) := by
  obtain ⟨b,t,hb,ht,law⟩ := hC
  exact ⟨fun k => (coefficient_iff t ht h.val a).mp (k b t hb ht law),
    fun eq _ s' _ hs' _ => (coefficient_iff s' hs' h.val a).mpr eq⟩

/- Every displacement in the same tangent space has this bracket. -/

end
end Single
end
