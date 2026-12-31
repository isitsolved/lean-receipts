import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Baire.CompleteMetrizable
import Physics.Dimension.Fields
import Physics.Dimension.Torsion
import Physics.Scalar.Fock

section
namespace Single.Dimension
open FieldTheory.Cartan
open FieldTheory.Cartan.FourDimensions
open FieldTheory.Cartan.RawRestrictions
open FieldTheory.Cartan.HigherTorsionDetection
open FieldTheory.Cartan.HigherDeSitter

/-- The same three tests in every dimension. Neither the definition of
acceptance nor its vacuity checks mention a preferred dimension. -/
structure Comparison where
  Response : Type
  Field : Type
  admissible : Response → Prop
  vacuum : Response → Field → Prop
  curved : Field → Prop

def Common (C : Comparison) : Prop :=
  ∀ r s, C.admissible r → C.admissible s → ∀ f, C.vacuum r f ↔ C.vacuum s f

def Pass (C : Comparison) : Prop :=
  (∃ r, C.admissible r) ∧ Common C ∧
  ∃ f, C.curved f ∧ ∀ r, C.admissible r → C.vacuum r f

theorem disagree {C : Comparison} {r s : C.Response} {f : C.Field}
    (hr : C.admissible r) (hs : C.admissible s)
    (hv : C.vacuum r f) (hn : ¬ C.vacuum s f) : ¬ Pass C :=
  fun h => hn ((h.2.1 r s hr hs f).mp hv)

/-- All alternating restricted inputs allowed by the D=2 one-slot test. -/
abbrev TwoInput := FieldTheory.Cartan.Naturality.Input (Fin 1) (Fin 2 → ℝ) (Fin 2 → Fin 2 → ℝ)

theorem two (C : Comparison)
    (row : C.Response → TwoInput → ℝ)
    (cal : ∀ r, C.admissible r → ∀ u, row r ⟨u, 0⟩ = 0)
    (nonzero : ∀ r, C.admissible r →
      ∃ d : TwoInput, (∀ i, d.two i i = 0) ∧ row r d ≠ 0) : ¬ Pass C := by
  rintro ⟨⟨r, hr⟩, _, _⟩
  obtain ⟨d, alt, hd⟩ := nonzero r hr
  exact hd (FieldTheory.Cartan.DimensionBridge.dim2_calibration_kills_response (cal r hr) d alt)

structure WeylThree where
  W : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ
  left : ∀ a b c d, W a b c d = -W b a c d
  right : ∀ a b c d, W a b c d = -W a b d c
  pairs : ∀ a b c d, W a b c d = W c d a b
  trace : ∀ b d, -W 0 b 0 d + W 1 b 1 d + W 2 b 2 d = 0

/-- Applies to every trace-free curvature, with no Einstein premise. -/
theorem three (C : Comparison) (tensor : C.Field → WeylThree)
    (curvature : ∀ f, C.curved f → ∃ a b c d, (tensor f).W a b c d ≠ 0) :
    ¬ Pass C := by
  rintro ⟨_, _, f, hf, _⟩
  obtain ⟨a,b,c,d,hn⟩ := curvature f hf
  let t := tensor f
  exact hn (FieldTheory.Cartan.LowDimension.traceFree_three_zero t.W t.left t.right t.pairs t.trace a b c d)

noncomputable def four (h : Cal) : Comparison where
  Response := RawBiv × RawVec
  Field := {v : Patch // regular v}
  admissible := fun r => Admissible h.val r.1 r.2
  vacuum := fun r v => ∀ x ∈ v.val.U, originalVolumes r.1 r.2
    (FieldVacuum.torsion v.val.E v.val.Γ x) (FieldVacuum.curvature v.val.E v.val.Γ x) = 0
  curved := fun v => ∃ x ∈ v.val.U, FieldVacuum.curvature v.val.E
    (FieldVacuum.levi v.val.E) x ≠ Contractions.constantCurvature (h.val ^ 2)

/-- In the common Einstein vacuum the curvature remainder used by four.curved
is exactly its nonconstant (Weyl) part. No frame is fixed to the witness. -/
theorem fourVacuum (h : Cal) (r : (four h).Response) (hr : (four h).admissible r)
    (v : (four h).Field) :
    (four h).vacuum r v ↔ einstein ground (-(h.val ^ 2)) v.val := by
  obtain ⟨ho,hn,hl,hf,hd⟩ := v.property
  change Admissible h.val r.1 r.2 at hr
  change _ ↔ regular v.val ∧ _
  simp only [tangent_metric, neg_mul_neg]
  exact (common_einstein h.val r.1 r.2 hr v.val.E v.val.Γ ho hl hf hd).trans
    ⟨fun hv => ⟨v.property, hv⟩, And.right⟩

theorem fourPass (h : Cal) : Pass (four h) := by
  refine ⟨⟨(CanonicalResponse.bivector, CanonicalVector.vector h.val), canonical h.val⟩, ?_, ?_⟩
  · intro r s hr hs f
    exact (fourVacuum h r hr f).trans (fourVacuum h s hs f).symm
  · obtain ⟨v, he, hc⟩ := curved h
    obtain ⟨x,hx⟩ := he.1.2.1
    exact ⟨⟨v,he.1⟩, ⟨x,hx,hc x hx⟩, fun r hr => (fourVacuum h r hr ⟨v,he.1⟩).mpr he⟩

/-- The smooth flat-slicing test fields parametrized by coframe rescaling. -/
def higherTorsionFree (m : ℕ) (H c : ℝ) : Prop :=
  ∀ p : Point (CarrierOrd m), ∀ a i j, solderTorsion H c p a i j = 0

def higherVectorZero (m : ℕ) (H : ℝ) (r : Bool) (c : ℝ) : Prop :=
  ∀ p probe : Point (CarrierOrd m), ∀ axes : CarrierOrd m → Point (CarrierOrd m),
    vectorRow m r (testRows H c p probe axes)
      (fun i j => curvatureEval H p (axes i) (axes j)) = 0

def higherVacuum (m : ℕ) (H : ℝ) (r : Bool) (c : ℝ) : Prop :=
  higherTorsionFree m H c ∧ higherVectorZero m H r c

def higherAdmissible (m : ℕ) (H : ℝ) (r : Bool) : Prop :=
  HigherClass m r ∧ ∃ c, higherTorsionFree m H c ∧ ¬ higherVectorZero m H r c

/-- Both smooth counterexamples can be inserted into any larger candidate
class that admits them and preserves their evaluations. No assumptions
about the rest of that candidate class are needed. -/
theorem higher (m : ℕ) (h : Cal) (C : Comparison)
    (resp : Bool → C.Response) (field : ℝ → C.Field)
    (admitsResponse : ∀ b, higherAdmissible m h.val b → C.admissible (resp b))
    (preserve : ∀ b c, C.vacuum (resp b) (field c) ↔ higherVacuum m h.val b c) :
    ¬ Pass C := by
  let c : ℝ := (Real.sqrt 2)⁻¹
  have ev := higher_dimension_vacuum_disagreement m h.val h.property.ne'
  obtain ⟨r0,r1,⟨tc,v1,v0⟩,nonzero1⟩ := ev
  have z0 : ¬ higherVectorZero m h.val false c := fun zero =>
    v0 0 (zero 0 (timeProbe h.val c) coordinateAxes)
  have z1 : ¬ higherVectorZero m h.val true (1/2) := fun zero =>
    (nonzero1 0).2 (zero 0 (timeProbe h.val (1/2)) coordinateAxes)
  exact disagree (admitsResponse true ⟨r1,1/2,fun p => (nonzero1 p).1,z1⟩)
    (admitsResponse false ⟨r0,c,tc,z0⟩) ((preserve true c).mpr ⟨tc,v1⟩)
    (fun hv => z0 ((preserve false c).mp hv).2)

noncomputable def atTwo : Comparison where
  Response := TwoInput → ℝ
  Field := {d : TwoInput // ∀ i, d.two i i = 0}
  admissible := fun r => (∀ u, r ⟨u,0⟩ = 0) ∧ ∃ d : TwoInput,
    (∀ i, d.two i i = 0) ∧ r d ≠ 0
  vacuum := fun r f => r f.val = 0
  -- Give every probe the benefit of the curvature test; exclusion is independent.
  curved := fun _ => True

def atThree : Comparison where
  Response := WeylThree → Prop
  Field := WeylThree
  admissible := fun _ => True
  vacuum := fun r f => r f
  curved := fun t => ∃ a b c d, t.W a b c d ≠ 0

noncomputable def atHigher (m : ℕ) (h : Cal) : Comparison where
  Response := Bool
  Field := ℝ
  admissible := higherAdmissible m h.val
  vacuum := higherVacuum m h.val
  -- Give every probe the benefit of the curvature test; exclusion is independent.
  curved := fun _ => True

/-- d counts the excess dimension over two; the label count is d+3.
These are reference tests, with the higher-dimensional channels supplying
a counterexample subset rather than a classification of all response rows. -/
noncomputable def reference (h : Cal) : ℕ → Comparison
  | 0 => atTwo
  | 1 => atThree
  | 2 => four h
  | m+3 => atHigher m h

theorem reference_dimension (h : Cal) (d : ℕ) :
    Pass (reference h d) ↔ d + 3 = 5 := by
  match d with
  | 0 =>
    have hn : ¬ Pass atTwo := two atTwo id (fun _ hr => hr.1) (fun _ hr => hr.2)
    change Pass atTwo ↔ _
    exact ⟨fun h => (hn h).elim, fun h => by omega⟩
  | 1 =>
    have hn : ¬ Pass atThree := three atThree id (fun _ h => h)
    change Pass atThree ↔ _
    exact ⟨fun h => (hn h).elim, fun h => by omega⟩
  | 2 => exact ⟨fun _ => rfl, fun _ => fourPass h⟩
  | m+3 =>
    have hn : ¬ Pass (atHigher m h) :=
      higher m h (atHigher m h) id id (fun _ h => h) (fun _ _ => Iff.rfl)
    change Pass (atHigher m h) ↔ _
    exact ⟨fun h => (hn h).elim, fun h => by omega⟩

end Single.Dimension
end

section
/-! The gauge anomaly of a Weyl multiplet in D = 2m dimensions has order m + 1.
Here that order is a definition, for every D. The dimension that passes makes
it three, so the anomaly condition is the cubic one. For the classification
that takes up the cubic anomaly, see From Chirality to the Standard Model,
https://github.com/emad-ii/chirality-standard-model. -/

namespace Equilibrium.Anomaly
open Single Single.Dimension
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Type*}

def order (D : ℕ) : ℕ := D / 2 + 1

/-- The symmetrized trace of k matrices. -/
noncomputable def symTrace {k : ℕ} (A : Fin k → Matrix ι ι ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin k), Matrix.trace (List.ofFn fun i => A (σ i)).prod

/-- A generator decouples from the anomaly when the symmetrized trace is zero
with it in one slot and any generators in the others. -/
def Decouples (D : ℕ) (T : L → Matrix ι ι ℂ) (x : L) : Prop :=
  ∀ y : Fin (D / 2) → L, symTrace (k := order D) (Fin.cons (T x) fun i => T (y i)) = 0

/-- The cubic trace d(A,B,C). -/
noncomputable def cubicTrace (A B C : Matrix ι ι ℂ) : ℂ :=
  (1 / 2 : ℂ) * Matrix.trace (A * (B * C + C * B))

theorem symTrace_three (A B C : Matrix ι ι ℂ) :
    symTrace ![A,B,C] = 6 * cubicTrace A B C := by
  have c1 : (B * (C * A)).trace = (A * (B * C)).trace := by
    rw [← mul_assoc, Matrix.trace_mul_comm]
  have c2 : (C * (A * B)).trace = (A * (B * C)).trace := by
    rw [Matrix.trace_mul_comm, mul_assoc]
  have c3 : (C * (B * A)).trace = (A * (C * B)).trace := by
    rw [← mul_assoc, Matrix.trace_mul_comm]
  have c4 : (B * (A * C)).trace = (A * (C * B)).trace := by
    rw [Matrix.trace_mul_comm, mul_assoc]
  have u : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  rw [symTrace, u]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp [List.ofFn_succ, Equiv.swap_apply_def, cubicTrace, Matrix.mul_add,
    Matrix.trace_add, c1, c2, c3, c4]
  ring

theorem at_four (T : L → Matrix ι ι ℂ) (x : L) :
    Decouples 4 T x ↔ ∀ y z, cubicTrace (T x) (T y) (T z) = 0 := by
  have e (y : Fin 2 → L) : (Fin.cons (T x) fun i => T (y i) : Fin 3 → Matrix ι ι ℂ) =
      ![T x, T (y 0), T (y 1)] := by
    funext i; fin_cases i <;> rfl
  constructor
  · intro h y z
    have := h ![y,z]
    change symTrace (k := 3) (Fin.cons (T x) fun i => T (![y,z] i)) = 0 at this
    rw [e, symTrace_three] at this
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  · intro h y
    change symTrace (k := 3) (Fin.cons (T x) fun i => T (y i)) = 0
    rw [e, symTrace_three, h, mul_zero]

end Equilibrium.Anomaly
end

section
/-! Alternative interface. The regular field correspondence is onto in
both directions. The concrete example is defined before its vacuum theorem. -/
namespace Equilibrium.Wide
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open FieldTheory.Cartan.FourDimensions FieldTheory.Cartan.RawRestrictions
open Single Single.Dimension
set_option maxHeartbeats 1800000

structure FourCover (h : Cal) (C : Comparison) where
  patch : C.Field ≃ (four h).Field
  represented : ∀ r, C.admissible r → ∀ f, C.vacuum r f ↔
    einstein ground (-(h.val^2)) (patch f).val
  live : ∃ r, C.admissible r
  curvature : ∀ f, C.curved f ↔ (four h).curved (patch f)

theorem four_pass {h C} (cov : FourCover h C) : Pass C := by
  refine ⟨cov.live,fun r s hr hs f =>
    (cov.represented r hr f).trans (cov.represented s hs f).symm,?_⟩
  obtain ⟨f,curved,ok⟩ := (fourPass h).2.2
  obtain ⟨r,hr⟩ := (fourPass h).1
  obtain ⟨x,hx⟩ := cov.patch.surjective f
  subst f
  exact ⟨x,(cov.curvature x).mpr curved,fun s hs =>
    (cov.represented s hs x).mpr ((fourVacuum h r hr _).mp (ok r hr))⟩

open FieldTheory.Cartan.HigherTorsionDetection
structure Coverage (h : Cal) (C : ℕ → Comparison) where
  row : (C 0).Response → TwoInput → ℝ
  calibration : ∀ r, (C 0).admissible r → ∀ u, row r ⟨u,0⟩ = 0
  nonzero : ∀ r, (C 0).admissible r →
    ∃ d : TwoInput, (∀ i, d.two i i = 0) ∧ row r d ≠ 0
  Weyl : (C 1).Field → WeylThree
  curved : ∀ f, (C 1).curved f → ∃ a b c d, (Weyl f).W a b c d ≠ 0
  atFour : FourCover h (C 2)
  smoothResp : ∀ m, Bool → (C (m+3)).Response
  smoothField : ∀ m, ℝ → (C (m+3)).Field
  admits : ∀ m b, higherAdmissible m h.val b → (C (m+3)).admissible (smoothResp m b)
  evaluates : ∀ m b c, (C (m+3)).vacuum (smoothResp m b) (smoothField m c) ↔
    higherVacuum m h.val b c

theorem dimension {h C} (cov : Coverage h C) (d : ℕ) : Pass (C d) ↔ d + 3 = 5 := by
  match d with
  | 0 =>
    have hn := two (C 0) cov.row cov.calibration cov.nonzero
    exact ⟨fun h => (hn h).elim,fun h => by omega⟩
  | 1 =>
    have hn := three (C 1) cov.Weyl cov.curved
    exact ⟨fun h => (hn h).elim,fun h => by omega⟩
  | 2 => exact ⟨fun _ => rfl,fun _ => four_pass cov.atFour⟩
  | m+3 =>
    have hn := higher m h (C (m+3)) (cov.smoothResp m) (cov.smoothField m)
      (cov.admits m) (cov.evaluates m)
    exact ⟨fun h => (hn h).elim,fun h => by omega⟩

end
end Equilibrium.Wide
end
